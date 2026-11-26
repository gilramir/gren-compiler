{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}
{-# OPTIONS_GHC -Wall #-}

-- | Specialization: a constrained definition becomes one copy per witness it is
-- ever handed (@docs/core.md@ C2, @docs/m1b-classes.md@ §G27, R1).
--
-- §G26 made a witness a value: a record of a class's methods, built by the
-- binding D125 gives every instance, passed to a definition through
-- 'Core.AST.EWitLam' and 'Core.AST.EWitApp'. That is a correct program and a
-- slow one — every constrained call goes through a record projection. This pass
-- is the other half of verb 6, and it is the ordinary dictionary specialization
-- every such compiler ends up with:
--
-- > same : Eq a => a -> a -> Bool          same$s0 = \x y -> (…Basics.Eq$Int…)
-- > same = \$w0 x y -> …$w0.eq…      ⟹     same$s1 = \x y -> (…String.Eq$String…)
-- > same $wEqInt 1 2                       same$s0 1 2
--
-- __What it erases is witnesses, not types__ (D126). C2 marks four nodes for
-- this pass and only two of them have a producer: "Core.Lower.Expression" says
-- in its header that it emits no 'Core.AST.ETyLam' or 'Core.AST.ETyApp', and
-- nothing else does either — outside @tests\/Core\/WireSpec.hs@ the two nodes do
-- not occur. Monomorphizing every polymorphic definition, which is what R1
-- describes, would mean /first building/ type abstraction at every generalized
-- definition and type application at every use site in order to erase it again
-- in the same pass. R1 calls the extent a code-size knob rather than a semantic
-- choice, so the knob is set where there is something to turn: the definitions a
-- witness rides on. Type-level monomorphization stays available and its
-- precondition is a producer for those two nodes.
--
-- __The pass is allowed to give up__ (§G27.3). A site it does not specialize
-- keeps its 'Core.AST.EWitApp' and runs, because the witness path is a correct
-- one and not a fallback invented here — which is the whole reason §G26 built
-- witnesses first. So the growth rule below ('grows') is a budget rather than a
-- correctness condition, and a shape this pass does not recognize costs speed
-- and not meaning.
--
-- __Where the copies live__: in the module that defines the generic binding, not
-- at the use site, so one instantiation is one binding however many modules ask
-- for it. The generic binding itself is left alone; nothing refers to it once
-- its uses are rewritten, and 'Core.Program.link' drops what nothing reaches.
module Core.Pass.Specialize
  ( run,

    -- * For "Core.Pass.Inline"
    matchT,
    substituteT,
    unquantified,
    retype,
    childrenA,
    children_,

    -- * For "Core.Pass.Mono"
    reorder,
  )
where

import Core.AST qualified as Core
import Core.Lower.Literal qualified as Literal
import Core.Order qualified as Order
import Core.Refs qualified as Refs
import Data.Functor.Const (Const (..))
import Data.Functor.Identity (Identity (..))
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef)
import Data.IntMap.Strict qualified as IntMap
import Data.List qualified as List
import Data.Map (Map)
import Data.Map qualified as Map
import Data.Maybe qualified as Maybe
import Data.Name (Name)
import Data.Name qualified as Name
import Data.Set (Set)
import Data.Set qualified as Set
import Gren.Fingerprint qualified as FP
import Gren.ModuleName qualified as ModuleName
import Gren.Package qualified as Pkg
import System.IO.Unsafe (unsafePerformIO)

-- WHAT A WITNESS IS, TO THIS PASS

-- | A witness that names its instances all the way down.
--
-- A witness expression is built by @Core.Lower.Expression.witness@ out of
-- exactly two shapes: an 'Core.AST.EGlobal' naming an instance's table, and an
-- 'Core.AST.EWitApp' of one to witnesses for that instance's own context. The
-- third shape it can have is an 'Core.AST.EVar' — the enclosing definition's
-- witness parameter — and that is precisely the case this pass cannot resolve
-- yet, because the parameter has no value until the enclosing definition is
-- itself specialized.
--
-- So reading an expression into this type /is/ the test for "closed", and
-- failing to read one is not an error: it is a site that waits for its caller.
--
-- __A fourth shape arrived with §G38__: a witness for a record type is built
-- where it is needed rather than named, because a record has no type
-- constructor and so no instance to name. It is closed when it mentions no
-- witness parameter, which 'Core.Refs.freeLocals' answers, and then it
-- specializes like any other — 'Built' carries the expression to write back and
-- is __keyed by its type__, which determines it: a witness for
-- @Eq { x : Int }@ is the same witness wherever it is built.
--
-- __A witness has an id__ (geng-lang @m3-sweep.md@ §SW44, D746), the same for
-- every witness this order calls equal, so '==' is two integers and 'compare'
-- answers 'Prelude.EQ' at once for equal subtrees. Without it every look-up of
-- a key compared two witness trees whole: @x == x@ at a type @n@ deep asks for
-- a copy at each depth, keyed by a witness as deep, and the pass spent 73% of
-- its time comparing them. The order itself is the one it was, because a
-- local copy's name is its position among the sorted keys ('localNames'): an
-- id differs from run to run and decides nothing but equality. The top-level
-- keys are held by their ids alone ('Keys'), since nothing about them is
-- ordered: a copy is named by a fingerprint ('assign') and placed by its name
-- ('reorder').
--
-- It carries its size, which 'grows' asks of every key, for the same reason,
-- and whether a built witness is anywhere in it, which 'pending' asks.
data Wit = WitOf
  { _witId :: !Int,
    _witSize :: !Int,
    _witBuilt :: !Bool,
    _witNode :: !WitNode
  }

data WitNode
  = WitN !Core.QualName ![Wit]
  | BuiltN !Core.Type !Core.Expr

{-# COMPLETE Wit, Built #-}

pattern Wit :: Core.QualName -> [Wit] -> Wit
pattern Wit name args <- (_witNode -> WitN name args)
  where
    Wit name args = internWit (WitN name args)

-- | Keyed by its type and not its expression, which two witnesses of one type
-- may build at different spans; each keeps its own.
pattern Built :: Core.Type -> Core.Expr -> Wit
pattern Built tipe built <- (_witNode -> BuiltN tipe built)
  where
    Built tipe built = internWit (BuiltN tipe built)

instance Show Wit where
  showsPrec d w =
    case _witNode w of
      WitN name args -> showParen (d > 10) (showString "Wit " . showsPrec 11 name . showChar ' ' . showsPrec 11 args)
      BuiltN tipe built -> showParen (d > 10) (showString "Built " . showsPrec 11 tipe . showChar ' ' . showsPrec 11 built)

instance Eq Wit where
  a == b = _witId a == _witId b

instance Ord Wit where
  compare a b
    | _witId a == _witId b = Prelude.EQ
    | otherwise =
        case (a, b) of
          (Wit n1 as, Wit n2 bs) -> compare n1 n2 <> compare as bs
          (Wit _ _, Built _ _) -> Prelude.LT
          (Built _ _, Wit _ _) -> Prelude.GT
          (Built t1 _, Built t2 _) -> compare t1 t2

data WitKey
  = KWit ![Int] !Core.QualName
  | KBuilt !Int
  deriving (Eq, Ord)

-- | The ids handed out, by what a witness is: a table and its arguments' ids,
-- or a built witness's type's id; and each witness by its id, which is how a
-- 'pending' witness in a copy's body is read back. A process-wide table, as
-- 'Core.AST.Type''s is (D744).
witTable :: IORef (Map WitKey Int, IntMap.IntMap Wit)
witTable = unsafePerformIO (newIORef (Map.empty, IntMap.empty))
{-# NOINLINE witTable #-}

internWit :: WitNode -> Wit
internWit node =
  -- Forced first, for 'Core.AST.intern''s reason: a child built lazily would
  -- intern itself against this update's thunk.
  forced `seq` wit
  where
    wit = WitOf i size built node
    size =
      case node of
        WitN _ args -> 1 + sum (map _witSize args)
        BuiltN tipe _ -> typeSize tipe
    built =
      case node of
        WitN _ args -> any _witBuilt args
        BuiltN _ _ -> True
    key =
      case node of
        WitN name args -> KWit (map _witId args) name
        BuiltN tipe _ -> KBuilt (Core.typeId tipe)
    forced =
      case key of
        KWit ids _ -> foldr seq () ids
        KBuilt t -> t `seq` ()
    i =
      unsafePerformIO $
        atomicModifyIORef' witTable $ \(table, byId) ->
          case Map.lookup key table of
            Just known -> ((table, byId), known)
            Nothing ->
              let n = Map.size table + 1
               in ((Map.insert key n table, IntMap.insert n (WitOf n size built node) byId), n)
{-# NOINLINE internWit #-}

-- | A type's size, which is how a built witness counts in 'rowSize'.
typeSize :: Core.Type -> Int
typeSize t =
  case t of
    Core.TVar _ -> 1
    Core.TCon _ args -> 1 + sum (map typeSize args)
    Core.TFun args result -> 1 + sum (map typeSize (result : args))
    Core.TRecord fields _ -> 1 + sum (map (typeSize . snd) fields)
    Core.TForall _ _ inner -> 1 + typeSize inner

-- | A witness applied to witnesses, held in a copy's body as one node until
-- 'rewrite' names its copy (D748, geng-lang @m3-sweep.md@ §SW45).
--
-- A copy's witness parameter used to be replaced by the whole witness written
-- out, an 'Core.AST.EWitApp' for each table down to the leaves: for @x == x@
-- at a type n deep, a chain n long in the copy at each depth, every node of it
-- retyped and interned and read back into a 'Wit' again at each site. But a
-- witness applied to witnesses is itself a key, which 'demand' takes through
-- 'nested', so 'rewrite' would replace it by its copy's name whole and none
-- of the chain under it reaches the output. Now it is one 'Core.AST.EGlobal'
-- whose name carries its id, which no source name can be, since @$@ cannot
-- appear in one; 'witOf' reads it back, and 'rewrite' replaces it by its
-- copy, or writes it out a level where nothing copied it ('grows' gave up).
-- The ids differ from run to run, and none of them survives the pass.
--
-- A witness with a built one in it is written out as far down as that, as it
-- was: a built witness keeps the expression it was read from, at its own span,
-- and the table answers an id with the first witness it was minted for.
pending :: Core.Type -> Core.Span -> Wit -> Core.Expr
pending tipe sp w =
  case w of
    Built _ built -> built
    Wit name [] -> Core.Expr (Core.EGlobal name) tipe sp
    Wit name args
      | _witBuilt w ->
          Core.Expr (Core.EWitApp (Core.Expr (Core.EGlobal name) tipe sp) (map (pending tipe sp) args)) tipe sp
    Wit name _ -> Core.Expr (Core.EGlobal (Core.QualName (Core._qnHome name) (Name.fromChars (pendingPrefix ++ show (_witId w))))) tipe sp

pendingPrefix :: String
pendingPrefix = "$pending$"

-- | The witness a 'pending' name stands for.
--
-- The read is inside the look-up of the id: left a constant, GHC floats it
-- out and reads the table once, before the witnesses minted after it.
pendingWit :: Core.QualName -> Maybe Wit
pendingWit q =
  case List.stripPrefix pendingPrefix (Name.toChars (Core._qnName q)) of
    Just digits ->
      let i = read digits
       in case unsafePerformIO (IntMap.lookup i . snd <$> readIORef witTable) of
            Just w -> Just w
            Nothing -> error ("Core.Pass.Specialize: no witness has the id of " ++ Name.toChars (Core._qnName q))
    Nothing -> Nothing
{-# NOINLINE pendingWit #-}

-- | A generic binding applied to a full row of witnesses. This is what gets a
-- copy, and it is the copy's name.
type Key = (Core.QualName, [Wit])

-- | The keys 'demand' finds, and the names 'assign' gives them, held by
-- 'keyIds': equal exactly when the keys are, and compared in integers.
type Keys = Map ([Int], Core.QualName) Key

type Names = Map ([Int], Core.QualName) Name

-- | Whether a key is polymorphic recursion: a binding asked for, along the
-- chain of copies that reached it, at a row larger than the same binding was
-- asked for further up. There the demand set is infinite and no whole-program
-- pass can enumerate it, so the site is left alone, which leaves a working
-- program per the header. The type checker refuses a definition that calls
-- itself at a larger type, but not an instance that does: the derived @Eq@ of
-- @type Nest a = Leaf a | Deeper (Nest (Array a))@ is one (geng-lang
-- @m3-sweep.md@ D649).
--
-- It was a cap of 16 on a witness's depth, which also gave up on @==@ at a
-- type 17 deep, where every row is /smaller/ than the one before it, and the C
-- backend, which has no dictionaries, refused the program (§SW30 item 4). An
-- infinite chain of distinct keys over finitely many bindings has to ask for one
-- of them at a larger row than before, so the demand still ends.
grows :: (Ord n) => Map n Int -> (n, [Wit]) -> Bool
grows above (name, wits) =
  case Map.lookup name above of
    Just smallest -> rowSize wits > smallest
    Nothing -> False

-- | The chain a key was reached by: each binding on it, at the smallest row it
-- was asked for.
below :: (Ord n) => Map n Int -> (n, [Wit]) -> Map n Int
below above (name, wits) =
  Map.insertWith min name (rowSize wits) above

-- | A row's size, counting a record's witness by its type: a record has no
-- instance to name, so polymorphic recursion through one, @Deeper (Nest { x :
-- a })@, grows only its type, and counted as one it never grew and the demand
-- ran until memory did.
rowSize :: [Wit] -> Int
rowSize = sum . map _witSize

-- THE PASS

run :: Map ModuleName.Canonical Core.Module -> Map ModuleName.Canonical Core.Module
run given =
  -- Local definitions first (§G55): what their copies call is what 'demand'
  -- has to find, and a copy of a top-level definition specializes its own
  -- locals again in 'instantiated', where their witnesses become closed.
  let types = bindingTypes given
      cores = Map.map (onExprs (localize (generics given) (tysFor (generics given) types))) given
      gens = generics cores
      tys = tysFor gens types
      -- With no generic binding there is no 'pending' witness to rewrite
      -- either: one is a table applied to witnesses, and that table is one.
      collapsed
        | Map.null gens = cores
        | otherwise =
            let keys = demand gens tys cores
                names = assignTwins keys
                added =
                  Map.fromListWith
                    (++)
                    [ (Core._qnHome name, [copy gens tys names key])
                    | key@(name, _) <- Map.elems keys
                    ]
             in Map.mapWithKey (module_ gens names added) cores
      -- A local's copy reads its method out of a known table too, so the fold
      -- runs whether or not anything at the top level was copied.
      tbl = tables collapsed
   in if Map.null tbl
        then collapsed
        else Map.map (onExprs (project tbl)) collapsed

-- | Every top-level binding that takes witnesses, by name.
--
-- Both producers of 'Core.AST.EWitLam' land here: a constrained definition
-- (@Core.Lower.Expression.witnessLam@) and an instance whose head has a context
-- (@Core.Lower.Module.witnessBind@ — the @Eq a => Eq (Array a)@ case). They are
-- the same thing to this pass, which is D125 doing its job: an instance's table
-- is an ordinary binding, so specializing it needs no second rule.
generics :: Map ModuleName.Canonical Core.Module -> Map Core.QualName ([Core.Binder], Core.Expr, Core.Type)
generics cores =
  Map.fromList
    [ (Core.QualName home (Core._binderName binder), (binders, body, Core._binderType binder))
    | (home, modul) <- Map.toAscList cores,
      Core.Bind binder value <- Core._moduleDefs modul,
      Core.EWitLam binders body <- [Core._exprValue value]
    ]

-- | Every top-level binding's declared type, by name.
--
-- What it is for: a witness is an instance's table, and that table's binding
-- carries the /concrete/ type of the instance — @{ compare : Int -> Int -> Order }@
-- for @Ord Int@. Matching it against the generic witness parameter's type is
-- how a copy learns what its key fixed, which is the substitution 'copy' needs
-- and the only place the answer is written down.
bindingTypes :: Map ModuleName.Canonical Core.Module -> Map Core.QualName Core.Type
bindingTypes cores =
  Map.fromList
    [ (Core.QualName home (Core._binderName binder), Core._binderType binder)
    | (home, modul) <- Map.toAscList cores,
      Core.Bind binder _ <- Core._moduleDefs modul
    ]

-- | Every instantiation the program asks for, to a fixed point.
--
-- The seed is what the modules say; each key's own body is then substituted and
-- read for the keys /it/ asks for, which is how @Eq (Array Int)@ reaches
-- @Eq Int@ and how a recursive constrained definition reaches itself. A key
-- already in the set is not expanded twice, so a self-recursive definition
-- terminates on the first repeat and only 'grows' stands between the pass
-- and polymorphic recursion.
--
-- A body is read 'instantiated', with its types fixed, and not merely
-- 'substituted', because a record's witness is keyed by its type: read
-- unfixed, @Eq { value : a }@ in one generic definition and in another is the
-- same key whatever each copy's @a@ is, and both copies call whichever of the
-- two got the name.
demand :: Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) -> Tys -> Map ModuleName.Canonical Core.Module -> Keys
demand gens tys cores =
  go Map.empty False [(key, Map.empty) | key <- concatMap (sites gens) (concatMap exprsOf (Map.elems cores))]
  where
    -- The keys are held by their witnesses' ids (D746, D748): a site
    -- reports every key nested in its witness, and a key's structural order
    -- compares two witnesses down to where they differ, which for @Eq@ at a
    -- type n deep was n³ in all, and still n² log n as the order of the
    -- answer once membership was asked by ids. Nothing reads that order.
    --
    -- A key's 'nested' keys come after it at the chain it came with, as they
    -- did when each site reported them all. A key already seen had them taken
    -- then, each expanded unless 'grows' stopped it; only once something has
    -- been stopped can taking them again at another chain find more, so
    -- until then a repeat is skipped whole and each key is taken once.
    go seen _ [] = seen
    go seen stopped ((key, above) : rest)
      | keyIds key `Map.member` seen =
          if stopped
            then go seen stopped ([(next, above) | next <- nested key] ++ rest)
            else go seen stopped rest
      | grows above key = go seen True ([(next, above) | next <- nested key] ++ rest)
      | otherwise =
          let chain = below above key
           in go (Map.insert (keyIds key) key seen) stopped ([(next, chain) | next <- sites gens (instantiated gens tys key)] ++ [(twin, above) | twin <- twinOf key] ++ [(next, above) | next <- nested key] ++ rest)
    twinOf (name, wits) =
      [(twin, wits) | Just twin <- [Map.lookup name twins], Map.member twin gens]

-- | The keys one expression asks for, including the ones nested inside a
-- witness: a witness for @Eq (Array Int)@ is the @Eq (Array a)@ table applied to
-- one for @Eq Int@, and that application is an instantiation like any other.
sites :: Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) -> Core.Expr -> [Key]
sites gens = collect
  where
    collect e =
      case Core._exprValue e of
        Core.EWitApp fn args
          | Just (name, wits) <- keyOf gens fn args -> [(name, wits)]
        _ -> children_ collect e

-- | The keys a key's witnesses are made of, one level down: @Eq (Array Int)@'s
-- witness applies @Eq (Array a)@'s table to one for @Eq Int@, and that
-- application is an instantiation like any other. 'demand' takes them as it
-- takes a key, so each is reported once and not at every site (D746).
nested :: Key -> [Key]
nested (_, wits) =
  [(name, args) | Wit name args <- wits, not (null args)]

-- | The key an application makes, when it makes one.
keyOf :: Map Core.QualName a -> Core.Expr -> [Core.Expr] -> Maybe Key
keyOf gens fn args =
  case Core._exprValue fn of
    Core.EGlobal name
      | Map.member name gens -> (,) name <$> closedRow args
    _ -> Nothing

-- | A row of witness arguments read as a key's, when every one is closed.
closedRow :: [Core.Expr] -> Maybe [Wit]
closedRow args =
  traverse witOf args

-- | Read a witness expression, or fail because it is a parameter.
witOf :: Core.Expr -> Maybe Wit
witOf e =
  case Core._exprValue e of
    Core.EGlobal name
      | Just w <- pendingWit name -> Just w
      | otherwise -> Just (Wit name [])
    Core.EWitApp fn args ->
      case Core._exprValue fn of
        Core.EGlobal name -> Wit name <$> traverse witOf args
        _ -> Nothing
    Core.ERecord _
      | Set.null (Refs.freeLocals e),
        Set.null (typeVariables (Core.typeOf e)) ->
          -- A record's witness (§G38), built rather than named. Closed is the
          -- same test as for the other shapes and is asked the same way: a
          -- built witness whose own fields' witnesses are parameters mentions
          -- them, and then this waits for its caller like an 'Core.EVar'.
          --
          -- And its type has no variable in it (§G54.4, D355), since the type
          -- is its key: a variable nothing fixed is one a callee's own
          -- substitution can capture, and each capture is a new key.
          Just (Built (Core.typeOf e) e)
    _ -> Nothing

-- NAMES

-- | One name per instantiation, __named by the instantiation it is__ (D456,
-- @m2-beam-toptier.md@ §TT25): @$s@ and the first eight hex digits of a
-- fingerprint of its key, the generic binding and the witnesses it is handed,
-- each instance table by its package, module and name and each built witness
-- by its type.
--
-- The name used to be a position among the binding's instantiations, and a
-- position is a fact about the whole program: a second build that needs one
-- more instantiation of @Table.get@ gave @get$s0@ to it, so a caller whose
-- source had not changed changed, and code of the first build still running
-- during an upgrade reached the second build's @get$s0@ and ran it at another
-- type (§TT25.3). Named by the key, the same name is the same instantiation in
-- every build, and old code that asks for one the new build does not have gets
-- @undef@. It is still independent of the order instantiations were found in,
-- which C6 asks of every generated name, and @$@ still cannot appear in a Gren
-- name, so no copy collides with something written.
--
-- Two keys of one binding whose first eight digits agree take all sixteen,
-- and so does the rest of that binding's group, which keeps the choice a
-- property of the group alone.
assign :: [Key] -> Names
assign keys =
  Map.fromList
    [ (keyIds key, Name.fromChars (Name.toChars (Core._qnName name) ++ "$s" ++ take width digits))
    | (name, group) <- Map.toAscList grouped,
      let hexes = [(key, FP.toHex (keyPrint key)) | key <- group],
      let width = if distinct (map (take 8 . snd) hexes) then 8 else 16,
      (key, digits) <- hexes
    ]
  where
    grouped =
      Map.fromListWith (++) [(name, [key]) | key@(name, _) <- keys]
    distinct xs = length xs == Set.size (Set.fromList xs)

-- | What 'assign' names a copy by: every part of the key, length-prefixed by
-- 'FP.chars' and tagged by shape, so that two different keys feed different
-- bytes.
--
-- A witness applied to witnesses is itself a key, and is fed in as that key's
-- own fingerprint, kept per witness for the run (D749, geng-lang
-- @m3-sweep.md@ §SW45). It was fed in whole, every table down to the leaves,
-- so for @x == x@ at a type n deep the copy at each depth fed a witness as
-- deep, and naming the copies was three-quarters of what the pass spent once
-- their bodies were linear. A key whose witnesses are all tables or built ones
-- feeds the bytes it fed, and keeps its name.
keyPrint :: Key -> FP.Fingerprint
keyPrint (name, wits) =
  foldl (flip ($)) FP.empty (qual name : count wits : map wit wits)
  where
    count xs = FP.word64 (fromIntegral (length xs))
    tag = FP.chars
    qual (Core.QualName (ModuleName.Canonical pkg home) n) fp =
      FP.chars (Name.toChars n) (FP.chars (Name.toChars home) (FP.chars (Pkg.toChars pkg) fp))
    wit w fp =
      case w of
        Wit table [] -> count [] (qual table (tag "w" fp))
        Wit _ _ -> FP.fingerprint (witPrint w) (tag "k" fp)
        Built tipe _ -> ty tipe (tag "b" fp)
    ty t fp =
      case t of
        Core.TVar v -> FP.chars (Name.toChars v) (tag "v" fp)
        Core.TCon q args -> foldl (flip ty) (count args (qual q (tag "c" fp))) args
        Core.TFun args result -> ty result (foldl (flip ty) (count args (tag "f" fp)) args)
        Core.TRecord fields row ->
          let fp' = count fields (tag "r" fp)
              fp'' = foldl (\acc (field, ft) -> ty ft (FP.chars (Name.toChars field) acc)) fp' fields
           in maybe (tag "closed" fp'') (\r -> FP.chars (Name.toChars r) (tag "open" fp'')) row
        Core.TForall vars constraints body ->
          let fp' = foldl (\acc v -> FP.chars (Name.toChars v) acc) (count vars (tag "a" fp)) vars
              fp'' = foldl (\acc (Core.CClass c ct) -> ty ct (qual c acc)) (count constraints fp') constraints
           in ty body fp''

-- | 'keyPrint' of the key a witness applied to witnesses is, by its id. A
-- process-wide table, as the ids are; what it holds is the same in every run.
witPrint :: Wit -> FP.Fingerprint
witPrint w =
  unsafePerformIO $
    do
      known <- readIORef witPrints
      case IntMap.lookup (_witId w) known of
        Just answer -> return answer
        Nothing ->
          do
            let !answer =
                  case w of
                    Wit table args -> keyPrint (table, args)
                    Built _ _ -> error "Core.Pass.Specialize.witPrint: a built witness is not a key"
            atomicModifyIORef' witPrints (\m -> (IntMap.insert (_witId w) answer m, ()))
            return answer
{-# NOINLINE witPrint #-}

witPrints :: IORef (IntMap.IntMap FP.Fingerprint)
witPrints = unsafePerformIO (newIORef IntMap.empty)
{-# NOINLINE witPrints #-}

-- | D582 (geng-lang @m3-fold.md@ §FL10): @core@'s @Dict@ transient twins.
-- Whenever a key of the first is copied, the second is copied for the same
-- witnesses, and named by the first's copy with its own name in front:
-- @set$s1a2b3c4d@'s twin is @setT$s1a2b3c4d@, which is how
-- "Core.Pass.Transient", running after this pass, finds the twin of a call
-- it rewrites. Nothing else names a twin, so a twin's copy nothing calls is
-- one 'Core.Program.link' drops.
twins :: Map Core.QualName Core.QualName
twins =
  Map.fromList
    [ (Core.QualName ModuleName.dict (Name.fromChars a), Core.QualName ModuleName.dict (Name.fromChars b))
    | (a, b) <- [("set", "setT"), ("update", "updateT"), ("updateWithDefault", "updateWithDefaultT"), ("remove", "removeT")]
    ]

-- | 'assign', with every twin key named after its original's copy.
assignTwins :: Keys -> Names
assignTwins keys =
  let twinned = Map.fromList [(keyIds (twin, wits), (twin, wits)) | (name, wits) <- Map.elems keys, Just twin <- [Map.lookup name twins], Map.member (keyIds (twin, wits)) keys]
      base = assign (Map.elems (Map.difference keys twinned))
      named =
        Map.fromList
          [ (keyIds (twin, wits), Name.fromChars (Name.toChars (Core._qnName twin) ++ drop (length (Name.toChars (Core._qnName name))) (Name.toChars copied)))
          | (name, wits) <- Map.elems (Map.difference keys twinned),
            Just copied <- [Map.lookup (keyIds (name, wits)) base],
            Just twin <- [Map.lookup name twins],
            Map.member (keyIds (twin, wits)) twinned
          ]
   in Map.union base named

nameOf :: Names -> Key -> Core.QualName
nameOf names key@(Core.QualName home _, _) =
  case Map.lookup (keyIds key) names of
    Just name -> Core.QualName home name
    Nothing -> fst key

-- BUILDING A COPY

-- | A generic binding's body with its witness parameters replaced by the
-- witnesses this key names — still in terms of the /generic/ instance tables,
-- because 'rewrite' is what collapses those and it runs once, over this body
-- and the modules alike.
substituted :: Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) -> Key -> Core.Expr
substituted gens (name, wits) =
  -- Total: 'keyOf' only builds a key for a name it found in @gens@.
  let (binders, body, _) = gens Map.! name
   in subst (Map.fromList (zip (map Core._binderName binders) (zipWith canonical binders wits))) body

-- | 'substituted', with every type in the body given what the key fixed.
--
-- This is the body a copy is, and the body 'demand' reads for the keys a copy
-- asks for: the two must agree, and they must be read after the types are
-- fixed, since a record's witness (§G38) is keyed by its type.
instantiated :: Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) -> Tys -> Key -> Core.Expr
instantiated gens tys key =
  localize gens tys (retype (substituteT (fixed gens tys key)) (substituted gens key))

-- | A witness, written back for a parameter: a table, a built witness, or
-- one 'pending' node. The type and span are the parameter's, so a copy is a
-- function of its key alone.
canonical :: Core.Binder -> Wit -> Core.Expr
canonical binder =
  pending (Core._binderType binder) (Core._binderSpan binder)

copy :: Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) -> Tys -> Names -> Key -> Core.Bind
copy gens tys names key@(name, _) =
  let sub = fixed gens tys key
      body = rewrite gens names (instantiated gens tys key)
      (binders, _, declared) = gens Map.! name
      sp = maybe (Core.spanOf body) Core._binderSpan (Maybe.listToMaybe binders)
   in Core.Bind (Core.Binder (Core._qnName (nameOf names key)) (discharged sub declared) sp) body

-- | What a key fixed: one type per variable its witnesses are about.
--
-- Read off the witnesses rather than off the constraint list, because a witness
-- names an instance and an instance's table binding carries the concrete type.
-- A witness that is itself an application — @Ord (Array Int)@ is the
-- @Ord (Array a)@ table applied to @Ord Int@ — is resolved the same way,
-- recursively.
-- | Every binding's type, and what 'witType' has answered in this run. The
-- answers depend on the generic bindings as well, so each set of them has a
-- 'Tys' of its own: 'tysFor' is called with both.
data Tys = Tys
  { _tysMap :: !(Map Core.QualName Core.Type),
    _tysMemo :: !(IORef (IntMap.IntMap (Maybe Core.Type)))
  }

tysFor :: Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) -> Map Core.QualName Core.Type -> Tys
tysFor gens types =
  gens `seq` unsafePerformIO (Tys types <$> newIORef IntMap.empty)
{-# NOINLINE tysFor #-}

fixed :: Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) -> Tys -> Key -> Map Name Core.Type
fixed gens tys (name, wits) =
  let (binders, _, _) = gens Map.! name
   in fixedBy gens tys binders wits

-- | 'fixed' for any row of witness parameters, a local definition's included.
fixedBy :: Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) -> Tys -> [Core.Binder] -> [Wit] -> Map Name Core.Type
fixedBy gens tys binders wits =
  Map.unions
    [ matchT (Core._binderType binder) actual
    | (binder, wit) <- zip binders wits,
      Just actual <- [witType gens tys wit]
    ]

-- | The type of a witness expression: the instance table's own type, with the
-- context it was applied to substituted in.
--
-- Kept per witness id for the run (D746): a witness n deep is asked for at
-- each of the n keys it reaches, and each answer recursed through all of it.
witType :: Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) -> Tys -> Wit -> Maybe Core.Type
witType gens tys wit =
  unsafePerformIO $
    do
      known <- readIORef (_tysMemo tys)
      case IntMap.lookup (_witId wit) known of
        Just answer -> return answer
        Nothing ->
          do
            let !answer = witTypeOnce gens tys wit
            atomicModifyIORef' (_tysMemo tys) (\m -> (IntMap.insert (_witId wit) answer m, ()))
            return answer
{-# NOINLINE witType #-}

witTypeOnce :: Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) -> Tys -> Wit -> Maybe Core.Type
witTypeOnce _ _ (Built tipe _) = Just tipe
witTypeOnce gens tys (Wit name args) =
  case args of
    [] ->
      Map.lookup name (_tysMap tys)
    _ ->
      do
        (binders, _, _) <- Map.lookup name gens
        declared <- Map.lookup name (_tysMap tys)
        let sub =
              Map.unions
                [ matchT (Core._binderType binder) actual
                | (binder, arg) <- zip binders args,
                  Just actual <- [witType gens tys arg]
                ]
        return (substituteT sub (unquantified declared))

-- | The type variables a type mentions and does not bind, row variables
-- included.
typeVariables :: Core.Type -> Set Name
typeVariables tipe =
  case tipe of
    Core.TVar n -> Set.singleton n
    Core.TCon _ args -> Set.unions (map typeVariables args)
    Core.TFun args result -> Set.unions (map typeVariables (result : args))
    Core.TRecord fields row -> Set.unions (maybe Set.empty Set.singleton row : map (typeVariables . snd) fields)
    Core.TForall vars _ body -> foldr Set.delete (typeVariables body) vars

-- | A binding's type with its quantifier taken off, so that 'substituteT' can
-- reach the variables the quantifier binds: an instance table applied to its
-- context is @forall a. { eq : Array a -> Array a -> Bool }@ as declared, and
-- substituting under the @forall@ would leave @a@ alone.
unquantified :: Core.Type -> Core.Type
unquantified tipe =
  case tipe of
    Core.TForall _ _ body -> body
    _ -> tipe

-- | The substitution that turns one type into another, where it can.
--
-- First-order and total, exactly as @Type.Resolve.match@ is and for the same
-- reason: this is reading an answer the solver already gave, not checking one.
matchT :: Core.Type -> Core.Type -> Map Name Core.Type
matchT declared actual =
  case (declared, actual) of
    (Core.TVar v, _) -> Map.singleton v actual
    (Core.TCon _ as, Core.TCon _ bs) -> Map.unions (zipWith matchT as bs)
    (Core.TFun as a, Core.TFun bs b) -> Map.unions (matchT a b : zipWith matchT as bs)
    (Core.TRecord as _, Core.TRecord bs _) ->
      Map.unions [matchT a b | (f, a) <- as, Just b <- [lookup f bs]]
    (Core.TForall _ _ a, Core.TForall _ _ b) -> matchT a b
    _ -> Map.empty

substituteT :: Map Name Core.Type -> Core.Type -> Core.Type
substituteT sub tipe
  -- A type with no variable in it is its own substitution, and it is the
  -- same value (D743): a copy's body holds the witness it was given, as deep
  -- as the type it is for, and rebuilding each of its closed types was the
  -- copy's size times the depth.
  | Core.typeIsClosed tipe || Map.null sub = tipe
  | otherwise =
      case tipe of
        Core.TVar n -> Map.findWithDefault tipe n sub
        Core.TCon q args -> Core.TCon q (map (substituteT sub) args)
        Core.TFun args result -> Core.TFun (map (substituteT sub) args) (substituteT sub result)
        Core.TRecord fields row -> Core.TRecord [(f, substituteT sub t) | (f, t) <- fields] row
        Core.TForall vars constraints body ->
          let inner = foldr Map.delete sub vars
           in Core.TForall
                vars
                [Core.CClass c (substituteT inner t) | Core.CClass c t <- constraints]
                (substituteT inner body)

-- | A copy's type is the generic one with its constraints discharged and the
-- variables they were about replaced by what the key fixed.
--
-- The quantifier has to be taken off first: 'substituteT' respects binding, and
-- the variables being substituted are the ones this @forall@ binds. What is
-- left quantified is whatever the instantiation did not fix, which is an
-- ordinary polymorphic argument and stays polymorphic.
--
-- §G26.1's open item was that this said only @discharged@ and left the variable
-- quantified: a JS backend does not read a binder's type, and the Core -> C
-- spike does — it gave a specialized copy a boxed parameter where the call site
-- passed an @int32_t@ (§G29.8).
discharged :: Map Name Core.Type -> Core.Type -> Core.Type
discharged sub tipe =
  case tipe of
    Core.TForall vars _ body ->
      let body' = substituteT sub body
          left = [v | v <- vars, not (Map.member v sub)]
       in if null left then body' else Core.TForall left [] body'
    _ -> substituteT sub tipe

-- | Apply a type function to every type an expression carries: its own, and
-- every binder inside it.
--
-- 'childrenA' rebuilds the children; the case below is only the constructors
-- that bind a name, which is where a type lives that is not some node's own.
retype :: (Core.Type -> Core.Type) -> Core.Expr -> Core.Expr
retype f = go
  where
    go e =
      let rebuilt = runIdentity (childrenA (Identity . go) e)
       in Core.Expr (value (Core._exprValue rebuilt)) (f (Core.typeOf e)) (Core.spanOf e)

    value v =
      case v of
        Core.ELam bs body -> Core.ELam (map binder bs) body
        Core.ELet bs body -> Core.ELet (map bind bs) body
        Core.ELetRec bs body -> Core.ELetRec (map bind bs) body
        Core.EJoin bs body -> Core.EJoin (map bind bs) body
        Core.EWitLam bs body -> Core.EWitLam (map binder bs) body
        Core.ECase scrut alts fallback -> Core.ECase scrut (map alt alts) fallback
        other -> other

    binder b = b {Core._binderType = f (Core._binderType b)}
    bind (Core.Bind b v) = Core.Bind (binder b) v
    alt (Core.Alt p b) = Core.Alt (pattern_ p) b
    pattern_ p =
      case p of
        Core.PVar b -> Core.PVar (binder b)
        Core.PCtor q t ps -> Core.PCtor q t (map pattern_ ps)
        Core.PRecord fs -> Core.PRecord [(field, pattern_ q) | (field, q) <- fs]
        Core.PArray ps tl -> Core.PArray (map pattern_ ps) (fmap binder tl)
        Core.PAs b q -> Core.PAs (binder b) (pattern_ q)
        other -> other

-- LOCAL DEFINITIONS

-- | A local constrained definition applied to a full row of witnesses: the
-- local's name, which is unique in its scope because Gren refuses shadowing,
-- and the row.
type LocalKey = (Name, [Wit])

-- | Specialize every constrained definition an expression binds in a @let@
-- (§G55, D357).
--
-- It is the top-level pass again at the size of one scope. A local bound to an
-- 'Core.AST.EWitLam' gets one copy per closed row of witnesses it is applied
-- to, read to a fixed point so that a local calling itself or a sibling is
-- reached; each copy is bound in the same group as the local, so what the
-- local captured is in scope for its copies; each application becomes the
-- copy's name; and the local itself is dropped once nothing refers to it. A
-- row that is not closed is left for the caller: inside a generic definition,
-- 'instantiated' calls this again once the definition's own witnesses are
-- fixed.
--
-- A copy's body is localized too, since substituting its witnesses is what
-- closes the rows of any local nested in it, and it is what 'demand' reads for
-- the global definitions the copy calls.
localize :: Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) -> Tys -> Core.Expr -> Core.Expr
localize gens tys = go
  where
    go e =
      case Core._exprValue e of
        Core.ELet binds body -> scope False binds body e
        Core.ELetRec binds body -> scope True binds body e
        _ -> runIdentity (childrenA (Identity . go) e)

    scope recursive givenBinds givenBody e =
      let binds = [Core.Bind b (go v) | Core.Bind b v <- givenBinds]
          body = go givenBody
          locals =
            Map.fromList
              [ (Core._binderName b, (params, inner, b))
              | Core.Bind b v <- binds,
                Core.EWitLam params inner <- [Core._exprValue v]
              ]
          rebuild bs b =
            Core.Expr ((if recursive then Core.ELetRec else Core.ELet) bs b) (Core.typeOf e) (Core.spanOf e)
       in if Map.null locals
            then rebuild binds body
            else
              let live = Map.keysSet locals
                  instance_ (name, wits) =
                    let (params, inner, _) = locals Map.! name
                        env = Map.fromList (zip (map Core._binderName params) (zipWith canonical params wits))
                     in go (retype (substituteT (fixedBy gens tys params wits)) (subst env inner))
                  -- 'grows' as 'demand' has it, though a local that calls
                  -- itself at a larger type is refused by the type checker.
                  close acc [] = acc
                  close acc ((key, above) : rest)
                    | Map.member key acc = close acc rest
                    | grows above key = close acc rest
                    | otherwise =
                        let copyBody = instance_ key
                            chain = below above key
                         in close (Map.insert key copyBody acc) ([(next, chain) | next <- localSites live copyBody] ++ rest)
                  seeds = [(key, Map.empty) | key <- concatMap (localSites live) (body : map Core._bindValue binds)]
                  found = close Map.empty seeds
                  names = localNames (Map.keysSet found)
                  rw = rewriteLocal live names
                  copiesOf name =
                    [ let (params, _, b) = locals Map.! name
                          sub = fixedBy gens tys params wits
                       in Core.Bind
                            (Core.Binder (names Map.! key) (discharged sub (Core._binderType b)) (Core._binderSpan b))
                            (rw copyBody)
                    | (key@(owner, wits), copyBody) <- Map.toAscList found,
                      owner == name
                    ]
                  body' = rw body
                  rewritten = [Core.Bind b (rw v) | Core.Bind b v <- binds]
                  copies = concatMap (copiesOf . Core._binderName . Core._bindBinder) binds
                  -- A local is kept while something kept refers to it: the body,
                  -- an ordinary binding, a copy, or another kept local.
                  plain = [bd | bd <- rewritten, not (Map.member (Core._binderName (Core._bindBinder bd)) locals)]
                  generic = [bd | bd <- rewritten, Map.member (Core._binderName (Core._bindBinder bd)) locals]
                  used held =
                    Set.unions (map Refs.freeLocals (body' : map Core._bindValue (plain ++ copies ++ held)))
                  keep held =
                    let held' = [bd | bd <- generic, Set.member (Core._binderName (Core._bindBinder bd)) (used held)]
                     in if length held' == length held then held else keep held'
                  kept = Set.fromList (map (Core._binderName . Core._bindBinder) (keep []))
                  ordered =
                    concat
                      [ if Map.member name locals
                          then [bd | Set.member name kept] ++ copiesOf name
                          else [bd]
                      | bd <- rewritten,
                        let name = Core._binderName (Core._bindBinder bd)
                      ]
               in rebuild ordered body'

-- | One name per local instantiation, as 'assign' names the top-level ones:
-- @$s@ and a position in the sorted keys, which no source name can collide
-- with.
localNames :: Set LocalKey -> Map LocalKey Name
localNames keys =
  Map.fromList
    [ (key, Name.fromChars (Name.toChars name ++ "$s" ++ show i))
    | (name, group) <- Map.toAscList grouped,
      (i, key) <- zip [0 :: Int ..] group
    ]
  where
    grouped =
      Map.map List.sort (Map.fromListWith (++) [(name, [key]) | key@(name, _) <- Set.toList keys])

-- | The closed applications of the given locals in an expression, where those
-- names still mean those locals.
localSites :: Set Name -> Core.Expr -> [LocalKey]
localSites = collect
  where
    collect live e
      | Set.null live = []
      | otherwise =
          case Core._exprValue e of
            Core.EWitApp fn args
              | Core.EVar name <- Core._exprValue fn,
                Set.member name live,
                Just wits <- closedRow args ->
                  [(name, wits)]
            _ -> getConst (scopedChildren (\inner child -> Const (collect inner child)) live e)

-- | Each closed application of a local that has a copy becomes the copy.
rewriteLocal :: Set Name -> Map LocalKey Name -> Core.Expr -> Core.Expr
rewriteLocal liveAtTop names = go liveAtTop
  where
    go live e
      | Set.null live = e
      | otherwise =
          case Core._exprValue e of
            Core.EWitApp fn args
              | Core.EVar name <- Core._exprValue fn,
                Set.member name live,
                Just wits <- closedRow args,
                Just copyName <- Map.lookup (name, wits) names ->
                  Core.Expr (Core.EVar copyName) (Core.typeOf e) (Core.spanOf e)
            _ -> runIdentity (scopedChildren (\inner child -> Identity (go inner child)) live e)

-- | 'childrenA', told which of the names still mean what they meant outside:
-- a name a child binds again is taken out of the set for that child. Gren
-- refuses shadowing, so this is for the binders the lowering invents.
scopedChildren :: (Applicative f) => (Set Name -> Core.Expr -> f Core.Expr) -> Set Name -> Core.Expr -> f Core.Expr
scopedChildren f live e@(Core.Expr value tipe sp) =
  case value of
    Core.ELam bs body -> rebuild . Core.ELam bs <$> f (minus bs) body
    Core.ELet binds body ->
      rebuild <$> (Core.ELet <$> sequential live binds <*> f (minus (map Core._bindBinder binds)) body)
    Core.ELetRec binds body ->
      let inner = minus (map Core._bindBinder binds)
       in rebuild <$> (Core.ELetRec <$> traverse (bindWith inner) binds <*> f inner body)
    Core.ECase scrut alts fallback ->
      rebuild
        <$> ( Core.ECase
                <$> f live scrut
                <*> traverse (\(Core.Alt p b) -> Core.Alt p <$> f (Set.difference live (Refs.patternBinders p)) b) alts
                <*> traverse (f live) fallback
            )
    Core.EWitLam bs body -> rebuild . Core.EWitLam bs <$> f (minus bs) body
    _ -> childrenA (f live) e
  where
    rebuild v = Core.Expr v tipe sp
    minus bs = Set.difference live (Set.fromList (map Core._binderName bs))
    bindWith inner (Core.Bind b v) = Core.Bind b <$> f inner v
    sequential _ [] = pure []
    sequential now (bd@(Core.Bind b _) : rest) =
      (:) <$> bindWith now bd <*> sequential (Set.delete (Core._binderName b) now) rest

-- REWRITING

-- | Replace every application of a generic binding to a closed witness row with
-- the copy's name.
--
-- The arguments are not walked: a witness row is described entirely by the key,
-- and the copies its own nesting needs were registered by 'sites'. Everything
-- else recurses.
rewrite :: Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) -> Names -> Core.Expr -> Core.Expr
rewrite gens names = go
  where
    go e =
      case Core._exprValue e of
        Core.EWitApp fn args
          | Just key@(Core.QualName home _, _) <- keyOf gens fn args,
            Just name <- Map.lookup (keyIds key) names ->
              Core.Expr (Core.EGlobal (Core.QualName home name)) (Core.typeOf e) (Core.spanOf e)
        Core.EGlobal q
          | Just (Wit table args) <- pendingWit q ->
              let tipe = Core.typeOf e
                  sp = Core.spanOf e
               in case Map.lookup (keyIds (table, args)) names of
                    Just name -> Core.Expr (Core.EGlobal (Core.QualName (Core._qnHome table) name)) tipe sp
                    Nothing -> go (Core.Expr (Core.EWitApp (Core.Expr (Core.EGlobal table) tipe sp) (map (pending tipe sp) args)) tipe sp)
        _ -> runIdentity (childrenA (Identity . go) e)

-- | A key by its witnesses' ids: equal exactly when the keys are, and compared
-- in integers.
keyIds :: Key -> ([Int], Core.QualName)
keyIds (name, wits) = (map _witId wits, name)

module_ ::
  Map Core.QualName ([Core.Binder], Core.Expr, Core.Type) ->
  Names ->
  Map ModuleName.Canonical [Core.Bind] ->
  ModuleName.Canonical ->
  Core.Module ->
  Core.Module
module_ gens names added home modul =
  let touched = onExprs (rewrite gens names) modul
      new = Map.findWithDefault [] home added
   in if null new
        then touched
        else
          let ordered = reorder home (Core._moduleDefs touched ++ new)
           in touched
                { Core._moduleDefs = concat ordered,
                  Core._moduleDefsRec =
                    [ map (Core.QualName home . Core._binderName . Core._bindBinder) g
                    | g <- ordered,
                      length g > 1
                    ]
                }

-- FOLDING THE PROJECTION AWAY

-- | The constant records a projection can be read off, by name.
--
-- Every instance's method table is one — D125 makes it a record whose fields are
-- 'Core.AST.EGlobal's naming the instance's method bindings — and after the
-- collapse above a specialized table is one too. The condition is stated
-- structurally rather than by asking which bindings are instance tables: a field
-- that is a /name/ can replace the projection that reads it without duplicating
-- any work, and that is the whole of what makes the rewrite safe.
tables :: Map ModuleName.Canonical Core.Module -> Map Core.QualName [(Core.Field, Core.Expr)]
tables cores =
  Map.fromList
    [ (Core.QualName home (Core._binderName binder), fields)
    | (home, modul) <- Map.toAscList cores,
      Core.Bind binder value <- Core._moduleDefs modul,
      Core.ERecord fields <- [Core._exprValue value],
      all (isName . snd) fields
    ]
  where
    isName e = case Core._exprValue e of
      Core.EGlobal _ -> True
      _ -> False

-- | @table.method@ becomes @method@.
--
-- This is the second half of erasing a witness and the half that pays. Dropping
-- the parameter alone leaves every call reading a field out of a record it now
-- knows the identity of — which was the cost the pass exists to remove — so a
-- specialization that stopped at the parameter would have made a copy per
-- instance and bought nothing.
--
-- __And @fromInt 1@ becomes @1@__ (D170). A literal at a type variable is lowered
-- as @$w.fromInt 1@, and once the projection above has named the instance's
-- method the call is a conversion of a constant, so it is folded here, where the
-- instance is first known. Without it every generic literal in a specialized
-- copy is a function call, which is the cost the pass exists to remove.
project :: Map Core.QualName [(Core.Field, Core.Expr)] -> Core.Expr -> Core.Expr
project tbl = go
  where
    go e =
      case Core._exprValue e of
        Core.EAccess base field
          | Core.EGlobal name <- Core._exprValue base,
            Just fields <- Map.lookup name tbl,
            Just found <- List.lookup field fields ->
              Core.Expr (Core._exprValue found) (Core.typeOf e) (Core.spanOf e)
        Core.EApp fn [arg]
          | Core.ELit value <- Core._exprValue arg,
            Core.EGlobal name <- Core._exprValue (go fn),
            Just width <- conversion name,
            Just folded <- Literal.converted width value ->
              Core.Expr (Core.ELit folded) width (Core.spanOf e)
        _ -> runIdentity (childrenA (Identity . go) e)

-- | The type a @Basics@ instance's @fromInt@ or @fromFloat@ converts to, read
-- off the binding's name.
--
-- By name, because the name is what the instance /is/ (§G23's
-- @Canonicalize.Instance.witnessNameOf@): @$i$Num$Int64$fromInt@ is @Num Int64@'s
-- method and nothing else can be called that, since a @$@ cannot be written and
-- only @core@ may declare an instance of a closed class. The call's own type
-- would say the same thing where the copy was fully retyped, and the name says
-- it everywhere.
conversion :: Core.QualName -> Maybe Core.Type
conversion (Core.QualName home name)
  | home /= ModuleName.basics = Nothing
  | otherwise =
      case splitOn '$' (Name.toChars name) of
        ["", "i", cls, con, method]
          | (cls, method) == ("Num", "fromInt") || (cls, method) == ("Fractional", "fromFloat") ->
              Just (Core.TCon (Core.QualName ModuleName.basics (Name.fromChars con)) [])
        _ -> Nothing
  where
    splitOn c chars =
      case break (== c) chars of
        (before, []) -> [before]
        (before, _ : rest) -> before : splitOn c rest

-- | One rule for "every expression a module holds", so 'demand', the collapse
-- and the fold cannot disagree about the set. 'exprsOf' is its read-only twin.
onExprs :: (Core.Expr -> Core.Expr) -> Core.Module -> Core.Module
onExprs f modul =
  modul
    { Core._moduleDefs = [Core.Bind b (f v) | Core.Bind b v <- Core._moduleDefs modul]
    }

-- | C14's order, recomputed, because the module gained bindings.
--
-- "Core.Order" is the only implementation of that sentence and this is a third
-- caller of it rather than a second rule. Only a module that gained a copy is
-- reordered; one that did not is already in the order it was lowered in.
--
-- Two bindings with one name are an internal error: a copy's name is a
-- fingerprint, and two copies that collide would otherwise be one, the other
-- program's calls going to it (review-2026-11-21 P7).
reorder :: ModuleName.Canonical -> [Core.Bind] -> [[Core.Bind]]
reorder home defs =
  let byName = Map.fromList [(Core._binderName (Core._bindBinder b), b) | b <- defs]
      twice = Map.keys (Map.filter (> (1 :: Int)) (Map.fromListWith (+) [(Core._binderName (Core._bindBinder b), 1) | b <- defs]))
      deps =
        Map.fromList
          [ ( Core._binderName (Core._bindBinder b),
              Set.fromList
                [ n
                | Core.QualName h n <- Set.toList (Refs._refGlobals (Refs.refsIn (Core._bindValue b))),
                  h == home
                ]
            )
          | b <- defs
          ]
   in case twice of
        name : _ ->
          error ("Core.Pass.Specialize.reorder: two bindings named " ++ Name.toChars name ++ " in " ++ Name.toChars (ModuleName._module home))
        [] ->
          [ [byName Map.! n | n <- group]
          | group <- Order.groups (Map.keys byName) deps
          ]

-- | Every expression a module holds, for the two walks that have to agree about
-- the set: 'demand' reads it and 'module_' rewrites it.
--
-- An instance declaration's methods are not here. D123 makes each of them an
-- 'Core.AST.EGlobal' naming a binding in @_moduleDefs@, so the binding is walked
-- and the reference has nothing in it to rewrite.
exprsOf :: Core.Module -> [Core.Expr]
exprsOf modul =
  map Core._bindValue (Core._moduleDefs modul)

-- SUBSTITUTION

-- | Replace witness parameters by the witnesses a call site handed over.
--
-- Only 'Core.AST.EWitLam' can shadow one: a witness parameter is named @$wN@ by
-- @Type.Resolve.localNames@ and @$@ cannot appear in a Gren name, so no pattern,
-- lambda or @let@ binds one. Capture is impossible for the same reason a
-- substitution is safe at all here — a witness that this pass substitutes is
-- closed, so it has no free local to capture.
subst :: Map Name Core.Expr -> Core.Expr -> Core.Expr
subst env e
  | Map.null env = e
  | otherwise =
      case Core._exprValue e of
        Core.EVar name
          | Just replacement <- Map.lookup name env -> replacement
        Core.EWitLam binders body ->
          let inner = foldr Map.delete env (map Core._binderName binders)
           in Core.Expr (Core.EWitLam binders (subst inner body)) (Core.typeOf e) (Core.spanOf e)
        _ -> runIdentity (childrenA (Identity . subst env) e)

-- THE CHILD WALK

-- | Every immediate subexpression, rebuilt. One traversal for the three walks
-- above, so a node added to 'Core.AST.Expr_' is a compile error here once rather
-- than three silently-incomplete cases.
childrenA :: (Applicative f) => (Core.Expr -> f Core.Expr) -> Core.Expr -> f Core.Expr
childrenA f (Core.Expr value tipe sp) = rebuild <$> go value
  where
    rebuild v = Core.Expr v tipe sp
    bind (Core.Bind b v) = Core.Bind b <$> f v
    alt (Core.Alt p b) = Core.Alt p <$> f b
    field (n, v) = (,) n <$> f v
    go v =
      case v of
        Core.EVar _ -> pure v
        Core.EGlobal _ -> pure v
        Core.ELit _ -> pure v
        Core.ECrash (Core.Todo place message) -> Core.ECrash . Core.Todo place <$> f message
        Core.ECrash _ -> pure v
        Core.ELam bs body -> Core.ELam bs <$> f body
        Core.EApp fn args -> Core.EApp <$> f fn <*> traverse f args
        Core.ELet binds body -> Core.ELet <$> traverse bind binds <*> f body
        Core.ELetRec binds body -> Core.ELetRec <$> traverse bind binds <*> f body
        Core.EJoin binds body -> Core.EJoin <$> traverse bind binds <*> f body
        Core.EJump name args -> Core.EJump name <$> traverse f args
        Core.ECase scrut alts fallback ->
          Core.ECase <$> f scrut <*> traverse alt alts <*> traverse f fallback
        Core.ECtor name tag args -> Core.ECtor name tag <$> traverse f args
        Core.ERecord fields -> Core.ERecord <$> traverse field fields
        Core.EUpdate base fields w -> Core.EUpdate <$> f base <*> traverse field fields <*> pure w
        Core.EAccess base name -> (`Core.EAccess` name) <$> f base
        Core.EArray elems -> Core.EArray <$> traverse f elems
        Core.EPrim op args -> Core.EPrim op <$> traverse f args
        Core.ETyLam vars body -> Core.ETyLam vars <$> f body
        Core.ETyApp body types -> (`Core.ETyApp` types) <$> f body
        Core.EWitLam bs body -> Core.EWitLam bs <$> f body
        Core.EWitApp body args -> Core.EWitApp <$> f body <*> traverse f args

-- | A read-only walk, for 'sites'. 'Const' turns the rebuild above into a fold
-- without a second case analysis to keep in step with it.
children_ :: (Monoid m) => (Core.Expr -> m) -> Core.Expr -> m
children_ f e = getConst (childrenA (Const . f) e)
