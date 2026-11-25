{-# OPTIONS_GHC -Wall #-}

-- | What is written in place, and where (geng-lang review-2026-11-21 §8.3,
-- @m3-floatin.md@ §FI16).
--
-- "Core.Pass.Transient" and "Core.Pass.ArrayTransient" run before @inline@,
-- @float@, @floatin@, @mutual@ and @case@, and what they make looks pure: a
-- loop's @Dict.set@ becomes a call of @core@'s twin, @setT@, which writes the
-- nodes its loop made, through @dict_edit@ and @dict_edit_value@. A read of
-- the @Dict@ moved past that call reads what it wrote (review P1).
--
-- Running them after the passes that move code would make that impossible,
-- but measured over the accept corpus it takes every @Dict@ loop natively
-- (2,311 to 0): @inline@ and @mono@ open and rename the calls they look for.
-- So this module says where the writes are, and "Core.Lint" holds every
-- pass's Core to them:
--
--   * 'writtenParams': for each global, which of its parameters it writes in
--     place, to a fixed point from the two primitives' node operand;
--   * 'readsAfterWrite': each read, in evaluation order, of a local after it
--     was handed to such a parameter, which the lint reports;
--   * 'writing' and 'writtenIn': the coarser sets "Core.Pass.FloatIn" refuses
--     a move by (§FI14), a superset of the above.
module Core.Writes
  ( writing,
    writtenIn,
    writtenParams,
    readsAfterWrite,
  )
where

import Core.AST qualified as Core
import Core.Pass.Specialize qualified as Specialize
import Core.Prim qualified as Prim
import Core.Refs qualified as Refs
import Data.List qualified as List
import Data.Map (Map)
import Data.Map qualified as Map
import Data.Maybe qualified as Maybe
import Data.Monoid (Any (..))
import Data.Name (Name)
import Data.Name qualified as Name
import Data.Set (Set)
import Data.Set qualified as Set

-- | Every global whose definition writes a node or an array in place
-- (review-2026-11-21 P1): one that holds a @dict_edit@ or @dict_edit_value@,
-- which "Core.Pass.Transient"'s twins are made of, and every global that
-- names one of those, to a fixed point, but for one that makes an owner of
-- its own (@dict_owner@): a loop's entry writes only the nodes its owner
-- makes, never what it is handed, and counting it made every caller of a
-- loop that builds a @Dict@ one that writes its arguments. A superset: a
-- global that only passes one along is counted. "Core.Pass.ArrayTransient"
-- writes only a transient, which is affine: its @tr_from_array@ copies the
-- array it is handed.
writing :: [Core.Module] -> Set Core.QualName
writing modules =
  let defs = definitions modules
      direct = Set.fromList [q | (q, v) <- defs, primWrites v]
      sealed = Set.fromList [q | (q, v) <- defs, makesOwner v]
      users =
        Map.fromListWith
          Set.union
          [(g, Set.singleton q) | (q, v) <- defs, not (Set.member q sealed), g <- Set.toList (Refs._refGlobals (Refs.refsIn v))]
      grow seen frontier =
        case frontier of
          [] -> seen
          q : rest ->
            let new = Set.toList (Set.difference (Map.findWithDefault Set.empty q users) seen)
             in grow (foldr Set.insert seen new) (new ++ rest)
   in grow direct (Set.toList direct)

definitions :: [Core.Module] -> [(Core.QualName, Core.Expr)]
definitions modules =
  [ (Core.QualName (Core._moduleName m) (Core._binderName b), v)
  | m <- modules,
    Core.Bind b v <- Core._moduleDefs m
  ]

makesOwner :: Core.Expr -> Bool
makesOwner e =
  case Core._exprValue e of
    Core.EPrim (Prim.DictOp Prim.DictOwner) _ -> True
    _ -> getAny (Specialize.children_ (Any . makesOwner) e)

primWrites :: Core.Expr -> Bool
primWrites e =
  Maybe.isJust (primNode e) || getAny (Specialize.children_ (Any . primWrites) e)

-- | The operand a writing primitive writes: @dict_edit@'s and
-- @dict_edit_value@'s node, after the owner.
primNode :: Core.Expr -> Maybe Core.Expr
primNode e =
  case Core._exprValue e of
    Core.EPrim (Prim.DictOp Prim.DictEdit) (_ : node : _) -> Just node
    Core.EPrim (Prim.DictOp Prim.DictEditValue) (_ : node : _) -> Just node
    _ -> Nothing

-- | The locals an expression hands to an in-place write: an argument of a
-- call of a 'writing' global or of one of the writing primitives, and, to a
-- fixed point, a local another such local is bound to by a plain @let@
-- (@d1 = d@), or the scrutinee of a @case@ whose pattern binds one. A
-- superset: every argument of such a call is counted, not only the one
-- written.
writtenIn :: Set Core.QualName -> Core.Expr -> Set Name
writtenIn writers e0 =
  let handed e =
        case Core._exprValue e of
          Core.EApp (Core.Expr (Core.EGlobal g) _ _) args
            | Set.member g writers -> locals args ++ concatMap handed args
          Core.EPrim (Prim.DictOp Prim.DictEdit) args -> locals args ++ concatMap handed args
          Core.EPrim (Prim.DictOp Prim.DictEditValue) args -> locals args ++ concatMap handed args
          _ -> Specialize.children_ handed e
      locals args = [x | Core.Expr (Core.EVar x) _ _ <- args]
      pairs = renames e0
      grow known =
        let next = foldr (\(y, x) acc -> if Set.member y acc then Set.insert x acc else acc) known pairs
         in if next == known then known else grow next
   in grow (Set.fromList (handed e0))

-- | A local bound to another, and a pattern's binder to the local its
-- scrutinee is: natively the inliner opens a @Set@'s twin, and the @Dict@
-- written is the binder of a @case@ on the @Set@.
renames :: Core.Expr -> [(Name, Name)]
renames e =
  case Core._exprValue e of
    Core.ELet binds _ ->
      [(Core._binderName b, x) | Core.Bind b (Core.Expr (Core.EVar x) _ _) <- binds] ++ Specialize.children_ renames e
    Core.ECase (Core.Expr (Core.EVar x) _ _) alts _ ->
      [(y, x) | Core.Alt pattern _ <- alts, y <- Set.toList (Refs.patternBinders pattern)] ++ Specialize.children_ renames e
    _ -> Specialize.children_ renames e

-- | Each global's parameters it writes in place, by position: one handed,
-- itself or through a name 'renames' binds to it, to a writing primitive's
-- node or to a parameter another global writes, to a fixed point. A global
-- that makes an owner of its own writes none of its parameters, as in
-- 'writing'.
writtenParams :: [Core.Module] -> Map Core.QualName (Set Int)
writtenParams modules =
  let lambdas =
        [ (q, map Core._binderName ps, body)
        | (q, Core.Expr (Core.ELam ps body) _ _) <- definitions modules,
          not (makesOwner body)
        ]
      step known =
        Map.fromList
          [ (q, found)
          | (q, ps, body) <- lambdas,
            let group = aliases body,
            let handed = Set.unions (map group (handedTo known body)),
            let found = Set.fromList [i | (i, p) <- zip [0 ..] ps, Set.member p handed],
            not (Set.null found)
          ]
      fixed known =
        let next = step known
         in if next == known then known else fixed next
   in fixed Map.empty

-- | The locals an expression hands to a write: a writing primitive's node,
-- and a call's argument at a parameter its global writes.
handedTo :: Map Core.QualName (Set Int) -> Core.Expr -> [Name]
handedTo known e =
  here ++ Specialize.children_ (handedTo known) e
  where
    here =
      case (primNode e, Core._exprValue e) of
        (Just (Core.Expr (Core.EVar x) _ _), _) -> [x]
        (_, Core.EApp (Core.Expr (Core.EGlobal g) _ _) args) -> writtenBy known g args
        _ -> []

-- | The locals a call of @g@ hands to the parameters it writes: none when
-- it is handed an owner made there, a loop's entry opened by the inliner,
-- whose loop writes only the nodes it makes, as 'makesOwner' says of the
-- entry itself.
writtenBy :: Map Core.QualName (Set Int) -> Core.QualName -> [Core.Expr] -> [Name]
writtenBy known g args
  | any freshOwner args = []
  | otherwise =
      [x | Just ws <- [Map.lookup g known], (i, Core.Expr (Core.EVar x) _ _) <- zip [0 ..] args, Set.member i ws]
  where
    freshOwner a =
      case Core._exprValue a of
        Core.EPrim (Prim.DictOp Prim.DictOwner) _ -> True
        _ -> False

-- | The names one definition binds to each other ('renames'): a name and
-- every other name for what it holds. A @let@'s @d1 = d@ is the same value
-- both ways; a pattern's binder is part of its scrutinee one way, since
-- writing a @Set@'s @Dict@ writes the @Set@ while writing a node writes
-- none of the children matched from it before.
aliases :: Core.Expr -> Name -> Set Name
aliases body =
  let pairs = renames body
      same = [(x, b) | (b, x) <- letRenames body]
      edges = Map.fromListWith Set.union [(a, Set.singleton b) | (a, b) <- pairs ++ same]
      reach seen frontier =
        case frontier of
          [] -> seen
          n : rest ->
            let new = Set.toList (Set.difference (Map.findWithDefault Set.empty n edges) seen)
             in reach (foldr Set.insert seen new) (new ++ rest)
   in \n -> reach (Set.singleton n) [n]

-- | A @let@'s binder bound to another local, @d1 = d@, as a pair.
letRenames :: Core.Expr -> [(Name, Name)]
letRenames e =
  case Core._exprValue e of
    Core.ELet binds _ ->
      [(Core._binderName b, x) | Core.Bind b (Core.Expr (Core.EVar x) _ _) <- binds] ++ Specialize.children_ letRenames e
    _ -> Specialize.children_ letRenames e

-- | Each read of a local, in evaluation order, after it was handed to a
-- parameter that 'writtenParams' says is written in place, or to a writing
-- primitive's node: what it reads is what was written. Core's @let@ is
-- strict and sequential and a call's arguments are evaluated left to right
-- before it. A @case@'s alternatives are each walked from what its
-- scrutinee left, and a local handed in any one of them is handed after the
-- @case@. A join is walked from what was handed at the jumps to it, to a
-- fixed point, since joins jump to each other and a loop's to itself; a
-- jump is the end of its path. A name bound again, by a @let@ or a pattern
-- in a loop's body, holds a new value. A lambda's body is walked from what was
-- handed where it is made, less its own parameters, and what it hands stays
-- inside it: a loop's join takes its function's parameters' names
-- ("Core.Pass.TailCall"), each a new binding every time round.
readsAfterWrite :: Map Core.QualName (Set Int) -> Core.Expr -> [String]
readsAfterWrite known body0 =
  _problems (walk Set.empty body0)
  where
    group = aliases body0
    consume names handed = Set.union handed (Set.unions (map group names))
    without ps = flip Set.difference (Set.fromList (map Core._binderName ps))
    walk handed e =
      case Core._exprValue e of
        Core.EVar x
          | Set.member x handed ->
              Walked ["the local " ++ Name.toChars x ++ " is read after it was handed to a write in place"] handed Map.empty
          | otherwise -> Walked [] handed Map.empty
        Core.EApp f args ->
          let w = walkAll handed (f : args)
              written =
                case Core._exprValue f of
                  Core.EGlobal g -> writtenBy known g args
                  _ -> []
           in w {_after = consume written (_after w)}
        Core.EPrim _ args ->
          let w = walkAll handed args
           in w {_after = consume [x | Just (Core.Expr (Core.EVar x) _ _) <- [primNode e]] (_after w)}
        Core.ELet binds body ->
          let step acc (Core.Bind b v) =
                let w = walk (_after acc) v
                 in Walked (_problems acc ++ _problems w) (Set.delete (Core._binderName b) (_after w)) (Map.unionWith Set.union (_jumps acc) (_jumps w))
              w0 = List.foldl' step (Walked [] handed Map.empty) binds
              wb = walk (_after w0) body
           in Walked (_problems w0 ++ _problems wb) (_after wb) (Map.unionWith Set.union (_jumps w0) (_jumps wb))
        Core.ELetRec binds body ->
          let w = walk handed body
           in w {_problems = concatMap (_problems . walk handed . Core._bindValue) binds ++ _problems w}
        Core.ELam ps body ->
          Walked (_problems (walk (without ps handed) body)) handed Map.empty
        Core.ECase scrut alts fallback ->
          let w = walk handed scrut
              branches =
                [walk (Set.difference (_after w) (Refs.patternBinders pattern)) b | Core.Alt pattern b <- alts]
                  ++ map (walk (_after w)) (Maybe.maybeToList fallback)
           in Walked (_problems w ++ concatMap _problems branches) (Set.unions (map _after branches)) (Map.unionsWith Set.union (_jumps w : map _jumps branches))
        Core.EJump j args ->
          let w = walkAll handed args
           in Walked (_problems w) Set.empty (Map.insertWith Set.union j (_after w) (_jumps w))
        Core.EJoin binds body ->
          let w = walk handed body
              names = map (Core._binderName . Core._bindBinder) binds
              enter entries (Core.Bind b v) =
                let from = Map.findWithDefault handed (Core._binderName b) entries
                 in case Core._exprValue v of
                      Core.ELam ps inner -> walk (without ps from) inner
                      _ -> walk from v
              settle entries =
                let walked = map (enter entries) binds
                    more = Map.unionsWith Set.union (entries : map (Map.filterWithKey (\k _ -> k `elem` names) . _jumps) walked)
                 in if more == entries then (entries, walked) else settle more
              (_, joined) = settle (Map.filterWithKey (\k _ -> k `elem` names) (_jumps w))
              outer = Map.filterWithKey (\k _ -> k `notElem` names) (Map.unionsWith Set.union (_jumps w : map _jumps joined))
           in Walked (_problems w ++ concatMap _problems joined) (Set.unions (_after w : map _after joined)) outer
        _ ->
          walkAll handed (Specialize.children_ (: []) e)
    walkAll handed es =
      List.foldl'
        (\acc x -> let w = walk (_after acc) x in Walked (_problems acc ++ _problems w) (_after w) (Map.unionWith Set.union (_jumps acc) (_jumps w)))
        (Walked [] handed Map.empty)
        es

-- | What a walk of 'readsAfterWrite' found, what is handed when it ends,
-- and what was handed at each jump to a join it did not bind.
data Walked = Walked
  { _problems :: [String],
    _after :: Set Name,
    _jumps :: Map Name (Set Name)
  }
