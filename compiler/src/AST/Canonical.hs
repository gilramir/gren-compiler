{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wall #-}

module AST.Canonical
  ( Expr (..),
    Expr_ (..),
    ExternImpl (..),
    ExternLanguage (..),
    ExternBody (..),
    NodeId (..),
    unnumbered,
    aliasInvariant,
    at,
    exprId,
    exprRegion,
    exprValue,
    CaseBranch (..),
    FieldUpdate (..),
    CtorOpts (..),
    -- definitions
    Def (..),
    Refinement (..),
    AliasRefinement (..),
    FieldElement (..),
    RefinementStep (..),
    Enclosing (..),
    Decls (..),
    -- patterns
    Pattern,
    Pattern_ (..),
    PatternRecordField,
    PatternRecordField_ (..),
    PatternCtorArg (..),
    -- types
    Annotation (..),
    FreeVars,
    Class (..),
    Type (..),
    AliasType (..),
    FieldType (..),
    fieldsToList,
    -- modules
    Module (..),
    Meant (..),
    Alias (..),
    Binop (..),
    OpTarget (..),
    ClassDecl (..),
    Instance (..),
    InstanceHead (..),
    InstanceKey (..),
    instanceKey,
    instanceType,
    instanceMethodName,
    contextOrder,
    Origin (..),
    isAbstract,
    isExposed,
    Union (..),
    Ctor (..),
    Exports (..),
    Export (..),
  )
where

{- Creating a canonical AST means finding the home module for all variables.
So if you have L.map, you need to figure out that it is from the core/core
package in the List module.

In later phases (e.g. type inference, exhaustiveness checking, optimization)
you need to look up additional info from these modules. What is the type?
What are the alternative type constructors? These lookups can be quite costly,
especially in type inference. To reduce costs the canonicalization phase
caches info needed in later phases. This means we no longer build large
dictionaries of metadata with O(log(n)) lookups in those phases. Instead
there is an O(1) read of an existing field! I have tried to mark all
cached data with comments like:

-- CACHE for exhaustiveness
-- CACHE for inference

So it is clear why the data is kept around.
-}

import AST.Source qualified as Src
import AST.Utils.Binop qualified as Binop
import Control.Monad (liftM, liftM2, liftM3, liftM4, replicateM)
import Core.Prim qualified as Prim
import Data.Binary
import Data.Index qualified as Index
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Name (Name)
import Data.Name qualified as Name
import Data.Set qualified as Set
import Gren.Float qualified as EF
import Gren.ModuleName qualified as ModuleName
import Gren.String qualified as ES
import Reporting.Annotation qualified as A

-- EXPRESSIONS

-- | A node's identity, distinct from its region.
--
-- A region cannot serve as one: `detectCycles` in `Canonicalize.Expression`
-- gives every nested `Let` of a `let` block the same `letRegion`, and `Parens`
-- hands the outer region to the inner expression. Both are correct for
-- reporting and useless for identity.
--
-- Types are recorded per node during solving and joined back on afterwards
-- (`docs/m1a-node-types.md`), which is what Core needs and what nothing before
-- Core did.
newtype NodeId = NodeId Int
  deriving (Eq, Ord, Show)

-- | What canonicalization builds every node with. `Canonicalize.NodeId.number`
-- replaces them all in one fixed traversal, so numbering is deterministic by
-- construction rather than by discipline (C6).
unnumbered :: NodeId
unnumbered = NodeId 0

data Expr = Expr !NodeId !A.Region Expr_
  deriving (Show)

-- | One implementation of an extern: the language (D77's table) and its names,
-- as the source wrote them.
data ExternImpl = ExternImpl ExternLanguage [ES.String]
  deriving (Show)

-- | D77's three extern languages. The order is the order implementations are
-- kept in, so it is part of what makes an extern's Core one value (C6).
data ExternLanguage
  = ExternJs
  | ExternErlang
  | ExternC
  deriving (Eq, Ord, Show)

-- | Build an unnumbered node. The counterpart of `A.At`, which `Expr` no
-- longer is.
at :: A.Region -> Expr_ -> Expr
at = Expr unnumbered

exprId :: Expr -> NodeId
exprId (Expr nid _ _) = nid

exprRegion :: Expr -> A.Region
exprRegion (Expr _ region _) = region

exprValue :: Expr -> Expr_
exprValue (Expr _ _ value) = value

-- CACHE Annotations for type inference
data Expr_
  = VarLocal Name
  | VarTopLevel ModuleName.Canonical Name
  | VarKernel Name Name
  | -- | A primitive, named by @core@ through @\@prim@ (@docs/core.md@ C13).
    --
    -- The annotation is the __table's__ (@Canonicalize.Prim.primType@), not
    -- the one @core@ wrote: checking the declaration against the table is the
    -- same act as inferring this node against it, so the check is unification
    -- rather than a second comparison written by hand.
    VarPrim Prim.PrimOp Annotation
  | -- | The body of an @\@extern@ declaration (@ffi.md@ F1,
    -- @m1b-extern.md@ §H12): its name, its implementations sorted by language,
    -- whether it is pure, and the annotation it was declared with.
    --
    -- The annotation is the __declaration's__, because for an extern the
    -- declared type is the contract (F1) and there is no table to check it
    -- against. It is a definition's whole body and appears nowhere else;
    -- "Core.Lower.Module" moves the definition to 'Core.AST._moduleExterns'.
    VarExtern Name [ExternImpl] Bool Annotation
  | VarForeign ModuleName.Canonical Name Annotation
  | VarCtor CtorOpts ModuleName.Canonical Name Index.ZeroBased Annotation
  | VarDebug ModuleName.Canonical Name Annotation
  | -- | A use of a class method: the class, the class's parameter, the
    -- method's name and the signature the class published for it.
    --
    -- Not a 'VarForeign' with extra fields, because it names nothing that is
    -- defined: a method has no binding (§G19.2) and what a use of one compiles
    -- to is whatever instance the /type at this use site/ picks. The class
    -- parameter is carried rather than recovered from the annotation's
    -- constraints, because a method's own context may name the class being
    -- declared on a second variable (§G21.1) and then there would be two
    -- candidates for the one this method is a method of.
    VarMethod Class Name Name Annotation
  | VarOperator Name ModuleName.Canonical Name Annotation -- CACHE real name for optimization
  | Chr ES.String
  | Str ES.String
  | Int Integer
  | Float EF.Float
  | Array [Expr]
  | Negate Expr
  | -- | @(e : T)@ (D358, @docs\/expr-annotation.md@ §EA8). The annotation's
    -- variables are scoped as a @let@ signature's are: one the enclosing
    -- signature binds is that variable, and any other is the annotation's own.
    -- Nothing after the type checker has a use for the node: 'Type.Resolve'
    -- and the Core lowering look straight through it.
    Annotated Expr Annotation
  | -- | A use of an infix operator, with what its declaration named
    -- ('OpTarget') and the signature that name published.
    Binop Name OpTarget Annotation Expr Expr
  | Lambda [Pattern] Expr
  | Call Expr [Expr]
  | If [(Expr, Expr)] Expr
  | Let Def Expr
  | LetRec [Def] Expr
  | LetDestruct Pattern Expr Expr
  | Case Expr [CaseBranch]
  | Accessor Name
  | Access Expr (A.Located Name)
  | Update Expr (Map.Map (A.Located Name) FieldUpdate)
  | Record (Map.Map (A.Located Name) Expr)
  deriving (Show)

data CaseBranch
  = CaseBranch Pattern Expr
  deriving (Show)

data FieldUpdate
  = FieldUpdate A.Region Expr
  deriving (Show)

-- DEFS

-- | The 'NodeId' on 'Def' is the *un*typed definition's type
-- (`docs/m1a-node-types.md` §N9): its argument patterns bind names that Core
-- needs types for, and a pattern's type is derivable top-down from the type of
-- the thing it destructures — except here, where there is no signature and
-- nothing recorded the function type the solver built. 'TypedDef' needs no id
-- because it already caches a 'Type' per argument.
data Def
  = Def NodeId (A.Located Name) [Pattern] Expr
  | -- | The last field is the signature's named arguments and result, each
    -- with its predicate if it is refined (geng-lang @m4-refine.md@ D814,
    -- §RF17). Empty for every signature that names nothing.
    TypedDef (A.Located Name) FreeVars [(Pattern, Type)] Expr Type [Refinement]
  deriving (Show)

-- | A named argument or result of a signature, @(i : Int where 0 <= i)@.
--
-- The path says where in the signature's type it is written, so that it does
-- not depend on how many patterns the definition happens to take: @[Arg 1]@ is
-- the second argument, @[Result]@ the last arrow's target, and @[Arg 1, Arg
-- 0]@ the first argument of a callback that is the second argument. The type
-- is the named type with the name taken off, and the region the whole of what
-- was written, its parentheses included. The predicate is a @Bool@
-- expression whose 'VarLocal's are the signature's names; the type checker
-- reads its operators at @Int@ signatures rather than their classes' (§RF17),
-- and they keep their own annotations here, so that the elaborator and the
-- lowering treat them as a body's (§RF18).
--
-- A @let@'s predicate may also read an argument named by a signature it is
-- defined inside (D823); each such name it reads is in '_ref_enclosing'.
data Refinement = Refinement
  { _ref_region :: A.Region,
    _ref_path :: [RefinementStep],
    _ref_name :: A.Located Name,
    _ref_type :: Type,
    _ref_predicate :: Maybe Expr,
    -- | The predicate as written (D812), empty when there is none.
    _ref_source :: String,
    -- | Whether @taken@ is written before the name (geng-lang @m4-own.md@
    -- D920): the function takes the argument's value.
    _ref_taken :: Bool,
    _ref_enclosing :: [Enclosing]
  }
  deriving (Show)

-- | A name an enclosing signature gives (D823): the definition whose
-- signature it is, and the name's place and type there as in 'Refinement'.
-- No two levels give the same name, so the name alone says which it is.
data Enclosing = Enclosing
  { _enc_def :: Name,
    _enc_name :: A.Located Name,
    _enc_path :: [RefinementStep],
    _enc_type :: Type
  }
  deriving (Show)

-- | A step of a name's place in its signature: an argument of an arrow, its
-- result, an element of the @Array@, @Array.Builder@ or @Set@ there or the
-- value of the @Dict@ there (geng-lang @m4-refine-wrap.md@ §WR30, Dgmk25;
-- §WR46), or a key of the @Dict@ there (§WR46, Dgmk35). An element or a key
-- is only ever the last step.
data RefinementStep
  = Arg Int
  | Result
  | Element
  | Key
  | -- | A record's field (geng-lang @m4-refine-wrap.md@ §WR61, Dgmk40),
    -- after the positional steps and before an element or a key.
    Field Name
  deriving (Eq, Show)

-- DECLARATIONS

data Decls
  = Declare Def Decls
  | DeclareRec Def [Def] Decls
  | SaveTheEnvironment
  deriving (Show)

-- PATTERNS

type Pattern =
  A.Located Pattern_

data Pattern_
  = PAnything
  | PVar Name
  | PRecord [PatternRecordField]
  | PAlias Pattern Name
  | PArray [Pattern]
  | PBool Union Bool
  | PChr ES.String
  | PStr ES.String
  | PInt Integer
  | PCtor
      { _p_home :: ModuleName.Canonical,
        _p_type :: Name,
        _p_union :: Union,
        _p_name :: Name,
        _p_index :: Index.ZeroBased,
        _p_args :: [PatternCtorArg]
      }
  deriving (Show)

type PatternRecordField = A.Located PatternRecordField_

data PatternRecordField_ = PRFieldPattern Name Pattern
  deriving (Show)

-- CACHE _p_home, _p_type, and _p_vars for type inference
-- CACHE _p_index to replace _p_name in PROD code gen
-- CACHE _p_opts to allocate less in PROD code gen
-- CACHE _p_alts and _p_numAlts for exhaustiveness checker

data PatternCtorArg = PatternCtorArg
  { _index :: Index.ZeroBased, -- CACHE for destructors/errors
    _type :: Type, -- CACHE for type inference
    _arg :: Pattern
  }
  deriving (Show)

-- TYPES

data Annotation = Forall FreeVars Type
  deriving (Eq, Show)

-- | The variables an annotation binds, and what each is constrained by.
--
-- The payload is where a constraint lives (D111): `Eq a =>` says something
-- about the binder `a`, not about any type written to its right, so it
-- qualifies the annotation rather than appearing inside `Type`. `[]` is an
-- unconstrained variable, which is every variable until a class declaration
-- gives one something to point at.
type FreeVars = Map.Map Name [Class]

-- | A class named in a constraint, resolved to the module that declares it.
data Class = Class ModuleName.Canonical Name
  deriving (Eq, Ord, Show)

data Type
  = TLambda Type Type
  | TVar Name
  | TType ModuleName.Canonical Name [Type]
  | TRecord (Map.Map Name FieldType) (Maybe Name)
  | TAlias ModuleName.Canonical Name [(Name, Type)] AliasType
  deriving (Eq, Show)

-- | An alias's body, with whether the alias is nominal: refined, by an
-- invariant or by its fields' elements (geng-lang @m4-refine-t1.md@
-- Dnene68). A nominal alias of a closed record is a type of its own in the
-- type checker: a record becomes one only where it is built as one.
data AliasType
  = Holey Bool Type
  | Filled Bool Type
  deriving (Eq, Show)

data FieldType = FieldType {-# UNPACK #-} !Word16 Type
  deriving (Eq, Show)

-- NOTE: The Word16 marks the source order, but it may not be available
-- for every canonical type. For example, if the canonical type is inferred
-- the orders will all be zeros.
--
fieldsToList :: Map.Map Name FieldType -> [(Name, Type)]
fieldsToList fields =
  let getIndex (_, FieldType index _) =
        index
      dropIndex (name, FieldType _ tipe) =
        (name, tipe)
   in map dropIndex (List.sortOn getIndex (Map.toList fields))

-- MODULES

data Module = Module
  { _name :: ModuleName.Canonical,
    _exports :: Exports,
    _docs :: Src.Docs,
    _decls :: Decls,
    _unions :: Map.Map Name Union,
    _aliases :: Map.Map Name Alias,
    -- | The classes this module declares (`docs/m1b-classes.md` §G20). Not in
    -- '_decls', because a method is not a top-level binding and nothing may
    -- ever ask one for a body (§G19.2).
    _classes :: Map.Map Name ClassDecl,
    -- | The instances this module declares (`docs/m1b-classes.md` §G22).
    --
    -- Keyed rather than listed, because 'InstanceKey' is what makes two
    -- instances the same instance and a map is the check: a second
    -- @instance Eq Path@ has nowhere to go. The module's __own__ instances
    -- only; what a module makes /visible/ is its imports' closure and lives in
    -- 'Gren.Interface', which is where the closure can be assembled (D122).
    _instances :: Map.Map InstanceKey Instance,
    _binops :: Map.Map Name Binop,
    -- | The extern declarations with a Geng body (D222, @m1b-json.md@ §O17),
    -- by name. Each one's definition is an ordinary 'TypedDef' in '_decls',
    -- and "Core.Lower.Module" makes it an extern entry beside its binding.
    _externBodies :: Map.Map Name ExternBody,
    -- | The values declared under @\@capability@ (D258, @m1b-source.md@
    -- §SO12.4). "Nitpick.Capability" refuses a reference to one from a module
    -- of another package, unless that module is the application's.
    _capabilities :: Set.Set Name,
    -- | The values declared under @\@inline@ (D545), which lowering hands
    -- Core for the inliner.
    _inlines :: Set.Set Name,
    -- | The custom types declared under @\@affine@ (geng-lang @m4-own.md@
    -- D921), which lowering marks in Core for the ownership checker.
    _affines :: Set.Set Name,
    -- | Each constructor whose argument is a refined alias or a record with
    -- refined fields, with that refinement: the constructor's contract, which
    -- lowering gives its Core constructor for the refinement checker
    -- (geng-lang @m4-refine-t1.md@ TO13).
    _ctorRefinements :: Map.Map Name AliasRefinement,
    -- | The values declared under @\@measure@ (geng-lang @m4-refine-t1.md@
    -- TO14), held to a measure's rules: lowering lists them in Core for the
    -- refinement checker, and the interface for an importer's predicates.
    -- Each with its declaration's text, which the documentation keeps for
    -- @geng package diff@ (review-2026-11-21 R17).
    _measures :: Map.Map Name String,
    -- | Each @meant@ in the module, sorted by where it is (geng-lang
    -- @m4-refine-t1.md@ TO23): lowering lists them in Core for the refinement
    -- checker, which holds each to being a fallback's value. The expressions
    -- themselves are in '_decls' as if no @meant@ were written.
    _meant :: [Meant],
    -- | Each constructor's doc comment, by name, its text trimmed (geng-lang
    -- @m4-refine-t1.md@ TO24): lowering gives it its Core constructor, for
    -- the refinement checker's reasons. No other stage reads it.
    _ctorDocs :: Map.Map Name Name,
    -- | The values declared under @\@candidate@ (geng-lang
    -- @m4-refine-wrap.md@ §WR11), held to a candidate's rules: lowering lists
    -- them in Core, and the refinement checker asks their refinements
    -- without requiring them.
    _candidates :: Set.Set Name,
    -- | Each constructor whose argument is a record a field of which names
    -- its elements, with those names (geng-lang @m4-refine-wrap.md@ §WR62,
    -- Dgmk40), each at @[Arg 0, Field f, Element]@ or its key's: part of
    -- the constructor's contract, as '_ctorRefinements' is.
    _ctorElements :: Map.Map Name [Refinement]
  }

-- | A fallback marked as meant (geng-lang @m4-refine-t1.md@ TO23): the
-- region of the whole @meant Reason expr@, which is the region its
-- expression has in '_decls', and the reason, a constructor with no
-- arguments: its type's module and name, and its own name.
data Meant = Meant
  { _meantRegion :: A.Region,
    _meantHome :: ModuleName.Canonical,
    _meantType :: Name,
    _meantReason :: Name
  }
  deriving (Show)

-- | An extern's rows, when the declaration has a Geng body: its
-- implementations sorted by language, and whether it is pure.
data ExternBody = ExternBody [ExternImpl] Bool
  deriving (Show)

-- | A type alias: its variables, its body with any name taken off, and the
-- name and predicate the body gives its value when it is refined, as
-- @type alias Nat = (n : Int where 0 <= n)@ is (geng-lang @m4-refine.md@
-- §RF35, D867). Its last part is the elements its record's fields name
-- (geng-lang @m4-refine-wrap.md@ §WR32, Dgmk28), only on an alias with no
-- parameters whose body is a closed record.
data Alias = Alias [Name] Type (Maybe AliasRefinement) [FieldElement]
  deriving (Eq, Show)

-- | An element of an array a record alias's field holds, named and refined
-- there (geng-lang @m4-refine-wrap.md@ §WR32, Dgmk28): @cells : Array (c :
-- Int where 0 <= c && c < 256)@. Its predicate reads the element's name and
-- the record, named @_fe_record@, through its fields, as a field's predicate
-- reads them (Dnene15). Two are the same when their field, names and source
-- are, as two refinements are.
data FieldElement = FieldElement
  { _fe_field :: Name,
    _fe_record :: Name,
    _fe_name :: Name,
    _fe_type :: Type,
    _fe_predicate :: Expr,
    _fe_source :: String
  }
  deriving (Show)

instance Eq FieldElement where
  a == b = _fe_field a == _fe_field b && _fe_record a == _fe_record b && _fe_name a == _fe_name b && _fe_source a == _fe_source b

-- | A refined alias with no parameters whose body is a closed record: a type
-- invariant (geng-lang @m4-refine-t1.md@ TO17, Dnene22), its predicate
-- numbered, typed and lowered as a constructor's contract is. An alias of
-- another alias is not one of its own: its shape is the other's, declared
-- where that one is.
aliasInvariant :: Alias -> Maybe AliasRefinement
aliasInvariant (Alias vars body refinement _) =
  case (vars, refinement, body) of
    ([], Just r, TRecord _ Nothing) -> Just r
    _ -> Nothing

-- | A refined alias's name and predicate. The predicate is canonical, over the
-- one name, and goes in the interface (D871): a module that uses another's
-- alias expands it into its own signatures, so a changed predicate is a
-- changed interface. Two are the same when their name and source are, the
-- predicate being canonicalized from the source in the alias's module.
data AliasRefinement = AliasRefinement
  { _ar_name :: Name,
    _ar_predicate :: Expr,
    _ar_source :: String
  }
  deriving (Show)

instance Eq AliasRefinement where
  a == b = _ar_name a == _ar_name b && _ar_source a == _ar_source b

-- | @class Eq a where eq : a -> a -> Bool@, canonicalized.
--
-- The methods are a 'Map.Map' rather than a list because two of them may not
-- share a name and because ascending order is the one Core wants: C2 asks for
-- an order that two frontends agree on without having to agree on a traversal,
-- and alphabetical is the same answer record fields get.
--
-- Each method's 'Annotation' is its __published signature__, not the type
-- written in the class body: the class parameter carries a constraint naming
-- the class being declared, which is §G19.1's reason a class declaration needs
-- no environment to canonicalize.
data ClassDecl = ClassDecl
  { _cl_param :: Name,
    _cl_methods :: Map.Map Name Annotation
  }
  deriving (Eq, Show)

-- | What two instances have to differ in, and all resolution ever looks up.
--
-- The class and the head's __type constructor__. D11 keeps a class
-- single-parameter, and §G22.1 keeps an instance head a constructor applied to
-- arguments, so this pair identifies an instance exactly — which is what makes
-- resolution a lookup rather than a search over a list, and makes overlap
-- something a 'Map.Map' rejects rather than something a pass has to hunt for.
data InstanceKey = InstanceKey !Class !ModuleName.Canonical !Name
  deriving (Eq, Ord, Show)

-- | @instance Eq a => Eq (Array a)@ without its bodies, which is everything a
-- dependent module needs (D114): an instance is chosen by its head and
-- discharged through its context, and nothing outside the declaring module
-- ever reads a method's definition.
--
-- The head is stored split — a type constructor and its arguments — rather
-- than as a 'Type'. §G22.1's rule is that an instance head /is/ a constructor
-- applied to arguments, and storing it that way is the difference between a
-- rule checked once and remembered and a rule the representation cannot
-- express a violation of. 'instanceKey' is total because of it.
data InstanceHead = InstanceHead
  { -- | The module that declares it, so a witness can be named.
    _ih_home :: ModuleName.Canonical,
    _ih_class :: Class,
    -- | The head's type constructor: @Array@ of @Eq (Array a)@.
    _ih_con :: ModuleName.Canonical,
    _ih_conName :: Name,
    -- | Its arguments: @[a]@ of @Eq (Array a)@.
    _ih_args :: [Type],
    -- | The name the declaring module gave this instance, so that a call it
    -- resolves has something to refer to (§G23).
    --
    -- Published rather than derived from the key at each end, because
    -- deriving one would have to flatten two module names into a name and
    -- there is no separator that keeps that injective. The declaring module
    -- sees all of its own instances, so it can pick a name that is unique
    -- among them and say what it picked, which is one rule instead of two
    -- that have to agree.
    _ih_witness :: Name,
    -- | @Eq a =>@, resolved onto the variables the head binds, exactly as an
    -- annotation's context is resolved onto the ones its type binds.
    _ih_context :: FreeVars,
    -- | The class's methods at this head: @eq : Array a -> Array a -> Bool@
    -- for @instance Eq a => Eq (Array a)@, which is 'Canonicalize.Instance'
    -- specializing the class's published signature and is the same type the
    -- method's own definition is checked against.
    --
    -- Carried here rather than looked up in the class, because building a
    -- witness for this instance is something a module that cannot /name/ the
    -- class still has to do: an instance is global (§G6) and its context may
    -- mention a class private to somewhere else, so the head has to be
    -- self-sufficient in the way the class table is not.
    _ih_methods :: Map.Map Name Type
  }
  deriving (Eq, Show)

-- | An instance declaration: its head and the methods under it.
--
-- Each method is a 'TypedDef' whose annotation is the class's published
-- signature with the class parameter replaced by the head, so an instance body
-- is checked by exactly the machinery a top-level annotated definition is
-- checked by. They are not in '_decls': a method is not a top-level binding
-- (§G19.2), and two instances of the same class define the same method name.
data Instance = Instance
  { _in_head :: InstanceHead,
    _in_origin :: Origin,
    _in_methods :: Map.Map Name Def,
    -- | Where it was asked for: the instance declaration, or the @\@derive@
    -- attribute or type that derived it. The documentation finds a written
    -- instance's doc comment by it, and points its errors at it (geng-lang
    -- @geng-doc.md@ Dgmk46).
    _in_region :: A.Region
  }
  deriving (Show)

-- | Who wrote the instance: an author, or @\@derive@ (`classes.md` §2.1).
--
-- It changes nothing about how the instance is checked or resolved — a derived
-- instance is an ordinary one, which is the point of generating 'Can' rather
-- than code — and it is carried because Core distinguishes them and because a
-- reader of a Core dump should not have to guess.
data Origin
  = Written
  | Derived
  deriving (Eq, Show)

instanceKey :: InstanceHead -> InstanceKey
instanceKey head_ =
  InstanceKey (_ih_class head_) (_ih_con head_) (_ih_conName head_)

-- | The type the instance is for: @Array a@ of @Eq (Array a)@.
instanceType :: InstanceHead -> Type
instanceType head_ =
  TType (_ih_con head_) (_ih_conName head_) (_ih_args head_)

-- | What one of the instance's methods is called in Core.
--
-- An instance method /is/ a Core binding (D123) even though it is not a Gren
-- one, because a resolved call has to name the code it calls. The name is the
-- instance's plus the method's, and it cannot collide with a written name: a
-- Gren identifier has no @$@ in it.
instanceMethodName :: InstanceHead -> Name -> Name
instanceMethodName head_ method =
  Name.sepBy 0x24 (_ih_witness head_) method

-- | A context's constraints, in the one order everything downstream uses:
-- by variable and then by class, both ascending.
--
-- Three lists have to agree about it and none of them can see the others: the
-- constraint list Core writes on a quantified type (@Core.Lower.Type@), the
-- witness parameters a constrained definition binds, and the witness arguments
-- a use site passes. They agree because they are this function rather than
-- three traversals that happen to sort the same way — the same reason C2 fixes
-- an order for record fields instead of trusting a `Map`.
--
-- __There used to be a second list__, 'witnessOrder', which was this one
-- without the closed classes: D130 had a closed class discharged by
-- unification, with no instances and no methods, so it cost a definition no
-- parameter and a call site no argument. D144 ends that. A closed class has
-- methods now — `Num`'s @add@ has to be one body per member once an `Int` is
-- 32 bits wide (@docs\/m1b-int.md@ §I11) — and a method needs an instance to
-- come out of, so a closed constraint is passed a witness exactly like an open
-- one. What "closed" still means is membership: a table in "Type.Class" that
-- the unifier reads, and a package other than `core` may not add to it.
contextOrder :: FreeVars -> [(Name, Class)]
contextOrder freeVars =
  [ (var, cls)
  | (var, classes) <- Map.toAscList freeVars,
    cls <- List.sort classes
  ]

data Binop = Binop_ Binop.Associativity Binop.Precedence Name
  deriving (Eq, Show)

-- | What an infix declaration's right-hand side named.
--
-- Until D138 there was only one answer: an infix names a binding in its own
-- module, and 'OpValue' carries the 'ModuleName.Canonical' and 'Name' to call.
-- @infix right 5 (++) = append@ names `Appendable`'s method instead, and a
-- method is not a binding (§G19.2) — there is nothing to call until the type
-- at the use site has picked an instance. So 'OpMethod' carries what
-- 'VarMethod' carries, the class, its parameter and the method's name, and a
-- use of the operator resolves exactly as a use of the method does.
data OpTarget
  = OpValue ModuleName.Canonical Name
  | OpMethod Class Name Name
  deriving (Eq, Show)

data Union = Union
  { _u_vars :: [Name],
    _u_alts :: [Ctor],
    _u_numAlts :: Int, -- CACHE numAlts for exhaustiveness checking
    _u_opts :: CtorOpts -- CACHE which optimizations are available
  }
  deriving (Eq, Show)

data CtorOpts
  = Normal
  | Enum
  | Unbox
  deriving (Eq, Ord, Show)

data Ctor = Ctor Name Index.ZeroBased Int [Type] -- CACHE length args
  deriving (Eq, Show)

-- EXPORTS

data Exports
  = ExportEverything A.Region
  | Export (Map.Map Name (A.Located Export))
  deriving (Show)

-- | Whether a type's structure is private (`classes.md` §2.5).
--
-- A custom type exposed __without__ its constructors is abstract: its module is
-- the only place that can see what it is made of, so structural derivation
-- would publish a meaning nobody agreed to and, for `Dict` and `Set`, would
-- publish a wrong one.
--
-- Everything else is transparent, including a type the module does not expose
-- at all. Structure is the meaning when structure is public, and a private
-- type's structure is public to everyone who can name it — which is the module
-- that declares it and nobody else.
isAbstract :: Exports -> Name -> Bool
isAbstract exports name =
  case exports of
    ExportEverything _ ->
      False
    Export dict ->
      case Map.lookup name dict of
        Just (A.At _ ExportUnionClosed) -> True
        _ -> False

-- | Whether a module exposes a name at all, with its constructors or without.
isExposed :: Exports -> Name -> Bool
isExposed exports name =
  case exports of
    ExportEverything _ ->
      True
    Export dict ->
      Map.member name dict

data Export
  = ExportValue
  | ExportBinop
  | ExportAlias
  | ExportClass
  | ExportUnionOpen
  | ExportUnionClosed
  deriving (Show)

-- BINARY

instance Binary Alias where
  get = liftM4 Alias get get get get
  put (Alias a b c d) = put a >> put b >> put c >> put d

instance Binary FieldElement where
  get = FieldElement <$> get <*> get <*> get <*> get <*> getPredicate <*> get
  put (FieldElement a b c d e f) = put a >> put b >> put c >> put d >> putPredicate e >> put f

instance Binary AliasRefinement where
  get = liftM3 AliasRefinement get getPredicate get
  put (AliasRefinement a b c) = put a >> putPredicate b >> put c

-- | A predicate, which D808 keeps to literals, names, @core@'s measures, the
-- operators and @True@ and @False@, and Dnene13 widens by a name's fields
-- (geng-lang @m4-refine-t1.md@ TO5) and Dgmk6 by the remainders, methods of
-- @Integral@ (@m4-refine-wrap.md@ §WR5): only those nodes are written, unnumbered,
-- since the module that reads it numbers its own (D871).
putPredicate :: Expr -> Put
putPredicate (Expr _ region expr) =
  do
    put region
    case expr of
      Int i -> putWord8 0 >> put i
      Negate a -> putWord8 1 >> putPredicate a
      VarLocal a -> putWord8 2 >> put a
      VarForeign a b c -> putWord8 3 >> put a >> put b >> put c
      VarCtor a b c d e -> putWord8 4 >> put a >> put b >> put c >> put d >> put e
      Call f args -> putWord8 5 >> putPredicate f >> putPredicates args
      Binop a b c l r -> putWord8 6 >> put a >> putOpTarget b >> put c >> putPredicate l >> putPredicate r
      Access a f -> putWord8 7 >> putPredicate a >> put f
      VarMethod a b c d -> putWord8 8 >> put a >> put b >> put c >> put d
      _ -> error "a refined alias's predicate holds a node D808 does not allow"
  where
    putPredicates xs = put (length xs) >> mapM_ putPredicate xs

getPredicate :: Get Expr
getPredicate =
  do
    region <- get
    n <- getWord8
    Expr unnumbered region
      <$> case n of
        0 -> Int <$> get
        1 -> Negate <$> getPredicate
        2 -> VarLocal <$> get
        3 -> liftM3 VarForeign get get get
        4 -> VarCtor <$> get <*> get <*> get <*> get <*> get
        5 -> Call <$> getPredicate <*> (get >>= \len -> replicateM len getPredicate)
        6 -> Binop <$> get <*> getOpTarget <*> get <*> getPredicate <*> getPredicate
        7 -> Access <$> getPredicate <*> get
        8 -> VarMethod <$> get <*> get <*> get <*> get
        _ -> fail "binary encoding of a refined alias's predicate was corrupted"

putOpTarget :: OpTarget -> Put
putOpTarget target =
  case target of
    OpValue a b -> putWord8 0 >> put a >> put b
    OpMethod a b c -> putWord8 1 >> put a >> put b >> put c

getOpTarget :: Get OpTarget
getOpTarget =
  do
    n <- getWord8
    case n of
      0 -> liftM2 OpValue get get
      1 -> liftM3 OpMethod get get get
      _ -> fail "binary encoding of OpTarget was corrupted"

instance Binary ClassDecl where
  get = liftM2 ClassDecl get get
  put (ClassDecl a b) = put a >> put b

instance Binary InstanceKey where
  get = liftM3 InstanceKey get get get
  put (InstanceKey a b c) = put a >> put b >> put c

instance Binary InstanceHead where
  get = InstanceHead <$> get <*> get <*> get <*> get <*> get <*> get <*> get <*> get
  put (InstanceHead a b c d e f g h) = put a >> put b >> put c >> put d >> put e >> put f >> put g >> put h

instance Binary Union where
  put (Union a b c d) = put a >> put b >> put c >> put d
  get = liftM4 Union get get get get

instance Binary Ctor where
  get = liftM4 Ctor get get get get
  put (Ctor a b c d) = put a >> put b >> put c >> put d

instance Binary CtorOpts where
  put opts =
    case opts of
      Normal -> putWord8 0
      Enum -> putWord8 1
      Unbox -> putWord8 2

  get =
    do
      n <- getWord8
      case n of
        0 -> return Normal
        1 -> return Enum
        2 -> return Unbox
        _ -> fail "binary encoding of CtorOpts was corrupted"

instance Binary Annotation where
  get = liftM2 Forall get get
  put (Forall a b) = put a >> put b

instance Binary Class where
  get = liftM2 Class get get
  put (Class a b) = put a >> put b

instance Binary Type where
  put tipe =
    case tipe of
      TLambda a b -> putWord8 0 >> put a >> put b
      TVar a -> putWord8 1 >> put a
      TRecord a b -> putWord8 2 >> put a >> put b
      TAlias a b c d -> putWord8 3 >> put a >> put b >> put c >> put d
      TType home name ts ->
        let potentialWord = length ts + 5
         in if potentialWord <= fromIntegral (maxBound :: Word8)
              then do
                putWord8 (fromIntegral potentialWord)
                put home
                put name
                mapM_ put ts
              else putWord8 4 >> put home >> put name >> put ts

  get =
    do
      word <- getWord8
      case word of
        0 -> liftM2 TLambda get get
        1 -> liftM TVar get
        2 -> liftM2 TRecord get get
        3 -> liftM4 TAlias get get get get
        4 -> liftM3 TType get get get
        n -> liftM3 TType get get (replicateM (fromIntegral (n - 5)) get)

instance Binary AliasType where
  put aliasType =
    case aliasType of
      Holey nominal tipe -> putWord8 (if nominal then 2 else 0) >> put tipe
      Filled nominal tipe -> putWord8 (if nominal then 3 else 1) >> put tipe

  get =
    do
      n <- getWord8
      case n of
        0 -> liftM (Holey False) get
        1 -> liftM (Filled False) get
        2 -> liftM (Holey True) get
        3 -> liftM (Filled True) get
        _ -> fail "binary encoding of AliasType was corrupted"

instance Binary FieldType where
  get = liftM2 FieldType get get
  put (FieldType a b) = put a >> put b
