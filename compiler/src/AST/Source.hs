{-# LANGUAGE EmptyDataDecls #-}
{-# OPTIONS_GHC -Wall #-}

module AST.Source
  ( Comment,
    Comment_ (..),
    GREN_COMMENT,
    Expr,
    Expr_ (..),
    ExternImpl (..),
    VarType (..),
    ArrayEntry,
    BinopsSegment,
    IfBranch,
    CaseBranch,
    RecordField,
    Def (..),
    Pattern,
    Pattern_ (..),
    RecordFieldPattern,
    RecordFieldPattern_ (..),
    PArrayEntry,
    Type,
    Type_ (..),
    TRecordField,
    Annotation (..),
    Context (..),
    ContextEntry,
    Constraint,
    Constraint_ (..),
    SourceOrder,
    Module (..),
    getName,
    getImportName,
    Import (..),
    Value (..),
    Class (..),
    ClassMethod,
    Instance (..),
    InstanceMethod,
    Union (..),
    UnionVariant,
    Alias (..),
    Infix (..),
    Docs (..),
    DocComment (..),
    Exposing (..),
    Exposed (..),
    Privacy (..),
  )
where

import AST.SourceComments (Comment, Comment_, GREN_COMMENT)
import AST.SourceComments qualified as SC
import AST.Utils.Binop qualified as Binop
import Data.List.NonEmpty (NonEmpty)
import Data.Name (Name)
import Data.Name qualified as Name
import Gren.Float qualified as EF
import Gren.Int qualified as GI
import Gren.String qualified as ES
import Parse.Primitives qualified as P
import Reporting.Annotation qualified as A

-- EXPRESSIONS

type Expr = A.Located Expr_

data Expr_
  = Chr ES.String
  | Str ES.String ES.StringFormat
  | Int Integer GI.IntFormat
  | Float EF.Float
  | Var VarType Name
  | VarQual VarType Name Name
  | Array [ArrayEntry]
  | Op Name
  | Negate Expr
  | Binops [BinopsSegment] Expr
  | Lambda [([Comment], Pattern)] Expr SC.LambdaComments
  | Call Expr [([Comment], Expr)]
  | If [IfBranch] Expr SC.IfComments
  | -- | @meant Reason expr@: a fallback marked as meant (geng-lang
    -- @m4-refine-t1.md@ TO23). The reason is a constructor's name and its
    -- module's alias, if written; the comments are those after @meant@ and
    -- after the reason. It means @expr@; canonicalization records the mark.
    Meant (A.Located (Maybe Name, Name)) [Comment] [Comment] Expr
  | Let [([Comment], A.Located Def)] Expr SC.LetComments
  | Case Expr [CaseBranch] SC.CaseComments
  | Accessor Name
  | Access Expr (A.Located Name)
  | Update Expr [RecordField] SC.UpdateComments
  | Record [RecordField]
  | Parens [Comment] Expr [Comment]
  | -- | @(e : T)@, an annotation on a parenthesized expression (D358,
    -- @docs\/expr-annotation.md@ §EA8). It only ever appears as the expression
    -- inside a 'Parens', which is what gives it a closing bracket. The
    -- comments are those before and after the colon.
    Annotated Expr [Comment] [Comment] Type
  | -- | The body a @\@prim("i32_add")@ declaration stands for (@core.md@ C13).
    --
    -- No expression syntax produces one: a primitive declaration is an
    -- annotation with an attribute above it and no equation, and this is what
    -- the parser puts where the equation's right-hand side would have been. It
    -- is a 'Value' rather than a declaration of its own because a primitive
    -- /is/ a top-level binding — it is exposed, it is referred to, it takes
    -- part in duplicate detection — and none of that machinery is worth a
    -- second copy.
    Prim (A.Located Name)
  | -- | The body an @\@extern@ declaration stands for (@ffi.md@ F1, D42).
    --
    -- A 'Prim''s sibling for the same reason: an extern is a top-level binding
    -- with an annotation, and the attributes above it are what it is bound to.
    -- There is one 'ExternImpl' per attribute, one per implementation language,
    -- in the order they were written.
    --
    -- The expression is the declaration's Geng body, when it has one (D222,
    -- @m1b-json.md@ §O17): what a backend with no row for its language
    -- compiles. The body's arguments are the 'Value''s own.
    Extern [ExternImpl] (Maybe Expr)
  deriving (Show)

-- | One @\@extern(js, "geng_time", "now")@ or @\@externPure(...)@.
--
-- The parser takes any lower-case language and any number of strings, so that
-- a language outside D77's table, or the wrong number of names for one inside
-- it, is refused by canonicalization with a sentence about extern languages
-- rather than by the parser as a malformed attribute.
data ExternImpl = ExternImpl
  { _externPure :: Bool,
    _externLanguage :: A.Located Name,
    _externNames :: [A.Located ES.String]
  }
  deriving (Show)

data VarType = LowVar | CapVar
  deriving (Show)

type ArrayEntry =
  (Expr, SC.ArrayEntryComments)

type BinopsSegment =
  (Expr, A.Located Name, SC.BinopsSegmentComments)

type IfBranch =
  (Expr, Expr, SC.IfBranchComments)

type CaseBranch =
  (Pattern, Expr, SC.CaseBranchComments)

type RecordField =
  (A.Located Name, Expr, SC.RecordFieldComments)

-- DEFINITIONS

data Def
  = Define (A.Located Name) [([Comment], Pattern)] Expr (Maybe Annotation) SC.ValueComments
  | Destruct Pattern Expr SC.ValueComments
  deriving (Show)

-- PATTERN

type Pattern = A.Located Pattern_

data Pattern_
  = PAnything Name
  | PVar Name
  | PRecord [RecordFieldPattern]
  | PAlias Pattern (A.Located Name)
  | PCtor A.Region Name [([Comment], Pattern)]
  | PCtorQual A.Region Name Name [([Comment], Pattern)]
  | PArray [PArrayEntry]
  | PChr ES.String
  | PStr ES.String
  | PInt Integer GI.IntFormat
  deriving (Show)

type RecordFieldPattern = A.Located RecordFieldPattern_

data RecordFieldPattern_ = RFPattern (A.Located Name) Pattern
  deriving (Show)

type PArrayEntry = (Pattern, SC.PArrayEntryComments)

-- TYPE

type Type =
  A.Located Type_

data Type_
  = TLambda Type Type SC.TLambdaComments
  | TVar Name
  | TType A.Region Name [([Comment], Type)]
  | TTypeQual A.Region Name Name [([Comment], Type)]
  | TRecord [TRecordField] (Maybe (A.Located Name, SC.UpdateComments))
  | TParens Type SC.TParensComments
  | -- | @(name : Type)@ or @(name : Type where predicate)@, a named and
    -- perhaps refined argument or result (geng-lang @m4-refine.md@ D814). The
    -- predicate is an ordinary expression, read by the type parser's own
    -- grammar (D815), with its source text, the bytes from its first token to
    -- its last exactly as written, which Core carries (D812). Comments inside
    -- are not kept as comments: nothing reads a type's comments from this AST.
    -- The first field is where @taken@ is written, @(taken b : Builder a)@,
    -- when it is (geng-lang @m4-own.md@ D920, §OW21): the function takes the
    -- argument's value.
    TNamed (Maybe A.Region) (A.Located Name) Type (Maybe (Expr, String))
  | -- | A record field's type with a predicate written after it, @index : Int
    -- where index < Array.length items@, the predicate and its source text as
    -- 'TNamed' carries them. Only a record type's field is one, and
    -- canonicalization reads the record's field predicates as the whole
    -- record's (geng-lang @m4-refine-t1.md@ TO8, Dnene15).
    TWhere Type (Expr, String)
  deriving (Show)

type TRecordField = (A.Located Name, Type, SC.RecordFieldComments)

-- ANNOTATION

-- | A type, optionally qualified by a constraint context.
--
-- The context lives here rather than inside `Type_` because a constraint is
-- not a type — it qualifies one (D111). `Eq a =>` says something about the
-- binder `a`, and there is no position in the language where a constraint
-- could stand as a type: `Array (Eq a => a)` is not a thing to be written, and
-- a constructor inside `Type_` would make it parse.
data Annotation = Annotation (Maybe Context) Type SC.ValueTypeComments
  deriving (Show)

-- | The @(Eq a, Ord b) =>@ in front of an annotation.
--
-- There is no empty context — @() =>@ does not parse — so a `Context` always
-- holds at least one entry and `Nothing` is the only way to say "unqualified".
data Context = Context [ContextEntry] SC.ContextComments
  deriving (Show)

type ContextEntry = (Constraint, SC.ConstraintComments)

type Constraint = A.Located Constraint_

-- | A class applied to a bound type variable, and only to a variable: `Eq a`
-- is a context and `Eq (Array a)` is an instance head. Keeping the argument a
-- variable is what lets D111 key the constraint list off `FreeVars`.
data Constraint_
  = Constraint A.Region Name (A.Located Name)
  | ConstraintQual A.Region Name Name (A.Located Name)
  deriving (Show)

-- MODULE

type SourceOrder = Int

data Module = Module
  { _name :: Maybe (A.Located Name),
    _exports :: A.Located Exposing,
    _docs :: Docs,
    _imports :: [([Comment], Import)],
    _values :: [(SourceOrder, A.Located Value)],
    _classes :: [(SourceOrder, A.Located Class)],
    _instances :: [(SourceOrder, A.Located Instance)],
    _unions :: [(SourceOrder, A.Located Union)],
    _aliases :: [(SourceOrder, A.Located Alias)],
    _binops :: ([Comment], [A.Located Infix]),
    _topLevelComments :: [(SourceOrder, NonEmpty Comment)],
    _headerComments :: SC.HeaderComments,
    -- | The values declared under @\@capability@ (D258, @m1b-source.md@
    -- §SO12.4), which only the application and this module's own package may
    -- refer to.
    _capabilities :: [A.Located Name],
    -- | The values declared under @\@inline@ (D545), which only @core@ may
    -- write and the inliner opens whatever their size.
    _inlines :: [A.Located Name],
    -- | The custom types declared under @\@affine@ (geng-lang @m4-own.md@
    -- D921): a value of one is used at most once.
    _affines :: [A.Located Name],
    -- | The values declared under @\@measure@ (geng-lang @m4-refine-t1.md@
    -- TO14): functions a refinement's predicate may call, each with its
    -- declaration's text (review-2026-11-21 R17).
    _measures :: [(A.Located Name, String)],
    -- | The values declared under @\@candidate@ (geng-lang
    -- @m4-refine-wrap.md@ §WR11): refinements asked, not required.
    _candidates :: [A.Located Name]
  }
  deriving (Show)

getName :: Module -> Name
getName (Module maybeName _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) =
  case maybeName of
    Just (A.At _ name) ->
      name
    Nothing ->
      Name._Main

getImportName :: Import -> Name
getImportName (Import (A.At _ name) _ _ _ _) =
  name

data Import = Import
  { _import :: A.Located Name,
    _alias :: Maybe (Name, SC.ImportAliasComments),
    _exposing :: Exposing,
    _exposingComments :: Maybe SC.ImportExposingComments,
    _importComments :: SC.ImportComments
  }
  deriving (Show)

data Value = Value (A.Located Name) [([Comment], Pattern)] Expr (Maybe Annotation) SC.ValueComments
  deriving (Show)

-- | @class Eq a where@ and the annotations under it.
--
-- Methods are annotations and nothing else: a default implementation would be
-- a decision `classes.md` has not taken, and there is no shape here to put one
-- in by accident. There is no superclass context either — §1.3 has none among
-- the open classes, and the closed ones need no entailment because their
-- membership is a table.
data Class = Class (A.Located Name) (A.Located Name) [ClassMethod] SC.ClassComments
  deriving (Show)

-- | A method: the comments before it, its doc comment if it has one
-- (geng-lang @geng-doc.md@ Dnene128), its name and its annotation.
type ClassMethod =
  ([Comment], Maybe DocComment, A.Located Name, Annotation)

-- | @instance Eq a => Eq (Array a) where@ and the definitions under it.
--
-- The head is kept as the `Type` it was written as, rather than split into a
-- class and an argument here. `Eq (Array a)` is a type expression and parses
-- as one; whether its head names a class is a question for the environment
-- that knows what a class is, and there is no answer the parser could give
-- that the resolver would not have to give again.
--
-- Methods take no annotation of their own: the class already gave each one a
-- type, and a second one would be a place for them to disagree.
data Instance = Instance (Maybe Context) Type [InstanceMethod] SC.InstanceComments
  deriving (Show)

type InstanceMethod =
  ([Comment], A.Located Value)

-- | A custom type, and the classes `@derive` says it derives.
--
-- The derived set is empty for a transparent type and stays empty: §2.1 says a
-- transparent type derives structurally by being transparent, and §8.1 makes
-- `@derive` on one a redundancy error rather than a no-op. So a non-empty list
-- here means someone wrote the attribute, which is the only thing the parser
-- can know — whether the type is abstract is an export question.
data Union = Union (A.Located Name) [([Comment], A.Located Name)] [UnionVariant] [A.Located Name] SC.UnionComments
  deriving (Show)

-- | A variant: the comments before it, its doc comment (geng-lang
-- @m4-refine-t1.md@ TO24), its name, its arguments and the comments after.
type UnionVariant =
  ([Comment], Maybe DocComment, A.Located Name, [([Comment], Type)], [Comment])

data Alias = Alias (A.Located Name) [A.Located Name] Type
  deriving (Show)

data Infix = Infix Name Binop.Associativity Binop.Precedence Name
  deriving (Show)

-- | A module's documentation: its overview, each named declaration's doc
-- comment by its name, and each instance's by the instance declaration's
-- region, since an instance has no name (geng-lang @geng-doc.md@ Dgmk46).
data Docs
  = NoDocs A.Region
  | YesDocs DocComment [(Name, DocComment)] [(A.Region, DocComment)]
  deriving (Show)

newtype DocComment
  = DocComment P.Snippet
  deriving (Show)

-- EXPOSING

data Exposing
  = Open
  | Explicit [Exposed]
  deriving (Show)

data Exposed
  = Lower (A.Located Name)
  | Upper (A.Located Name) Privacy
  | Operator A.Region Name
  deriving (Show)

data Privacy
  = Public A.Region
  | Private
  deriving (Show)
