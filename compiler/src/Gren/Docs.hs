{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MultiWayIf #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE UnboxedTuples #-}
-- Temporary while implementing gren format
{-# OPTIONS_GHC -Wno-unused-do-bind #-}

module Gren.Docs
  ( Documentation,
    Module (..),
    fromModule,
    fromModuleLenient,
    Union (..),
    Alias (..),
    Value (..),
    Named (..),
    Class (..),
    Instance (..),
    Origin (..),
    Context,
    Targets (..),
    withTargets,
    Fact (..),
    factFromToken,
    factKey,
    factWords,
    withFacts,
    Binop (..),
    Binop.Associativity (..),
    Binop.Precedence (..),
    Error (..),
    decoder,
    encode,
  )
where

import AST.Canonical qualified as Can
import AST.Source qualified as Src
import AST.Utils.Binop qualified as Binop
import Core.AST qualified as Core
import Core.Target qualified as Target
import Data.Coerce qualified as Coerce
import Data.List qualified as List
import Data.Map ((!))
import Data.Map qualified as Map
import Data.Map.Merge.Strict qualified as Map
import Data.Maybe qualified as Maybe
import Data.Name qualified as Name
import Data.NonEmptyList qualified as NE
import Data.OneOrMore qualified as OneOrMore
import Data.Set qualified as Set
import Data.Word (Word8)
import Foreign.Ptr (Ptr, plusPtr)
import Gren.Compiler.Type qualified as Type
import Gren.Compiler.Type.Extract qualified as Extract
import Gren.ModuleName qualified as ModuleName
import Gren.Package qualified as Pkg
import Json.Decode qualified as D
import Json.Encode ((==>))
import Json.Encode qualified as E
import Json.String qualified as Json
import Parse.Primitives (Col, Row, word1)
import Parse.Primitives qualified as P
import Parse.Space qualified as Space
import Parse.Symbol qualified as Symbol
import Parse.Variable qualified as Var
import Reporting.Annotation qualified as A
import Reporting.Error.Docs qualified as E
import Reporting.Result qualified as Result

-- DOCUMENTATION

type Documentation =
  Map.Map Name.Name Module

data Module = Module
  { _name :: Name.Name,
    _comment :: Comment,
    _unions :: Map.Map Name.Name Union,
    _aliases :: Map.Map Name.Name Alias,
    _values :: Map.Map Name.Name Value,
    _binops :: Map.Map Name.Name Binop,
    -- | Each exposed @\@measure@'s declaration as written (geng-lang
    -- @m4-refine-t1.md@ TO14): a refinement that names one is compared by
    -- its text, so @geng package diff@ holds the measure's own text to the
    -- old version's, a change to which changes what the refinement means
    -- (review-2026-11-21 R17).
    _measures :: Map.Map Name.Name String,
    -- | Each exposed class (geng-lang @geng-doc.md@ Dgmk43).
    _classes :: Map.Map Name.Name Class,
    -- | The instances this module declares that a reader of the package can
    -- meet: each one whose type another module declares, or this module
    -- exposes, and whose class is not one this module keeps to itself
    -- (Dgmk43, Dgmk46). In 'Can.InstanceKey' order.
    _instances :: [Instance],
    -- | The targets a program that uses this module can be built for, and the
    -- modules that limit them (geng-lang @geng-doc.md@ §DC13, Dgmk47).
    -- 'Nothing' until the build fills it in from Core ('withTargets'), and in
    -- a @docs.json@ written before there was the field.
    _targets :: Maybe Targets
  }

-- | What 'Target.refusals' would say of a build that names this module: the
-- targets every module it reaches serves (F1, D320: the module, not the
-- value, is what a build is refused for), and the modules other than itself
-- that serve fewer than every target, which are why when it serves fewer
-- than its own externs do.
data Targets = Targets
  { _served :: [Target.Target],
    _limitedBy :: [ModuleName.Canonical]
  }
  deriving (Eq)

-- | Each module's targets, from the Core of the package's own modules and of
-- its dependencies (Dgmk47): a module serves what every module
-- 'Target.reached' from it serves.
withTargets :: Pkg.Name -> Map.Map ModuleName.Canonical Core.Module -> Documentation -> Documentation
withTargets pkg cores =
  Map.mapWithKey $ \name modul ->
    let home = ModuleName.Canonical pkg name
        reached = Target.reached cores [home]
        served = Target.packageTargets reached
        limiting =
          [ other
          | (other, core) <- Map.toAscList reached,
            other /= home,
            Target.moduleTargets core /= Target.everything
          ]
     in if Map.member home cores
          then modul {_targets = Just (Targets (Set.toAscList served) limiting)}
          else modul

type Comment = Json.String

-- | A signature's or an instance's class constraints, each a class by its
-- public name and the variable it constrains: @[("Basics.Ord", "a")]@ for
-- @Ord a =>@ (geng-lang @geng-doc.md@ §DC4).
type Context = [(Name.Name, Name.Name)]

-- | An exposed class: its comment, its parameter, and each method with its
-- signature (Dgmk43). A method has no comment of its own; the class's
-- describes them.
data Class = Class Comment Name.Name [(Name.Name, Type.Type, Comment)]

-- | An instance a reader can meet: its class by public name, the type it is
-- for, its context, how it came to be, and its words (Dgmk46). A written
-- instance's are its doc comment; a @\@derive(Ord)@ instance's are its
-- type's @Ordering:@ line; the others have none.
data Instance = Instance
  { _instClass :: Name.Name,
    _instType :: Type.Type,
    _instContext :: Context,
    _instOrigin :: Origin,
    _instComment :: Maybe Comment
  }

-- | How an instance came to be (Dgmk46): a transparent type's structural one
-- (D139), which says nothing the type's structure does not; one @\@derive@
-- asked for on an abstract type, structural over what the reader cannot see;
-- or one its author wrote.
data Origin
  = Implicit
  | Derive
  | Written
  deriving (Eq)

-- | A type alias: its comment, variables and body with any name taken off,
-- and the name and predicate of a refined alias (geng-lang @m4-refine.md@
-- §RF35, D867), one 'Named' whose path is empty, the whole body; and the
-- elements its record's fields name, each with its field, at path @[element]@
-- (geng-lang @m4-refine-wrap.md@ §WR32).
data Alias = Alias Comment [Name.Name] Type.Type [Named] [(Name.Name, Named)]

-- | A custom type: its comment, variables and constructors, whether it is
-- declared @\@affine@ (geng-lang @m4-own.md@ D921), and each constructor's
-- contract, by the constructor (geng-lang @m4-refine-t1.md@ TO13,
-- @m4-refine-wrap.md@ §WR62): the refined alias or the refined fields its
-- argument is, and the elements its record's fields name, each a 'Named' at
-- its path. Only an open type's; a constructor with none is not listed
-- (review-2026-11-21 R17).
data Union = Union Comment [Name.Name] [(Name.Name, [Type.Type])] Bool [(Name.Name, [Named])]

-- | An exposed value: its comment, its type with every refinement erased, and
-- the names its signature gives, each with its predicate as written, empty when
-- it names nothing (geng-lang @m4-refine.md@ §RF29, D854), its ownership facts,
-- and its signature's class constraints (geng-lang @geng-doc.md@ §DC4).
data Value = Value Comment Type.Type [Named] [Fact] Context

-- | What an exposed function's callers' checks read of it (geng-lang
-- @m4-own.md@ §OW33, D970–D974): the ownership checker's @I@ line, each fact
-- naming a parameter by its index and its name. None until the CLI's
-- ownership checker has given them ('withFacts'); the binary run by itself has
-- none to give. Each restricts what a caller may do, so one a version gains is
-- MAJOR and one it loses is MINOR (D974).
data Fact
  = -- | A function parameter that escapes the call (D929).
    Escapes Int Name.Name
  | -- | The result is a borrow of a parameter, at a field path (D930).
    Borrows Int Name.Name String
  | -- | A value of a type parameter may be kept twice (D935).
    KeepsTwice Name.Name
  | -- | The callback that is a parameter is lent its argument (D936).
    Lends Int Int Name.Name
  | -- | A parameter whose type is affine or holds a type variable is taken
    -- (D920, §OW6).
    Takes Int Name.Name
  | -- | A parameter taken only to be handed to the callback that is parameter
    -- @k@, as its @j@th argument of @n@ (D1034): 'Takes' made weaker, since a
    -- caller may hand it a borrow when the callback only looks.
    Hands Int Int Int Int Name.Name
  | -- | A function parameter may be called or kept more than once (D952).
    UsesMany Int Name.Name
  deriving (Eq)

-- | A fact as the checker's @I@ line writes it: @escapes:0:fn@,
-- @borrows:1:array:path@, @keeps-twice:a@, @lends:0.1:fn@, @takes:1:acc@,
-- @hands:1.0.0.1:maybe@, @uses-many:0:fn@.
factFromToken :: String -> Maybe Fact
factFromToken token =
  case splitOn ':' token of
    ["escapes", i, n] -> Escapes <$> number i <*> pure (Name.fromChars n)
    ["borrows", i, n, path] -> Borrows <$> number i <*> pure (Name.fromChars n) <*> pure path
    ["keeps-twice", v] -> Just (KeepsTwice (Name.fromChars v))
    ["lends", kj, n] ->
      case splitOn '.' kj of
        [k, j] -> Lends <$> number k <*> number j <*> pure (Name.fromChars n)
        _ -> Nothing
    ["takes", i, n] -> Takes <$> number i <*> pure (Name.fromChars n)
    ["hands", ikjn, n] ->
      case splitOn '.' ikjn of
        [i, k, j, c] -> Hands <$> number i <*> number k <*> number j <*> number c <*> pure (Name.fromChars n)
        _ -> Nothing
    ["uses-many", i, n] -> UsesMany <$> number i <*> pure (Name.fromChars n)
    _ -> Nothing
  where
    number text =
      if not (null text) && all (`elem` ['0' .. '9']) text then Just (read text) else Nothing

splitOn :: Char -> String -> [String]
splitOn c text =
  case break (== c) text of
    (before, []) -> [before]
    (before, _ : after) -> before : splitOn c after

-- | A fact with its parameter's name left out, so that a parameter renamed in
-- a later version is the same fact (D974). A type parameter is compared by
-- name, after the renaming the type comparison found.
factKey :: Fact -> (String, Int, Int, String)
factKey fact =
  case fact of
    Escapes i _ -> ("escapes", i, 0, "")
    Borrows i _ path -> ("borrows", i, 0, path)
    KeepsTwice v -> ("keeps-twice", 0, 0, Name.toChars v)
    Lends k j _ -> ("lends", k, j, "")
    Takes i _ -> ("takes", i, 0, "")
    Hands i k j c _ -> ("hands", i, k, show j ++ "." ++ show c)
    UsesMany i _ -> ("uses-many", i, 0, "")

-- | A fact in words, as the documentation and @geng package diff@ print it
-- under a signature (D973): a parameter by its name, or by where it is when it
-- is a pattern.
factWords :: Fact -> String
factWords fact =
  case fact of
    Escapes i n -> "keeps " ++ param i n ++ " after it returns"
    Borrows i n path -> "answers a borrow of " ++ (if null path then param i n else param i n ++ " (at ." ++ path ++ ")")
    KeepsTwice v -> "may keep a value of type " ++ Name.toChars v ++ " twice"
    Lends k j n -> "lends " ++ param k n ++ " its " ++ ordinal (j + 1) ++ " argument to look at"
    Takes i n -> "takes " ++ param i n
    Hands i k j _ n -> "takes " ++ param i n ++ " only to hand it to its " ++ ordinal (k + 1) ++ " argument" ++ (if j == 0 then "" else " as its " ++ ordinal (j + 1))
    UsesMany i n -> "may call " ++ param i n ++ " more than once"
  where
    param i n =
      case Name.toChars n of
        '$' : _ -> "its " ++ ordinal (i + 1) ++ " argument"
        chars -> "`" ++ chars ++ "`"

    ordinal k =
      show k
        ++ case (k `mod` 100, k `mod` 10) of
          (t, _) | t >= 11 && t <= 13 -> "th"
          (_, 1) -> "st"
          (_, 2) -> "nd"
          (_, 3) -> "rd"
          _ -> "th"

-- | The documentation with each exposed value's facts, from the checker's
-- @I@ lines of the package @package@ (its module column @package:Module@).
withFacts :: String -> [String] -> Documentation -> Documentation
withFacts package lns docs =
  let facts =
        Map.fromListWith
          (flip (++))
          [ ((Name.fromChars modul, Name.fromChars def), Maybe.mapMaybe factFromToken tokens)
          | line <- lns,
            "I" : home : def : tokens <- [splitOn '\t' line],
            (pkg, ':' : modul) <- [break (== ':') home],
            pkg == package
          ]
      addTo home m =
        m {_values = Map.mapWithKey (\name (Value c t n f x) -> Value c t n (Map.findWithDefault f (home, name) facts) x) (_values m)}
   in Map.mapWithKey addTo docs

-- | A name a signature gives an argument or its result, where in the type it is
-- (as 'Can.Refinement' says it), and the predicate as written (D812), empty
-- when the name has none. The documentation prints the signature with them, so
-- that a precondition is read where the call is written. A taken name is an
-- argument whose value the function takes (geng-lang @m4-own.md@ D920).
data Named = Named
  { _namedPath :: [Can.RefinementStep],
    _namedName :: Name.Name,
    _namedSource :: String,
    _namedTaken :: Bool
  }

-- | An operator: its comment, type, associativity and precedence, its type's
-- class constraints, and the class method it names, by the class's public
-- name and the method's, when it names one (geng-lang @geng-doc.md@ §DC3):
-- @(+)@ is @Basics.Num@'s @add@, whose words are the class's.
data Binop = Binop Comment Type.Type Binop.Associativity Binop.Precedence Context (Maybe (Name.Name, Name.Name))

-- JSON

encode :: Documentation -> E.Value
encode docs =
  let moduleFolder :: Name.Name -> Module -> [(Json.String, E.Value)] -> [(Json.String, E.Value)]
      moduleFolder name modInfo acc =
        (Name.toChars name ==> encodeModule modInfo) : acc
   in E.object $ Map.foldrWithKey moduleFolder [] docs

encodeModule :: Module -> E.Value
encodeModule (Module name comment unions aliases values binops measures classes instances targets) =
  E.object $
    [ "name" ==> ModuleName.encode name,
      "comment" ==> E.string comment,
      "unions" ==> E.list encodeUnion (Map.toList unions),
      "aliases" ==> E.list encodeAlias (Map.toList aliases),
      "values" ==> E.list encodeValue (Map.toList values),
      "binops" ==> E.list encodeBinop (Map.toList binops)
    ]
      ++ ["measures" ==> E.list encodeMeasure (Map.toList measures) | not (Map.null measures)]
      ++ ["classes" ==> E.list encodeClass (Map.toList classes) | not (Map.null classes)]
      ++ ["instances" ==> E.list encodeInstance instances | not (null instances)]
      ++ maybe [] encodeTargets targets
  where
    encodeMeasure (measure, source) =
      E.object ["name" ==> E.name measure, "source" ==> E.chars source]

data Error
  = BadAssociativity
  | BadModuleName
  | BadType

decoder :: D.Decoder Error Documentation
decoder =
  D.dict moduleNameKeyDecoder moduleDecoder

moduleNameKeyDecoder :: D.KeyDecoder Error ModuleName.Raw
moduleNameKeyDecoder =
  let keyParser =
        P.specialize (\_ _ _ -> BadModuleName) ModuleName.parser
   in D.KeyDecoder keyParser (\_ _ -> BadModuleName)

moduleDecoder :: D.Decoder Error Module
moduleDecoder =
  Module
    <$> D.field "name" moduleNameDecoder
    <*> D.field "comment" D.string
    <*> D.field "unions" (dictDecoder union)
    <*> D.field "aliases" (dictDecoder alias)
    <*> D.field "values" (dictDecoder value)
    <*> D.field "binops" (dictDecoder binop)
    <*> D.oneOf [D.field "measures" (Map.fromList <$> D.list measureDecoder), pure Map.empty]
    <*> D.oneOf [D.field "classes" (dictDecoder classDecoder), pure Map.empty]
    <*> D.oneOf [D.field "instances" (D.list instanceDecoder), pure []]
    <*> D.oneOf [Just <$> targetsDecoder, pure Nothing]
  where
    measureDecoder =
      (,) <$> D.field "name" nameDecoder <*> D.field "source" (Json.toChars <$> D.string)

-- TARGETS JSON

-- | @"targets": ["js", "wasm"]@, and @"limitedBy"@ only when another module
-- limits them: each by its package and its name, since two packages can
-- expose one name (§DC8).
encodeTargets :: Targets -> [(Json.String, E.Value)]
encodeTargets (Targets served limiting) =
  ("targets" ==> E.list (E.chars . Target.toChars) served)
    : ["limitedBy" ==> E.list encodeCanonical limiting | not (null limiting)]
  where
    encodeCanonical (ModuleName.Canonical pkg name) =
      E.object ["package" ==> Pkg.encode pkg, "module" ==> ModuleName.encode name]

targetsDecoder :: D.Decoder Error Targets
targetsDecoder =
  Targets
    <$> D.field "targets" (D.list targetDecoder)
    <*> D.oneOf [D.field "limitedBy" (D.list canonicalDecoder), pure []]
  where
    targetDecoder =
      do
        chars <- Json.toChars <$> D.string
        maybe (D.failure BadModuleName) pure (Target.fromChars chars)
    canonicalDecoder =
      ModuleName.Canonical
        <$> D.field "package" (D.mapError (const BadModuleName) Pkg.decoder)
        <*> D.field "module" moduleNameDecoder

-- CLASS AND INSTANCE JSON

encodeClass :: (Name.Name, Class) -> E.Value
encodeClass (name, Class comment param methods) =
  E.object
    [ "name" ==> E.name name,
      "comment" ==> E.string comment,
      "param" ==> E.name param,
      "methods" ==> E.list encodeMethod methods
    ]

-- | A method's doc comment is written only when it has one (Dnene128), so a
-- class whose methods have none is encoded as before.
encodeMethod :: (Name.Name, Type.Type, Comment) -> E.Value
encodeMethod (m, t, comment) =
  E.object $
    ["name" ==> E.name m, "type" ==> Type.encode t]
      ++ ["comment" ==> E.string comment | not (Json.isEmpty comment)]

classDecoder :: D.Decoder Error Class
classDecoder =
  Class
    <$> D.field "comment" D.string
    <*> D.field "param" nameDecoder
    <*> D.field "methods" (D.list ((,,) <$> D.field "name" nameDecoder <*> D.field "type" typeDecoder <*> D.oneOf [D.field "comment" D.string, pure (Json.fromChars "")]))

encodeInstance :: Instance -> E.Value
encodeInstance (Instance cls tipe context origin comment) =
  E.object $
    [ "class" ==> E.name cls,
      "type" ==> Type.encode tipe,
      "origin" ==> E.chars (originText origin)
    ]
      ++ ["context" ==> encodeContext context | not (null context)]
      ++ ["comment" ==> E.string c | Just c <- [comment]]

instanceDecoder :: D.Decoder Error Instance
instanceDecoder =
  Instance
    <$> D.field "class" nameDecoder
    <*> D.field "type" typeDecoder
    <*> D.oneOf [D.field "context" contextDecoder, pure []]
    <*> D.field "origin" originDecoder
    <*> D.oneOf [Just <$> D.field "comment" D.string, pure Nothing]

originText :: Origin -> String
originText origin =
  case origin of
    Implicit -> "implicit"
    Derive -> "derive"
    Written -> "written"

originDecoder :: D.Decoder Error Origin
originDecoder =
  do
    text <- Json.toChars <$> D.string
    case text of
      "implicit" -> return Implicit
      "derive" -> return Derive
      "written" -> return Written
      _ -> D.failure BadType

-- | A context as @{"class": "Basics.Ord", "var": "a"}@ objects, in order.
encodeContext :: Context -> E.Value
encodeContext =
  E.list (\(cls, var) -> E.object ["class" ==> E.name cls, "var" ==> E.name var])

contextDecoder :: D.Decoder Error Context
contextDecoder =
  D.list ((,) <$> D.field "class" nameDecoder <*> D.field "var" nameDecoder)

dictDecoder :: D.Decoder Error a -> D.Decoder Error (Map.Map Name.Name a)
dictDecoder entryDecoder =
  Map.fromList <$> D.list (named entryDecoder)

named :: D.Decoder Error a -> D.Decoder Error (Name.Name, a)
named entryDecoder =
  (,)
    <$> D.field "name" nameDecoder
    <*> entryDecoder

nameDecoder :: D.Decoder e Name.Name
nameDecoder =
  fmap Coerce.coerce D.string

moduleNameDecoder :: D.Decoder Error ModuleName.Raw
moduleNameDecoder =
  D.mapError (const BadModuleName) ModuleName.decoder

typeDecoder :: D.Decoder Error Type.Type
typeDecoder =
  D.mapError (const BadType) Type.decoder

-- UNION JSON

encodeUnion :: (Name.Name, Union) -> E.Value
encodeUnion (name, Union comment args cases affine contracts) =
  E.object $
    [ "name" ==> E.name name,
      "comment" ==> E.string comment,
      "args" ==> E.list E.name args,
      "cases" ==> E.list encodeCase cases
    ]
      ++ ["affine" ==> E.bool True | affine]
      ++ ["contracts" ==> E.list encodeContract contracts | not (null contracts)]
  where
    encodeContract (ctor, names) =
      E.object ["ctor" ==> E.name ctor, "named" ==> E.list encodeNamed names]

union :: D.Decoder Error Union
union =
  Union
    <$> D.field "comment" D.string
    <*> D.field "args" (D.list nameDecoder)
    <*> D.field "cases" (D.list caseDecoder)
    <*> D.oneOf [D.field "affine" D.bool, pure False]
    <*> D.oneOf [D.field "contracts" (D.list contract), pure []]
  where
    contract =
      (,) <$> D.field "ctor" nameDecoder <*> D.field "named" (D.list namedDecoder)

encodeCase :: (Name.Name, [Type.Type]) -> E.Value
encodeCase (tag, args) =
  E.list id [E.name tag, E.list Type.encode args]

caseDecoder :: D.Decoder Error (Name.Name, [Type.Type])
caseDecoder =
  D.pair nameDecoder (D.list typeDecoder)

-- ALIAS JSON

encodeAlias :: (Name.Name, Alias) -> E.Value
encodeAlias (name, Alias comment args tipe names elements) =
  E.object $
    [ "name" ==> E.name name,
      "comment" ==> E.string comment,
      "args" ==> E.list E.name args,
      "type" ==> Type.encode tipe
    ]
      ++ ["named" ==> E.list encodeNamed names | not (null names)]
      ++ ["elements" ==> E.list encodeFieldElement elements | not (null elements)]
  where
    encodeFieldElement (field, n) =
      E.object ["field" ==> E.name field, "named" ==> encodeNamed n]

alias :: D.Decoder Error Alias
alias =
  Alias
    <$> D.field "comment" D.string
    <*> D.field "args" (D.list nameDecoder)
    <*> D.field "type" typeDecoder
    <*> D.oneOf [D.field "named" (D.list namedDecoder), pure []]
    <*> D.oneOf [D.field "elements" (D.list fieldElement), pure []]
  where
    fieldElement = (,) <$> D.field "field" nameDecoder <*> D.field "named" namedDecoder

-- VALUE JSON

encodeValue :: (Name.Name, Value) -> E.Value
encodeValue (name, Value comment tipe names facts context) =
  E.object $
    [ "name" ==> E.name name,
      "comment" ==> E.string comment,
      "type" ==> Type.encode tipe
    ]
      ++ ["context" ==> encodeContext context | not (null context)]
      ++ ["named" ==> E.list encodeNamed names | not (null names)]
      ++ ["ownership" ==> E.list encodeFact facts | not (null facts)]

value :: D.Decoder Error Value
value =
  Value
    <$> D.field "comment" D.string
    <*> D.field "type" typeDecoder
    <*> D.oneOf [D.field "named" (D.list namedDecoder), pure []]
    <*> D.oneOf [D.field "ownership" (D.list factDecoder), pure []]
    <*> D.oneOf [D.field "context" contextDecoder, pure []]

-- | A fact by its parameter's index, @arg@, counted from 0, and the
-- parameter's name; a lent argument's index is @lent@ (D973).
encodeFact :: Fact -> E.Value
encodeFact fact =
  E.object $
    case fact of
      Escapes i n -> [kind "escapes", "arg" ==> E.int i, "name" ==> E.name n]
      Borrows i n path -> [kind "borrows", "arg" ==> E.int i, "name" ==> E.name n] ++ ["path" ==> E.chars path | not (null path)]
      KeepsTwice v -> [kind "keeps-twice", "var" ==> E.name v]
      Lends k j n -> [kind "lends", "arg" ==> E.int k, "name" ==> E.name n, "lent" ==> E.int j]
      Takes i n -> [kind "takes", "arg" ==> E.int i, "name" ==> E.name n]
      Hands i k j c n -> [kind "hands", "arg" ==> E.int i, "name" ==> E.name n, "callback" ==> E.int k, "lent" ==> E.int j, "count" ==> E.int c]
      UsesMany i n -> [kind "uses-many", "arg" ==> E.int i, "name" ==> E.name n]
  where
    kind k = "fact" ==> E.chars k

factDecoder :: D.Decoder Error Fact
factDecoder =
  do
    kind <- Json.toChars <$> D.field "fact" D.string
    case kind of
      "escapes" -> Escapes <$> D.field "arg" D.int <*> D.field "name" nameDecoder
      "borrows" -> Borrows <$> D.field "arg" D.int <*> D.field "name" nameDecoder <*> D.oneOf [Json.toChars <$> D.field "path" D.string, pure ""]
      "keeps-twice" -> KeepsTwice <$> D.field "var" nameDecoder
      "lends" -> (\k n j -> Lends k j n) <$> D.field "arg" D.int <*> D.field "name" nameDecoder <*> D.field "lent" D.int
      "takes" -> Takes <$> D.field "arg" D.int <*> D.field "name" nameDecoder
      "hands" -> (\i n k j c -> Hands i k j c n) <$> D.field "arg" D.int <*> D.field "name" nameDecoder <*> D.field "callback" D.int <*> D.field "lent" D.int <*> D.field "count" D.int
      "uses-many" -> UsesMany <$> D.field "arg" D.int <*> D.field "name" nameDecoder
      _ -> D.failure BadType

-- | A name, its path written as steps, @"arg 1"@ for the second argument and
-- @"result"@ for the last arrow's target, outermost first.
encodeNamed :: Named -> E.Value
encodeNamed (Named path name source taken) =
  E.object $
    [ "path" ==> E.list (E.chars . stepText) path,
      "name" ==> E.name name,
      "predicate" ==> E.chars source
    ]
      ++ ["taken" ==> E.bool True | taken]
  where
    stepText step =
      case step of
        Can.Arg i -> "arg " ++ show i
        Can.Result -> "result"
        Can.Element -> "element"
        Can.Key -> "key"
        Can.Field f -> "field " ++ Name.toChars f

namedDecoder :: D.Decoder Error Named
namedDecoder =
  Named
    <$> D.field "path" (D.list stepDecoder)
    <*> D.field "name" nameDecoder
    <*> D.field "predicate" (Json.toChars <$> D.string)
    <*> D.oneOf [D.field "taken" D.bool, pure False]

stepDecoder :: D.Decoder Error Can.RefinementStep
stepDecoder =
  do
    text <- Json.toChars <$> D.string
    case words text of
      ["result"] -> return Can.Result
      ["element"] -> return Can.Element
      ["key"] -> return Can.Key
      ["field", f] | not (null f) -> return (Can.Field (Name.fromChars f))
      ["arg", n] | not (null n), all (`elem` ['0' .. '9']) n -> return (Can.Arg (read n))
      _ -> D.failure BadType

-- BINOP JSON

encodeBinop :: (Name.Name, Binop) -> E.Value
encodeBinop (name, Binop comment tipe assoc prec context method) =
  E.object $
    [ "name" ==> E.name name,
      "comment" ==> E.string comment,
      "type" ==> Type.encode tipe,
      "associativity" ==> encodeAssoc assoc,
      "precedence" ==> encodePrec prec
    ]
      ++ ["context" ==> encodeContext context | not (null context)]
      ++ ["method" ==> E.object ["class" ==> E.name cls, "name" ==> E.name m] | Just (cls, m) <- [method]]

binop :: D.Decoder Error Binop
binop =
  Binop
    <$> D.field "comment" D.string
    <*> D.field "type" typeDecoder
    <*> D.field "associativity" assocDecoder
    <*> D.field "precedence" precDecoder
    <*> D.oneOf [D.field "context" contextDecoder, pure []]
    <*> D.oneOf [Just <$> D.field "method" ((,) <$> D.field "class" nameDecoder <*> D.field "name" nameDecoder), pure Nothing]

-- ASSOCIATIVITY JSON

encodeAssoc :: Binop.Associativity -> E.Value
encodeAssoc assoc =
  case assoc of
    Binop.Left -> E.chars "left"
    Binop.Non -> E.chars "non"
    Binop.Right -> E.chars "right"

assocDecoder :: D.Decoder Error Binop.Associativity
assocDecoder =
  let left = Json.fromChars "left"
      non = Json.fromChars "non"
      right = Json.fromChars "right"
   in do
        str <- D.string
        if
          | str == left -> return Binop.Left
          | str == non -> return Binop.Non
          | str == right -> return Binop.Right
          | otherwise -> D.failure BadAssociativity

-- PRECEDENCE JSON

encodePrec :: Binop.Precedence -> E.Value
encodePrec (Binop.Precedence n) =
  E.int n

precDecoder :: D.Decoder Error Binop.Precedence
precDecoder =
  Binop.Precedence <$> D.int

-- FROM MODULE

-- | A module's documentation as @geng doc@ reads it (geng-lang @geng-doc.md@
-- §DC15.3): never refused. A missing module or value comment is empty, a
-- written instance without words or an abstract @Ord@ without an @Ordering:@
-- line is kept without them, @module M exposing (..)@ documents everything it
-- declares, and the @\@docs@ lines are not checked against the exports. An
-- exposed value with no annotation has no type to show, and is left out.
-- 'fromModule', which publishing runs, keeps every refusal.
fromModuleLenient :: Can.Module -> Module
fromModuleLenient modul@(Can.Module name exports docs decls unions aliases classes _ binops _ _ _ _ _ _ _ _ _ _) =
  let exportDict =
        case exports of
          Can.Export dict -> dict
          Can.ExportEverything region ->
            let at k = A.At region k
             in Map.unions
                  [ Map.map (const (at Can.ExportValue)) (gatherTypes decls Map.empty),
                    Map.map (const (at Can.ExportUnionOpen)) unions,
                    Map.map (const (at Can.ExportAlias)) aliases,
                    Map.map (const (at Can.ExportClass)) classes,
                    Map.map (const (at Can.ExportBinop)) binops
                  ]
      (overview, comments, instanceComments) =
        case docs of
          Src.YesDocs (Src.DocComment snippet) cs ics -> (Json.fromComment snippet, Map.fromList cs, ics)
          Src.NoDocs _ -> (Json.fromChars "", Map.empty, [])
   in buildModule True exportDict overview comments instanceComments modul `orElse` emptyModule name overview
  where
    orElse (Right m) _ = m
    orElse (Left _) m = m

fromModule :: Can.Module -> Either E.Error Module
fromModule modul@(Can.Module _ exports docs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) =
  case exports of
    Can.ExportEverything region ->
      Left (E.ImplicitExposing region)
    Can.Export exportDict ->
      case docs of
        Src.NoDocs region ->
          Left (E.NoDocs region)
        Src.YesDocs overview comments instanceComments ->
          do
            names <- parseOverview overview
            checkNames exportDict names
            let Src.DocComment snippet = overview
            buildModule False exportDict (Json.fromComment snippet) (Map.fromList comments) instanceComments modul

-- PARSE OVERVIEW

parseOverview :: Src.DocComment -> Either E.Error [A.Located Name.Name]
parseOverview (Src.DocComment snippet) =
  case P.fromSnippet (chompOverview []) E.BadEnd snippet of
    Left err ->
      Left (E.SyntaxProblem err)
    Right names ->
      Right names

type Parser a =
  P.Parser E.SyntaxProblem a

chompOverview :: [A.Located Name.Name] -> Parser [A.Located Name.Name]
chompOverview names =
  do
    isDocs <- chompUntilDocs
    if isDocs
      then do
        Space.chomp E.Space
        chompOverview =<< chompDocs names
      else return names

chompDocs :: [A.Located Name.Name] -> Parser [A.Located Name.Name]
chompDocs names =
  do
    name <-
      P.addLocation $
        P.oneOf
          E.Name
          [ Var.lower E.Name,
            Var.upper E.Name,
            chompOperator
          ]

    Space.chomp E.Space

    P.oneOfWithFallback
      [ do
          pos <- P.getPosition
          Space.checkIndent pos E.Comma
          word1 0x2C {-,-} E.Comma
          Space.chomp E.Space
          chompDocs (name : names)
      ]
      (name : names)

chompOperator :: Parser Name.Name
chompOperator =
  do
    word1 0x28 {-(-} E.Op
    op <- Symbol.operator E.Op E.OpBad
    word1 0x29 {-)-} E.Op
    return op

chompUntilDocs :: Parser Bool
chompUntilDocs =
  P.Parser $ \(P.State src pos end indent row col) cok _ _ _ ->
    let (# isDocs, newPos, newRow, newCol #) = untilDocs pos end row col
        !newState = P.State src newPos end indent newRow newCol
     in cok isDocs newState

untilDocs :: Ptr Word8 -> Ptr Word8 -> Row -> Col -> (# Bool, Ptr Word8, Row, Col #)
untilDocs pos end row col =
  if pos >= end
    then (# False, pos, row, col #)
    else
      let !word = P.unsafeIndex pos
       in if word == 0x0A {-\n-}
            then untilDocs (plusPtr pos 1) end (row + 1) 1
            else
              let !pos5 = plusPtr pos 5
               in if pos5 <= end
                    && P.unsafeIndex (pos) == 0x40 {-@-}
                    && P.unsafeIndex (plusPtr pos 1) == 0x64 {-d-}
                    && P.unsafeIndex (plusPtr pos 2) == 0x6F {-o-}
                    && P.unsafeIndex (plusPtr pos 3) == 0x63 {-c-}
                    && P.unsafeIndex (plusPtr pos 4) == 0x73 {-s-}
                    && Var.getInnerWidth pos5 end == 0
                    then (# True, pos5, row, col + 5 #)
                    else
                      let !newPos = plusPtr pos (P.getCharWidth word)
                       in untilDocs newPos end row (col + 1)

-- CHECK NAMES

checkNames :: Map.Map Name.Name (A.Located Can.Export) -> [A.Located Name.Name] -> Either E.Error ()
checkNames exports names =
  let docs = List.foldl' addName Map.empty names
      loneDoc = Map.traverseMissing onlyInDocs
      loneExport = Map.traverseMissing onlyInExports
      checkBoth = Map.zipWithAMatched (\n _ r -> isUnique n r)
   in case Result.run (Map.mergeA loneExport loneDoc checkBoth exports docs) of
        (_, Right _) -> Right ()
        (_, Left es) -> Left (E.NameProblems (OneOrMore.destruct NE.List es))

type DocNameRegions =
  Map.Map Name.Name (OneOrMore.OneOrMore A.Region)

addName :: DocNameRegions -> A.Located Name.Name -> DocNameRegions
addName dict (A.At region name) =
  Map.insertWith OneOrMore.more name (OneOrMore.one region) dict

isUnique :: Name.Name -> OneOrMore.OneOrMore A.Region -> Result.Result i w E.NameProblem A.Region
isUnique name regions =
  case regions of
    OneOrMore.One region ->
      Result.ok region
    OneOrMore.More left right ->
      let (r1, r2) = OneOrMore.getFirstTwo left right
       in Result.throw (E.NameDuplicate name r1 r2)

onlyInDocs :: Name.Name -> OneOrMore.OneOrMore A.Region -> Result.Result i w E.NameProblem a
onlyInDocs name regions =
  do
    region <- isUnique name regions
    Result.throw $ E.NameOnlyInDocs name region

onlyInExports :: Name.Name -> A.Located Can.Export -> Result.Result i w E.NameProblem a
onlyInExports name (A.At region _) =
  Result.throw $ E.NameOnlyInExports name region

-- CHECK DEFS

-- | The module's entries, strictly ('fromModule': any gap refuses the
-- module) or leniently ('fromModuleLenient': a gap is left empty, and an
-- export that cannot be documented at all is left out).
buildModule :: Bool -> Map.Map Name.Name (A.Located Can.Export) -> Comment -> Map.Map Name.Name Src.DocComment -> [(A.Region, Src.DocComment)] -> Can.Module -> Either E.Error Module
buildModule lenient exportDict overview comments instanceComments (Can.Module name _ _ decls unions aliases classes instances infixes _ _ _ affines ctorRefinements measures _ _ _ ctorElements) =
  let types = gatherTypes decls Map.empty
      info = Info comments types unions aliases infixes affines ctorRefinements ctorElements classes name lenient
      exportsChecked
        | lenient =
            Result.ok
              [ inserter
              | (n, e) <- Map.toList exportDict,
                (_, Right inserter) <- [Result.run (checkExport info n e)]
              ]
        | otherwise = Map.elems <$> Map.traverseWithKey (checkExport info) exportDict
      checked =
        (,)
          <$> exportsChecked
          <*> traverse (checkInstance info exportDict instanceComments) (Map.elems instances)
   in case Result.run checked of
        (_, Left problems) -> Left $ E.DefProblems (OneOrMore.destruct NE.List problems)
        (_, Right (inserters, found)) ->
          let m = foldr ($) (emptyModule name overview) inserters
           in Right m {_measures = Map.intersection measures (_values m), _instances = Maybe.catMaybes found}

emptyModule :: ModuleName.Canonical -> Comment -> Module
emptyModule (ModuleName.Canonical _ name) overview =
  Module name overview Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty [] Nothing

data Info = Info
  { _iComments :: Map.Map Name.Name Src.DocComment,
    _iValues :: Map.Map Name.Name (Either A.Region (Can.Type, [Can.Refinement], Can.FreeVars)),
    _iUnions :: Map.Map Name.Name Can.Union,
    _iAliases :: Map.Map Name.Name Can.Alias,
    _iBinops :: Map.Map Name.Name Can.Binop,
    _iAffines :: Set.Set Name.Name,
    _iCtorRefinements :: Map.Map Name.Name Can.AliasRefinement,
    _iCtorElements :: Map.Map Name.Name [Can.Refinement],
    _iClasses :: Map.Map Name.Name Can.ClassDecl,
    _iHome :: ModuleName.Canonical,
    -- | 'fromModuleLenient's: a missing comment is empty, not a refusal.
    _iLenient :: Bool
  }

checkExport :: Info -> Name.Name -> A.Located Can.Export -> Result.Result i w E.DefProblem (Module -> Module)
checkExport info name (A.At region export) =
  case export of
    Can.ExportValue ->
      do
        (tipe, names, context) <- getType region name info
        comment <- getComment region name info
        Result.ok $ \m ->
          m {_values = Map.insert name (Value comment tipe names [] context) (_values m)}
    Can.ExportBinop ->
      case Map.lookup name (_iBinops info) of
        Nothing ->
          Result.throw (E.NoAnnotation name region)
        Just (Can.Binop_ assoc prec realName) ->
          case methodOf info realName of
            -- An operator that names a class method (geng-lang @geng-doc.md@
            -- §DC3): the method's signature, under its class's constraint,
            -- and the class's words, which describe its methods.
            Just (cls, tipe, context) ->
              Result.ok $ \m ->
                m {_binops = Map.insert name (Binop (Json.fromChars "") tipe assoc prec context (Just (cls, realName))) (_binops m)}
            Nothing ->
              do
                (tipe, _, context) <- getType region realName info
                comment <- getComment region realName info
                Result.ok $ \m ->
                  m {_binops = Map.insert name (Binop comment tipe assoc prec context Nothing) (_binops m)}
    Can.ExportClass ->
      case Map.lookup name (_iClasses info) of
        Nothing ->
          Result.throw (E.NoComment name region)
        Just (Can.ClassDecl param methods) ->
          do
            comment <- getComment region name info
            let methodComment n =
                  case Map.lookup n (_iComments info) of
                    Just (Src.DocComment snippet) -> methodCommentText snippet
                    Nothing -> Json.fromChars ""
            Result.ok $ \m ->
              m {_classes = Map.insert name (Class comment param [(n, Extract.fromAnnotation a, methodComment n) | (n, a) <- Map.toList methods]) (_classes m)}
    Can.ExportAlias ->
      do
        let (Can.Alias tvars tipe refinement fieldElements) = _iAliases info ! name
            names = [Named [] (Can._ar_name r) (Can._ar_source r) False | Just r <- [refinement]]
            elements = [(Can._fe_field fe, Named [Can.Element] (Can._fe_name fe) (Can._fe_source fe) False) | fe <- fieldElements]
        comment <- getComment region name info
        Result.ok $ \m ->
          m {_aliases = Map.insert name (Alias comment tvars (Extract.fromType tipe) names elements) (_aliases m)}
    Can.ExportUnionOpen ->
      do
        let (Can.Union tvars ctors _ _) = _iUnions info ! name
        comment <- getComment region name info
        Result.ok $ \m ->
          m {_unions = Map.insert name (Union comment tvars (map dector ctors) (Set.member name (_iAffines info)) (contractsOf info ctors)) (_unions m)}
    Can.ExportUnionClosed ->
      do
        let (Can.Union tvars _ _ _) = _iUnions info ! name
        comment <- getComment region name info
        Result.ok $ \m ->
          m {_unions = Map.insert name (Union comment tvars [] (Set.member name (_iAffines info)) []) (_unions m)}

-- | The class a method of this module's belongs to, by public name, with the
-- method's signature and context: the class's constraint on its parameter,
-- then any the method's own signature adds.
methodOf :: Info -> Name.Name -> Maybe (Name.Name, Type.Type, Context)
methodOf info method =
  case [(cls, param, a) | (cls, Can.ClassDecl param methods) <- Map.toList (_iClasses info), Just a <- [Map.lookup method methods]] of
    (cls, param, a@(Can.Forall freeVars _)) : _ ->
      let public = Extract.toPublicName (_iHome info) cls
       in Just (public, Extract.fromAnnotation a, List.nub ((public, param) : contextOf freeVars))
    [] ->
      Nothing

-- | A signature's constraints, by each class's public name, in variable order.
contextOf :: Can.FreeVars -> Context
contextOf freeVars =
  [ (Extract.toPublicName home cls, var)
  | (var, classes) <- Map.toList freeVars,
    Can.Class home cls <- classes
  ]

-- | An instance as the documentation shows it, or Nothing when no reader of
-- the package can meet it: its type is this module's and not exposed, or its
-- class is this module's and not exposed (geng-lang @geng-doc.md@ Dgmk46). A
-- written instance needs a doc comment, and a type that is abstract and
-- derives @Ord@ needs an @Ordering:@ line in its own, since its order follows
-- a representation the reader cannot see.
checkInstance :: Info -> Map.Map Name.Name (A.Located Can.Export) -> [(A.Region, Src.DocComment)] -> Can.Instance -> Result.Result i w E.DefProblem (Maybe Instance)
checkInstance info exportDict instanceComments (Can.Instance head_ origin _ region) =
  let home = _iHome info
      Can.Class classHome className = Can._ih_class head_
      typeHome = Can._ih_con head_
      typeName = Can._ih_conName head_
      exported n = Map.member n exportDict
      visible =
        (typeHome /= home || exported typeName)
          && (classHome /= home || exported className)
      abstract =
        typeHome == home
          && case Map.lookup typeName exportDict of
            Just (A.At _ Can.ExportUnionClosed) -> True
            _ -> False
      publicClass = Extract.toPublicName classHome className
      entry o c =
        Instance publicClass (Extract.fromType (Can.instanceType head_)) (contextOf (Can._ih_context head_)) o c
   in if not visible
        then Result.ok Nothing
        else case origin of
          Can.Written ->
            case lookup region instanceComments of
              Nothing
                | _iLenient info -> Result.ok (Just (entry Written Nothing))
                | otherwise -> Result.throw (E.InstanceNoComment className typeName region)
              Just (Src.DocComment snippet) ->
                Result.ok (Just (entry Written (Just (Json.fromComment snippet))))
          Can.Derived
            | not abstract ->
                Result.ok (Just (entry Implicit Nothing))
            | classHome == ModuleName.basics && className == Name.fromChars "Ord" ->
                case orderingLine =<< Map.lookup typeName (_iComments info) of
                  Nothing
                    | _iLenient info -> Result.ok (Just (entry Derive Nothing))
                    | otherwise -> Result.throw (E.NoOrdering typeName region)
                  Just line ->
                    Result.ok (Just (entry Derive (Just (Json.fromChars line))))
            | otherwise ->
                Result.ok (Just (entry Derive Nothing))

-- | The line of a doc comment that starts @Ordering:@, trimmed (Dgmk46). The
-- comment is held as JSON string text, so a line ends at an escaped @\\n@.
orderingLine :: Src.DocComment -> Maybe String
orderingLine (Src.DocComment snippet) =
  List.find (List.isPrefixOf "Ordering:") (map (dropWhile (== ' ')) (escapedLines (Json.toChars (Json.fromComment snippet))))
  where
    escapedLines text =
      case breakOnNewline text of
        (line, Nothing) -> [line]
        (line, Just rest) -> line : escapedLines rest

    breakOnNewline text =
      case text of
        [] -> ([], Nothing)
        '\\' : 'n' : rest -> ([], Just rest)
        '\\' : c : rest -> let (line, more) = breakOnNewline rest in ('\\' : c : line, more)
        c : rest -> let (line, more) = breakOnNewline rest in (c : line, more)

-- | Each of an open type's constructors' contracts, in the constructors'
-- order: its argument's refinement, at @[Arg 0]@, and the elements its
-- record's fields name, at their own paths.
contractsOf :: Info -> [Can.Ctor] -> [(Name.Name, [Named])]
contractsOf info ctors =
  [ (ctor, names)
  | Can.Ctor ctor _ _ _ <- ctors,
    let refinement = [Named [Can.Arg 0] (Can._ar_name r) (Can._ar_source r) False | Just r <- [Map.lookup ctor (_iCtorRefinements info)]]
        elements = map toNamed (Map.findWithDefault [] ctor (_iCtorElements info))
        names = refinement ++ elements,
    not (null names)
  ]

-- | A method's doc comment, with the method's indent taken off its later
-- rows (Dnene128): a method sits four columns in, and its comment's rows
-- would otherwise reach a reader as markdown's indented code. The text is
-- 'Json.fromComment''s, escaped, so a row starts after each @\\n@ and a
-- backslash is always followed by the character it escapes.
methodCommentText :: P.Snippet -> Comment
methodCommentText snippet@(P.Snippet _ _ _ _ col) =
  let indent = max 0 (fromIntegral col - 4)
      dedent text =
        case text of
          '\\' : 'n' : rest -> '\\' : 'n' : dedent (dropSpaces indent rest)
          '\\' : c : rest -> '\\' : c : dedent rest
          c : rest -> c : dedent rest
          [] -> []
      dropSpaces n text =
        case text of
          ' ' : rest | n > 0 -> dropSpaces (n - 1 :: Int) rest
          _ -> text
   in Json.fromChars (dedent (Json.toChars (Json.fromComment snippet)))

getComment :: A.Region -> Name.Name -> Info -> Result.Result i w E.DefProblem Comment
getComment region name info =
  case Map.lookup name (_iComments info) of
    Nothing
      | _iLenient info -> Result.ok (Json.fromChars "")
      | otherwise -> Result.throw (E.NoComment name region)
    Just (Src.DocComment snippet) ->
      Result.ok (Json.fromComment snippet)

getType :: A.Region -> Name.Name -> Info -> Result.Result i w E.DefProblem (Type.Type, [Named], Context)
getType exportRegion name info =
  case Map.lookup name (_iValues info) of
    Nothing ->
      Result.throw (E.NoAnnotation name exportRegion)
    Just (Left region) ->
      Result.throw (E.NoAnnotation name region)
    Just (Right (tipe, refinements, freeVars)) ->
      Result.ok (Extract.fromType tipe, map toNamed refinements, contextOf freeVars)

-- | A refinement as the documentation names it.
toNamed :: Can.Refinement -> Named
toNamed ref =
  Named (Can._ref_path ref) (A.toValue (Can._ref_name ref)) (Can._ref_source ref) (Can._ref_taken ref)

dector :: Can.Ctor -> (Name.Name, [Type.Type])
dector (Can.Ctor name _ _ args) =
  (name, map Extract.fromType args)

-- GATHER TYPES

type Types =
  Map.Map Name.Name (Either A.Region (Can.Type, [Can.Refinement], Can.FreeVars))

gatherTypes :: Can.Decls -> Types -> Types
gatherTypes decls types =
  case decls of
    Can.Declare def subDecls ->
      gatherTypes subDecls (addDef types def)
    Can.DeclareRec def defs subDecls ->
      gatherTypes subDecls (List.foldl' addDef (addDef types def) defs)
    Can.SaveTheEnvironment ->
      types

addDef :: Types -> Can.Def -> Types
addDef types def =
  case def of
    Can.Def _ (A.At region name) _ _ ->
      Map.insert name (Left region) types
    Can.TypedDef (A.At _ name) freeVars typedArgs _ resultType refinements ->
      let tipe = foldr Can.TLambda resultType (map snd typedArgs)
       in Map.insert name (Right (tipe, refinements, freeVars)) types
