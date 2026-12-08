{-# LANGUAGE OverloadedStrings #-}

module Reporting.Error.Type
  ( Error (..),
    -- expectations
    Expected (..),
    Context (..),
    SubContext (..),
    MaybeName (..),
    Category (..),
    PExpected (..),
    PContext (..),
    PCategory (..),
    typeReplace,
    ptypeReplace,
    -- make reports
    Nominals (..),
    toReport,
  )
where

import AST.Canonical qualified as Can
import Data.Char qualified as Char
import Data.Index qualified as Index
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Maybe qualified as Maybe
import Data.Name qualified as Name
import Gren.ModuleName qualified as ModuleName
import Reporting.Annotation qualified as A
import Reporting.Doc qualified as D
import Reporting.Render.Code qualified as Code
import Reporting.Render.Type qualified as RT
import Reporting.Render.Type.Localizer qualified as L
import Reporting.Report qualified as Report
import Reporting.Suggest qualified as Suggest
import Type.Class qualified as Class
import Type.Error qualified as T
import Prelude hiding (round)

-- ERRORS

data Error
  = BadExpr A.Region Category T.Type (Expected T.Type)
  | BadPattern A.Region PCategory T.Type (PExpected T.Type)
  | InfiniteType A.Region Name.Name T.Type
  | -- | A let's annotation names a type variable its definition cannot be
    -- general in: the definition uses something whose type the enclosing
    -- definition fixed. The region and name are the annotated definition's,
    -- the second name the type variable's (compiler#105, #187).
    AnnotationTooGeneral A.Region Name.Name Name.Name

-- EXPRESSION EXPECTATIONS

data Expected tipe
  = NoExpectation tipe
  | FromContext A.Region Context tipe
  | FromAnnotation Name.Name Int SubContext tipe

data Context
  = ArrayEntry Index.ZeroBased
  | Negate
  | OpLeft Name.Name
  | OpRight Name.Name
  | IfCondition
  | IfBranch Index.ZeroBased
  | CaseBranch Index.ZeroBased
  | CallArity MaybeName Int
  | CallArg MaybeName Index.ZeroBased
  | RecordAccess A.Region (Maybe Name.Name) A.Region Name.Name
  | RecordUpdateKeys (Map.Map Name.Name Can.FieldUpdate)
  | RecordUpdateValue Name.Name
  | Destructure
  | -- | The expression inside @(e : T)@, checked against @T@ (D358).
    Annotation
  | -- | A refinement's predicate, checked as a 'Bool' (geng-lang
    -- @m4-refine.md@ §RF17), and the name it refines.
    Refinement Name.Name

data SubContext
  = TypedIfBranch Index.ZeroBased
  | TypedCaseBranch Index.ZeroBased
  | TypedBody

data MaybeName
  = FuncName Name.Name
  | CtorName Name.Name
  | OpName Name.Name
  | NoName

data Category
  = Array
  | Number
  | Float
  | String
  | Char
  | If
  | Case
  | CallResult MaybeName
  | Lambda
  | Accessor Name.Name
  | Access Name.Name
  | Record
  | Effects
  | Local Name.Name
  | Foreign Name.Name
  | -- | @(e : T)@ as a whole, whose type is the annotation's (D358).
    Annotated

-- PATTERN EXPECTATIONS

data PExpected tipe
  = PNoExpectation tipe
  | PFromContext A.Region PContext tipe

data PContext
  = PTypedArg Name.Name Index.ZeroBased
  | PCaseMatch Index.ZeroBased
  | PCtorArg Name.Name Index.ZeroBased
  | PArrayEntry Index.ZeroBased

data PCategory
  = PRecord
  | PArray
  | PCtor Name.Name
  | PInt
  | PStr
  | PChr
  | PBool

-- HELPERS

typeReplace :: Expected a -> b -> Expected b
typeReplace expectation tipe =
  case expectation of
    NoExpectation _ ->
      NoExpectation tipe
    FromContext region context _ ->
      FromContext region context tipe
    FromAnnotation name arity context _ ->
      FromAnnotation name arity context tipe

ptypeReplace :: PExpected a -> b -> PExpected b
ptypeReplace expectation tipe =
  case expectation of
    PNoExpectation _ ->
      PNoExpectation tipe
    PFromContext region context _ ->
      PFromContext region context tipe

-- TO REPORT

toReport :: Code.Source -> L.Localizer -> Nominals -> Error -> Report.Report
toReport source localizer nominals err =
  case err of
    BadExpr region category actualType expected ->
      case nominalMismatch nominals actualType (wantedType expected) of
        Just mismatch ->
          toNominalReport source localizer nominals region category expected mismatch
        Nothing ->
          toExprReport source localizer region category actualType expected
    BadPattern region category tipe expected ->
      toPatternReport source localizer region category tipe expected
    InfiniteType region name overallType ->
      toInfiniteReport source localizer region name overallType
    AnnotationTooGeneral region name variable ->
      toTooGeneralReport source region name variable

-- TO PATTERN REPORT

toPatternReport :: Code.Source -> L.Localizer -> A.Region -> PCategory -> T.Type -> PExpected T.Type -> Report.Report
toPatternReport source localizer patternRegion category tipe expected =
  Report.Report "TYPE MISMATCH" patternRegion [] $
    case expected of
      PNoExpectation expectedType ->
        Code.toSnippet source patternRegion Nothing $
          ( "This pattern is being used in an unexpected way:",
            patternTypeComparison
              localizer
              tipe
              expectedType
              (addPatternCategory "It is" category)
              "But it needs to match:"
              []
          )
      PFromContext region context expectedType ->
        Code.toSnippet source region (Just patternRegion) $
          case context of
            PTypedArg name index ->
              ( D.reflow $
                  "The " <> D.ordinal index <> " argument to `" <> Name.toChars name <> "` is weird.",
                patternTypeComparison
                  localizer
                  tipe
                  expectedType
                  (addPatternCategory "The argument is a pattern that matches" category)
                  ( "But the type annotation on `"
                      <> Name.toChars name
                      <> "` says the "
                      <> D.ordinal index
                      <> " argument should be:"
                  )
                  []
              )
            PCaseMatch index ->
              if index == Index.first
                then
                  ( D.reflow $
                      "The 1st pattern in this `when` causing a mismatch:",
                    patternTypeComparison
                      localizer
                      tipe
                      expectedType
                      (addPatternCategory "The first pattern is trying to match" category)
                      "But the expression between `when` and `is` is:"
                      [ D.reflow $
                          "These can never match! Is the pattern the problem? Or is it the expression?"
                      ]
                  )
                else
                  ( D.reflow $
                      "The " <> D.ordinal index <> " pattern in this `when` does not match the previous ones.",
                    patternTypeComparison
                      localizer
                      tipe
                      expectedType
                      (addPatternCategory ("The " <> D.ordinal index <> " pattern is trying to match") category)
                      "But all the previous patterns match:"
                      [ D.link
                          "Note"
                          "A `when` expression can only handle one type of value, so you may want to use"
                          "custom-types"
                          "to handle “mixing” types."
                      ]
                  )
            PCtorArg name index ->
              ( D.reflow $
                  "The " <> D.ordinal index <> " argument to `" <> Name.toChars name <> "` is weird.",
                patternTypeComparison
                  localizer
                  tipe
                  expectedType
                  (addPatternCategory "It is trying to match" category)
                  ( "But `"
                      <> Name.toChars name
                      <> "` needs its "
                      <> D.ordinal index
                      <> " argument to be:"
                  )
                  []
              )
            PArrayEntry index ->
              ( D.reflow $
                  "The " <> D.ordinal index <> " pattern in this array does not match all the previous ones:",
                patternTypeComparison
                  localizer
                  tipe
                  expectedType
                  (addPatternCategory ("The " <> D.ordinal index <> " pattern is trying to match") category)
                  "But all the previous patterns in the array are:"
                  [ D.link
                      "Hint"
                      "Everything in an array must be the same type of value. This way, we never\
                      \ run into unexpected values partway through a Array.map, Array.foldl, etc. Read"
                      "custom-types"
                      "to learn how to “mix” types."
                  ]
              )

-- PATTERN HELPERS

patternTypeComparison :: L.Localizer -> T.Type -> T.Type -> String -> String -> [D.Doc] -> D.Doc
patternTypeComparison localizer actual expected iAmSeeing insteadOf contextHints =
  let (actualDoc, expectedDoc, problems) =
        T.toComparison localizer actual expected
   in D.stack $
        [ D.reflow iAmSeeing,
          D.indent 4 actualDoc,
          D.reflow insteadOf,
          D.indent 4 expectedDoc
        ]
          ++ problemsToHint problems
          ++ contextHints

addPatternCategory :: String -> PCategory -> String
addPatternCategory iAmTryingToMatch category =
  iAmTryingToMatch
    <> case category of
      PRecord -> " record values of type:"
      PArray -> " arrays of type:"
      PCtor name -> " `" <> Name.toChars name <> "` values of type:"
      PInt -> " integers:"
      PStr -> " strings:"
      PChr -> " characters:"
      PBool -> " booleans:"

-- EXPR HELPERS

typeComparison :: L.Localizer -> T.Type -> T.Type -> String -> String -> [D.Doc] -> D.Doc
typeComparison localizer actual expected iAmSeeing insteadOf contextHints =
  let (actualDoc, expectedDoc, problems) =
        T.toComparison localizer actual expected
   in D.stack $
        [ D.reflow iAmSeeing,
          D.indent 4 actualDoc,
          D.reflow insteadOf,
          D.indent 4 expectedDoc
        ]
          ++ contextHints
          ++ problemsToHint problems

loneType :: L.Localizer -> T.Type -> T.Type -> D.Doc -> [D.Doc] -> D.Doc
loneType localizer actual expected iAmSeeing furtherDetails =
  let (actualDoc, _, problems) =
        T.toComparison localizer actual expected
   in D.stack $
        [ iAmSeeing,
          D.indent 4 actualDoc
        ]
          ++ furtherDetails
          ++ problemsToHint problems

-- | A local's name as its author wrote it: a signature's names are typed
-- under @$sig$@ and the name (geng-lang review-2026-11-21 R2,
-- 'Type.Constrain.Expression.signatureName'), and a contract's, an
-- invariant's or a refined alias's under @$refined$@ or @$element$@ (R23),
-- which no program can write.
shownLocal :: Name.Name -> String
shownLocal name =
  let chars = Name.toChars name
   in case Maybe.mapMaybe (`List.stripPrefix` chars) ["$sig$", "$refined$", "$element$"] of
        written : _ -> written
        [] -> chars

addCategory :: String -> Category -> String
addCategory thisIs category =
  case category of
    Local name -> "This `" <> shownLocal name <> "` value is a:"
    Foreign name -> "This `" <> Name.toChars name <> "` value is a:"
    Access field -> "The value at ." <> Name.toChars field <> " is a:"
    Accessor field -> "This ." <> Name.toChars field <> " field access function has type:"
    If -> "This `if` expression produces:"
    Case -> "This `when` expression produces:"
    Array -> thisIs <> " an array of type:"
    Number -> thisIs <> " a number of type:"
    Float -> thisIs <> " a float of type:"
    String -> thisIs <> " a string of type:"
    Char -> thisIs <> " a character of type:"
    Lambda -> thisIs <> " an anonymous function of type:"
    Record -> thisIs <> " a record of type:"
    Effects -> thisIs <> " a thing for CORE LIBRARIES ONLY."
    Annotated -> "This annotated expression has type:"
    CallResult maybeName ->
      case maybeName of
        NoName -> thisIs <> ":"
        FuncName name -> "This `" <> shownLocal name <> "` call produces:"
        CtorName name -> "This `" <> Name.toChars name <> "` call produces:"
        OpName _ -> thisIs <> ":"

problemsToHint :: [T.Problem] -> [D.Doc]
problemsToHint problems =
  case problems of
    [] ->
      []
    problem : _ ->
      problemToHint problem

problemToHint :: T.Problem -> [D.Doc]
problemToHint problem =
  case problem of
    T.IntFloat ->
      [ D.fancyLink
          "Note"
          ["Read"]
          "implicit-casts"
          [ "to",
            "learn",
            "why",
            "Geng",
            "does",
            "not",
            "implicitly",
            "convert",
            "Ints",
            "to",
            "Floats.",
            "Use",
            D.green "toFloat",
            "and",
            D.green "Math.round",
            "to",
            "do",
            "explicit",
            "conversions."
          ]
      ]
    T.StringFromInt ->
      [ D.toFancyHint
          [ "Want",
            "to",
            "convert",
            "an",
            "Int",
            "into",
            "a",
            "String?",
            "Use",
            "the",
            D.green "String.fromInt",
            "function!"
          ]
      ]
    T.StringFromFloat ->
      [ D.toFancyHint
          [ "Want",
            "to",
            "convert",
            "a",
            "Float",
            "into",
            "a",
            "String?",
            "Use",
            "the",
            D.green "String.fromFloat",
            "function!"
          ]
      ]
    T.StringToInt ->
      [ D.toFancyHint
          [ "Want",
            "to",
            "convert",
            "a",
            "String",
            "into",
            "an",
            "Int?",
            "Use",
            "the",
            D.green "String.toInt",
            "function!"
          ]
      ]
    T.StringToFloat ->
      [ D.toFancyHint
          [ "Want",
            "to",
            "convert",
            "a",
            "String",
            "into",
            "a",
            "Float?",
            "Use",
            "the",
            D.green "String.toFloat",
            "function!"
          ]
      ]
    T.AnythingToBool ->
      [ D.toSimpleHint $
          "Geng does not have “truthiness” such that ints and strings and arrays\
          \ are automatically converted to booleans. Do that conversion explicitly!"
      ]
    T.AnythingFromMaybe ->
      [ D.toFancyHint
          [ "Use",
            D.green "Maybe.withDefault",
            "to",
            "handle",
            "possible",
            "errors.",
            "Longer",
            "term,",
            "it",
            "is",
            "usually",
            "better",
            "to",
            "write",
            "out",
            "the",
            "full",
            "`when`",
            "though!"
          ]
      ]
    T.ArityMismatch x y ->
      [ D.toSimpleHint $
          if x < y
            then "It looks like it takes too few arguments. I was expecting " ++ show (y - x) ++ " more."
            else "It looks like it takes too many arguments. I see " ++ show (x - y) ++ " extra."
      ]
    T.BadFlexSuper direction super _ tipe ->
      case tipe of
        T.Lambda _ _ _ -> badFlexSuper direction super tipe
        T.Infinite -> []
        T.Error -> []
        T.FlexVar _ -> []
        T.FlexSuper s _ -> badFlexFlexSuper super s
        T.RigidVar y -> badRigidVar y (toASuperThing super)
        T.RigidSuper s x -> badRigidSuper s (toASuperThing super) ++ alsoNeeds super s x
        T.Type _ _ _ -> badFlexSuper direction super tipe
        T.Record _ _ -> badFlexSuper direction super tipe
        T.Alias _ _ _ _ -> badFlexSuper direction super tipe
    T.BadRigidVar x tipe ->
      case tipe of
        T.Lambda _ _ _ -> badRigidVar x "a function"
        T.Infinite -> []
        T.Error -> []
        T.FlexVar _ -> []
        T.FlexSuper s _ -> badRigidVar x (toASuperThing s)
        T.RigidVar y -> badDoubleRigid x y
        T.RigidSuper _ y -> badDoubleRigid x y
        T.Type _ n _ -> badRigidVar x ("a `" ++ Name.toChars n ++ "` value")
        T.Record _ _ -> badRigidVar x "a record"
        T.Alias _ n _ _ -> badRigidVar x ("a `" ++ Name.toChars n ++ "` value")
    T.BadRigidSuper super x tipe ->
      case tipe of
        T.Lambda _ _ _ -> badRigidSuper super "a function"
        T.Infinite -> []
        T.Error -> []
        T.FlexVar _ -> []
        T.FlexSuper s _ -> badRigidSuper super (toASuperThing s) ++ alsoNeeds s super x
        T.RigidVar y -> badDoubleRigid x y
        T.RigidSuper _ y -> badDoubleRigid x y
        T.Type _ n _ -> badRigidSuper super ("a `" ++ Name.toChars n ++ "` value")
        T.Record _ _ -> badRigidSuper super "a record"
        T.Alias _ n _ _ -> badRigidSuper super ("a `" ++ Name.toChars n ++ "` value")
    T.FieldsMissing fields ->
      case map (D.green . D.fromName) fields of
        [] ->
          []
        [f1] ->
          [ D.toFancyHint ["Looks", "like", "the", f1, "field", "is", "missing."]
          ]
        fieldDocs ->
          [ D.toFancyHint $
              ["Looks", "like", "fields"] ++ D.commaSep "and" id fieldDocs ++ ["are", "missing."]
          ]
    T.FieldTypo typo possibilities ->
      case Suggest.sort (Name.toChars typo) Name.toChars possibilities of
        [] ->
          []
        nearest : _ ->
          [ D.toFancyHint $
              [ "Seems",
                "like",
                "a",
                "record",
                "field",
                "typo.",
                "Maybe",
                D.dullyellow (D.fromName typo),
                "should",
                "be",
                D.green (D.fromName nearest) <> "?"
              ],
            D.toSimpleHint
              "Can more type annotations be added? Type annotations always help me give\
              \ more specific messages, and I think they could help a lot in this case!"
          ]

-- BAD RIGID HINTS

badRigidVar :: Name.Name -> String -> [D.Doc]
badRigidVar name aThing =
  [ D.toSimpleHint $
      "Your type annotation uses type variable `"
        ++ Name.toChars name
        ++ "` which means ANY type of value can flow through, but your code is saying it specifically wants "
        ++ aThing
        ++ ". Maybe change your type annotation to\
           \ be more specific? Maybe change the code to be more general?",
    D.reflowLink "Read" "type-annotations" "for more advice!"
  ]

badDoubleRigid :: Name.Name -> Name.Name -> [D.Doc]
badDoubleRigid x y =
  [ D.toSimpleHint $
      "Your type annotation uses `"
        ++ Name.toChars x
        ++ "` and `"
        ++ Name.toChars y
        ++ "` as separate type variables. Your code seems to be saying they are the\
           \ same though. Maybe they should be the same in your type annotation?\
           \ Maybe your code uses them in a weird way?",
    D.reflowLink "Read" "type-annotations" "for more advice!"
  ]

-- | How a constrained variable is described in a hint.
--
-- The class rather than a spelling (D135). `number` and `appendable` were
-- variable /names/ with meaning until verb 7, so a message could say
-- "a `number` value" and point at something the reader could write. They are
-- ordinary names now and `Num a =>` is what a reader writes, so what these say
-- is the constraint.
toASuperThing :: T.Super -> String
toASuperThing super =
  "a value whose type is in " ++ classNames super

-- | `Num`, or `Num` and `Integral`: the classes as a reader writes them.
classNames :: T.Super -> String
classNames (T.Super classes) =
  case map (\c -> "`" ++ Name.toChars (snd (Class.toDeclared c)) ++ "`") classes of
    [] -> "no class"
    [one] -> one
    names -> List.intercalate ", " (init names) ++ " and " ++ last names

-- | D146's case, when the variable's own classes are not enough: at a type
-- variable one class does not bring another with it, so a function that needs
-- both writes both.
alsoNeeds :: T.Super -> T.Super -> Name.Name -> [D.Doc]
alsoNeeds (T.Super want) (T.Super have) var =
  case filter (`notElem` have) want of
    [] -> []
    missing ->
      let written = List.sort (List.nub (have ++ missing))
          constraint c = Name.toChars (snd (Class.toDeclared c)) ++ " " ++ Name.toChars var
       in [ D.toSimpleHint $
              "At a type variable one class does not bring another with it, even where every\
              \ type in one is in the other. A definition that needs both writes both: `("
                ++ List.intercalate ", " (map constraint written)
                ++ ") =>`."
          ]

-- BAD SUPER HINTS

badFlexSuper :: T.Direction -> T.Super -> T.Type -> [D.Doc]
badFlexSuper direction super tipe =
  case super of
    T.Super _ ->
      case tipe of
        T.Type home name _ | T.isString home name ->
          case direction of
            T.Have ->
              [ D.toFancyHint ["Try", "using", D.green "String.fromInt", "to", "convert", "it", "to", "a", "string?"]
              ]
            T.Need ->
              [ D.toFancyHint ["Try", "using", D.green "String.toInt", "to", "convert", "it", "to", "an", "integer?"]
              ]
        T.Type _ name _ ->
          [ D.toSimpleHint $
              "`" ++ Name.toChars name ++ "` is not a type in " ++ classNames super ++ "."
          ]
        _ ->
          [ D.toSimpleHint $
              "Only a type in " ++ classNames super ++ " works here."
          ]

badRigidSuper :: T.Super -> String -> [D.Doc]
badRigidSuper super aThing =
  [ D.toSimpleHint $
      "The "
        ++ classNames super
        ++ " constraint in your type annotation is saying that any type in it\
           \ can flow through, but your code is saying it specifically wants "
        ++ aThing
        ++ ". Maybe change your type annotation to\
           \ be more specific? Maybe change the code to be more general?",
    D.reflowLink "Read" "type-annotations" "for more advice!"
  ]

badFlexFlexSuper :: T.Super -> T.Super -> [D.Doc]
badFlexFlexSuper (T.Super s1) (T.Super s2) =
  [ D.toSimpleHint $
      "No type is in all of " ++ classNames (T.Super (List.sort (List.nub (s1 ++ s2)))) ++ "."
  ]

-- TO EXPR REPORT

toExprReport :: Code.Source -> L.Localizer -> A.Region -> Category -> T.Type -> Expected T.Type -> Report.Report
toExprReport source localizer exprRegion category tipe expected =
  case expected of
    NoExpectation expectedType ->
      Report.Report "TYPE MISMATCH" exprRegion [] $
        Code.toSnippet
          source
          exprRegion
          Nothing
          ( "This expression is being used in an unexpected way:",
            typeComparison
              localizer
              tipe
              expectedType
              (addCategory "It is" category)
              "But you are trying to use it as:"
              []
          )
    FromAnnotation name _arity subContext expectedType ->
      let thing =
            case subContext of
              TypedIfBranch index -> D.ordinal index <> " branch of this `if` expression:"
              TypedCaseBranch index -> D.ordinal index <> " branch of this `when` expression:"
              TypedBody -> "body of the `" <> Name.toChars name <> "` definition:"

          itIs =
            case subContext of
              TypedIfBranch index -> "The " <> D.ordinal index <> " branch is"
              TypedCaseBranch index -> "The " <> D.ordinal index <> " branch is"
              TypedBody -> "The body is"
       in Report.Report "TYPE MISMATCH" exprRegion [] $
            Code.toSnippet source exprRegion Nothing $
              ( D.reflow ("Something is off with the " <> thing),
                typeComparison
                  localizer
                  tipe
                  expectedType
                  (addCategory itIs category)
                  ("But the type annotation on `" <> Name.toChars name <> "` says it should be:")
                  []
              )
    FromContext region context expectedType ->
      let mismatch (maybeHighlight, problem, thisIs, insteadOf, furtherDetails) =
            Report.Report "TYPE MISMATCH" exprRegion [] $
              Code.toSnippet
                source
                region
                maybeHighlight
                ( D.reflow problem,
                  typeComparison localizer tipe expectedType (addCategory thisIs category) insteadOf furtherDetails
                )

          badType (maybeHighlight, problem, thisIs, furtherDetails) =
            Report.Report "TYPE MISMATCH" exprRegion [] $
              Code.toSnippet
                source
                region
                maybeHighlight
                ( D.reflow problem,
                  loneType localizer tipe expectedType (D.reflow (addCategory thisIs category)) furtherDetails
                )

          custom maybeHighlight docPair =
            Report.Report "TYPE MISMATCH" exprRegion [] $
              Code.toSnippet source region maybeHighlight docPair
       in case context of
            ArrayEntry index ->
              let ith = D.ordinal index
               in mismatch
                    ( Just exprRegion,
                      "The " <> ith <> " element of this array does not match all the previous elements:",
                      "The " <> ith <> " element is",
                      "But all the previous elements in the array are:",
                      [ D.link
                          "Hint"
                          "Everything in a array must be the same type of value. This way, we never\
                          \ run into unexpected values partway through a Array.map, Array.foldl, etc. Read"
                          "custom-types"
                          "to learn how to “mix” types."
                      ]
                    )
            Negate ->
              badType
                ( Just exprRegion,
                  "I do not know how to negate this type of value:",
                  "It is",
                  [ D.fillSep
                      [ "But",
                        "I",
                        "only",
                        "now",
                        "how",
                        "to",
                        "negate",
                        D.dullyellow "Int",
                        "and",
                        D.dullyellow "Float",
                        "values."
                      ]
                  ]
                )
            OpLeft op ->
              custom (Just exprRegion) $
                opLeftToDocs localizer category op tipe expectedType
            OpRight op ->
              case opRightToDocs localizer category op tipe expectedType of
                EmphBoth details ->
                  custom Nothing details
                EmphRight details ->
                  custom (Just exprRegion) details
            IfCondition ->
              badType
                ( Just exprRegion,
                  "This `if` condition does not evaluate to a boolean value, True or False.",
                  "It is",
                  [ D.fillSep ["But", "I", "need", "this", "`if`", "condition", "to", "be", "a", D.dullyellow "Bool", "value."]
                  ]
                )
            Refinement name ->
              badType
                ( Just exprRegion,
                  "The refinement of `" <> Name.toChars name <> "` is not a condition:",
                  "It is",
                  [ D.fillSep ["But", "a", "refinement", "has", "to", "be", "a", D.dullyellow "Bool", "value,", "True", "for", "every", "value", "it", "allows."]
                  ]
                )
            IfBranch index ->
              let ith = D.ordinal index
               in mismatch
                    ( Just exprRegion,
                      "The " <> ith <> " branch of this `if` does not match all the previous branches:",
                      "The " <> ith <> " branch is",
                      "But all the previous branches result in:",
                      [ D.link
                          "Hint"
                          "All branches in an `if` must produce the same type of values. This way, no\
                          \ matter which branch we take, the result is always a consistent shape. Read"
                          "custom-types"
                          "to learn how to “mix” types."
                      ]
                    )
            CaseBranch index ->
              let ith = D.ordinal index
               in mismatch
                    ( Just exprRegion,
                      "The " <> ith <> " branch of this `when` does not match all the previous branches:",
                      "The " <> ith <> " branch is",
                      "But all the previous branches result in:",
                      [ D.link
                          "Hint"
                          "All branches in a `when` must produce the same type of values. This way, no\
                          \ matter which branch we take, the result is always a consistent shape. Read"
                          "custom-types"
                          "to learn how to “mix” types."
                      ]
                    )
            CallArity maybeFuncName numGivenArgs ->
              Report.Report "TOO MANY ARGS" exprRegion [] $
                Code.toSnippet source region (Just exprRegion) $
                  case countArgs tipe of
                    0 ->
                      let thisValue =
                            case maybeFuncName of
                              NoName -> "This value"
                              FuncName name -> "The `" <> shownLocal name <> "` value"
                              CtorName name -> "The `" <> Name.toChars name <> "` value"
                              OpName op -> "The (" <> Name.toChars op <> ") operator"
                       in ( D.reflow $ thisValue <> " is not a function, but it was given " <> D.args numGivenArgs <> ".",
                            D.reflow $ "Are there any missing commas? Or missing parentheses?"
                          )
                    n ->
                      let thisFunction =
                            case maybeFuncName of
                              NoName -> "This function"
                              FuncName name -> "The `" <> shownLocal name <> "` function"
                              CtorName name -> "The `" <> Name.toChars name <> "` constructor"
                              OpName op -> "The (" <> Name.toChars op <> ") operator"
                       in ( D.reflow $ thisFunction <> " expects " <> D.args n <> ", but it got " <> show numGivenArgs <> " instead.",
                            D.reflow $ "Are there any missing commas? Or missing parentheses?"
                          )
            CallArg maybeFuncName index ->
              let ith = D.ordinal index

                  thisFunction =
                    case maybeFuncName of
                      NoName -> "this function"
                      FuncName name -> "`" <> shownLocal name <> "`"
                      CtorName name -> "`" <> Name.toChars name <> "`"
                      OpName op -> "(" <> Name.toChars op <> ")"
               in mismatch
                    ( Just exprRegion,
                      "The " <> ith <> " argument to " <> thisFunction <> " is not what I expect:",
                      "This argument is",
                      "But " <> thisFunction <> " needs the " <> ith <> " argument to be:",
                      if Index.toHuman index == 1
                        then []
                        else
                          [ D.toSimpleHint $
                              "I always figure out the argument types from left to right. If an argument\
                              \ is acceptable, I assume it is “correct” and move on. So the problem may\
                              \ actually be in one of the previous arguments!"
                          ]
                    )
            RecordAccess recordRegion maybeName fieldRegion field ->
              case T.iteratedDealias tipe of
                T.Record fields ext ->
                  custom
                    (Just fieldRegion)
                    ( D.reflow $
                        "This "
                          <> maybe "" (\n -> "`" <> Name.toChars n <> "`") maybeName
                          <> " record does not have a `"
                          <> Name.toChars field
                          <> "` field:",
                      case Suggest.sort (Name.toChars field) (Name.toChars . fst) (Map.toList fields) of
                        [] ->
                          D.reflow "In fact, it is a record with NO fields!"
                        f : fs ->
                          D.stack
                            [ D.reflow $
                                "This is usually a typo. Here are the "
                                  <> maybe "" (\n -> "`" <> Name.toChars n <> "`") maybeName
                                  <> " fields that are most similar:",
                              toNearbyRecord localizer f fs ext,
                              D.fillSep
                                [ "So",
                                  "maybe",
                                  D.dullyellow (D.fromName field),
                                  "should",
                                  "be",
                                  D.green (D.fromName (fst f)) <> "?"
                                ]
                            ]
                    )
                _ ->
                  badType
                    ( Just recordRegion,
                      "This is not a record, so it has no fields to access!",
                      "It is",
                      [ D.fillSep
                          [ "But",
                            "I",
                            "need",
                            "a",
                            "record",
                            "with",
                            "a",
                            D.dullyellow (D.fromName field),
                            "field!"
                          ]
                      ]
                    )
            RecordUpdateKeys expectedFields ->
              case T.iteratedDealias tipe of
                T.Record actualFields ext ->
                  case Map.lookupMin (Map.difference expectedFields actualFields) of
                    Nothing ->
                      mismatch
                        ( Nothing,
                          "Something is off with this record update:",
                          "The record is",
                          "But this update needs it to be compatable with:",
                          [ D.reflow
                              "Do you mind creating an <http://sscce.org/> that produces this error message and\
                              \ sharing it at <https://github.com/geng-language/geng/issues> so we\
                              \ can try to give better advice here?"
                          ]
                        )
                    Just (field, Can.FieldUpdate fieldRegion _) ->
                      let fStr = "`" <> Name.toChars field <> "`"
                       in custom
                            (Just fieldRegion)
                            ( D.reflow $
                                "The record does not have a " <> fStr <> " field:",
                              case Suggest.sort (Name.toChars field) (Name.toChars . fst) (Map.toList actualFields) of
                                [] ->
                                  D.reflow $ "In fact, this is a record with NO fields!"
                                f : fs ->
                                  D.stack
                                    [ D.reflow $
                                        "This is usually a typo. Here are the fields that are most similar:",
                                      toNearbyRecord localizer f fs ext,
                                      D.fillSep
                                        [ "So",
                                          "maybe",
                                          D.dullyellow (D.fromName field),
                                          "should",
                                          "be",
                                          D.green (D.fromName (fst f)) <> "?"
                                        ]
                                    ]
                            )
                _ ->
                  badType
                    ( Just exprRegion,
                      "This is not a record, so it has no fields to update!",
                      "It is",
                      [ D.reflow $ "But I need a record!"
                      ]
                    )
            RecordUpdateValue field ->
              mismatch
                ( Just exprRegion,
                  "I cannot update the `" <> Name.toChars field <> "` field like this:",
                  "You are trying to update `" <> Name.toChars field <> "` to be",
                  "But it should be:",
                  [ D.toSimpleNote
                      "The record update syntax does not allow you to change the type of fields.\
                      \ You can achieve that with record constructors or the record literal syntax."
                  ]
                )
            Destructure ->
              mismatch
                ( Nothing,
                  "This definition is causing issues:",
                  "You are defining",
                  "But then trying to destructure it as:",
                  []
                )
            Annotation ->
              mismatch
                ( Just exprRegion,
                  "This expression does not match the type annotation on it:",
                  "The expression is",
                  "But the annotation says it is:",
                  []
                )

-- HELPERS

countArgs :: T.Type -> Int
countArgs tipe =
  case tipe of
    T.Lambda _ _ stuff ->
      1 + length stuff
    _ ->
      0

-- FIELD NAME HELPERS

toNearbyRecord :: L.Localizer -> (Name.Name, T.Type) -> [(Name.Name, T.Type)] -> T.Extension -> D.Doc
toNearbyRecord localizer f fs ext =
  D.indent 4 $
    if length fs <= 3
      then RT.vrecord (map (fieldToDocs localizer) (f : fs)) (extToDoc ext)
      else RT.vrecordSnippet (fieldToDocs localizer f) (map (fieldToDocs localizer) (take 3 fs))

fieldToDocs :: L.Localizer -> (Name.Name, T.Type) -> (D.Doc, D.Doc)
fieldToDocs localizer (name, tipe) =
  ( D.fromName name,
    T.toDoc localizer RT.None tipe
  )

extToDoc :: T.Extension -> Maybe D.Doc
extToDoc ext =
  case ext of
    T.Closed -> Nothing
    T.FlexOpen x -> Just (D.fromName x)
    T.RigidOpen x -> Just (D.fromName x)

-- OP LEFT

opLeftToDocs :: L.Localizer -> Category -> Name.Name -> T.Type -> T.Type -> (D.Doc, D.Doc)
opLeftToDocs localizer category op tipe expected =
  case op of
    "+"
      | isString tipe -> badStringAdd
      | isArray tipe -> badArrayAdd localizer category "left" tipe expected
      | otherwise -> badMath localizer category "Addition" "left" "+" tipe expected []
    "*"
      | isArray tipe -> badArrayMul localizer category "left" tipe expected
      | otherwise -> badMath localizer category "Multiplication" "left" "*" tipe expected []
    "-" -> badMath localizer category "Subtraction" "left" "-" tipe expected []
    "^" -> badMath localizer category "Exponentiation" "left" "^" tipe expected []
    "/" -> badFDiv localizer "left" tipe expected
    "//" -> badIDiv localizer "left" tipe expected
    "&&" -> badBool localizer "&&" "left" tipe expected
    "||" -> badBool localizer "||" "left" tipe expected
    "<" -> badCompLeft localizer category "<" "left" tipe expected
    ">" -> badCompLeft localizer category ">" "left" tipe expected
    "<=" -> badCompLeft localizer category "<=" "left" tipe expected
    ">=" -> badCompLeft localizer category ">=" "left" tipe expected
    "++" -> badAppendLeft localizer category tipe expected
    "<|" ->
      ( "The left side of (<|) needs to be a function so I can pipe arguments to it!",
        loneType
          localizer
          tipe
          expected
          (D.reflow (addCategory "I am seeing" category))
          [ D.reflow $ "This needs to be some kind of function though!"
          ]
      )
    _ ->
      ( D.reflow $
          "The left argument of (" <> Name.toChars op <> ") is causing problems:",
        typeComparison
          localizer
          tipe
          expected
          (addCategory "The left argument is" category)
          ("But (" <> Name.toChars op <> ") needs the left argument to be:")
          []
      )

-- OP RIGHT

data RightDocs
  = EmphBoth (D.Doc, D.Doc)
  | EmphRight (D.Doc, D.Doc)

opRightToDocs :: L.Localizer -> Category -> Name.Name -> T.Type -> T.Type -> RightDocs
opRightToDocs localizer category op tipe expected =
  case op of
    "+"
      | isFloat expected && isInt tipe -> badCast op FloatInt
      | isInt expected && isFloat tipe -> badCast op IntFloat
      | isString tipe -> EmphRight $ badStringAdd
      | isArray tipe -> EmphRight $ badArrayAdd localizer category "right" tipe expected
      | otherwise -> EmphRight $ badMath localizer category "Addition" "right" "+" tipe expected []
    "*"
      | isFloat expected && isInt tipe -> badCast op FloatInt
      | isInt expected && isFloat tipe -> badCast op IntFloat
      | isArray tipe -> EmphRight $ badArrayMul localizer category "right" tipe expected
      | otherwise -> EmphRight $ badMath localizer category "Multiplication" "right" "*" tipe expected []
    "-"
      | isFloat expected && isInt tipe -> badCast op FloatInt
      | isInt expected && isFloat tipe -> badCast op IntFloat
      | otherwise ->
          EmphRight $ badMath localizer category "Subtraction" "right" "-" tipe expected []
    "^"
      | isFloat expected && isInt tipe -> badCast op FloatInt
      | isInt expected && isFloat tipe -> badCast op IntFloat
      | otherwise ->
          EmphRight $ badMath localizer category "Exponentiation" "right" "^" tipe expected []
    "/" -> EmphRight $ badFDiv localizer "right" tipe expected
    "//" -> EmphRight $ badIDiv localizer "right" tipe expected
    "&&" -> EmphRight $ badBool localizer "&&" "right" tipe expected
    "||" -> EmphRight $ badBool localizer "||" "right" tipe expected
    "<" -> badCompRight localizer "<" tipe expected
    ">" -> badCompRight localizer ">" tipe expected
    "<=" -> badCompRight localizer "<=" tipe expected
    ">=" -> badCompRight localizer ">=" tipe expected
    "==" -> badEquality localizer "==" tipe expected
    "/=" -> badEquality localizer "/=" tipe expected
    "++" -> badAppendRight localizer category tipe expected
    "<|" ->
      EmphRight
        ( D.reflow $ "I cannot send this through the (<|) pipe:",
          typeComparison
            localizer
            tipe
            expected
            "The argument is:"
            "But (<|) is piping it to a function that expects:"
            []
        )
    "|>" ->
      case (tipe, expected) of
        (T.Lambda expectedArgType _ _, T.Lambda argType _ _) ->
          EmphRight
            ( D.reflow $ "This function cannot handle the argument sent through the (|>) pipe:",
              typeComparison
                localizer
                argType
                expectedArgType
                "The argument is:"
                "But (|>) is piping it to a function that expects:"
                []
            )
        _ ->
          EmphRight
            ( D.reflow $ "The right side of (|>) needs to be a function so I can pipe arguments to it!",
              loneType
                localizer
                tipe
                expected
                (D.reflow (addCategory "But instead of a function, I am seeing" category))
                []
            )
    _ ->
      badOpRightFallback localizer category op tipe expected

badOpRightFallback :: L.Localizer -> Category -> Name.Name -> T.Type -> T.Type -> RightDocs
badOpRightFallback localizer category op tipe expected =
  EmphRight
    ( D.reflow $
        "The right argument of (" <> Name.toChars op <> ") is causing problems.",
      typeComparison
        localizer
        tipe
        expected
        (addCategory "The right argument is" category)
        ("But (" <> Name.toChars op <> ") needs the right argument to be:")
        [ D.toSimpleHint $
            "With operators like ("
              ++ Name.toChars op
              ++ ") I always check the left\
                 \ side first. If it seems fine, I assume it is correct and check the right\
                 \ side. So the problem may be in how the left and right arguments interact!"
        ]
    )

isInt :: T.Type -> Bool
isInt tipe =
  case tipe of
    T.Type home name [] ->
      T.isInt home name
    _ ->
      False

-- | One of the ten numeric types, all of which `Basics` declares (D148, D342).
isNumeric :: T.Type -> Bool
isNumeric tipe =
  case tipe of
    T.Type home name []
      | home == ModuleName.basics ->
          name `elem` [Name.int, Name.float, Name.int64, Name.uint32, Name.uint64, Name.bigInt, Name.float32, Name.int8, Name.uint8, Name.int16, Name.uint16]
    T.Alias _ _ _ real ->
      isNumeric real
    _ ->
      False

isFloat :: T.Type -> Bool
isFloat tipe =
  case tipe of
    T.Type home name [] ->
      T.isFloat home name
    _ ->
      False

isString :: T.Type -> Bool
isString tipe =
  case tipe of
    T.Type home name [] ->
      T.isString home name
    _ ->
      False

isArray :: T.Type -> Bool
isArray tipe =
  case tipe of
    T.Type home name [_] ->
      T.isArray home name
    _ ->
      False

-- BAD APPEND

data AppendType
  = ANumber D.Doc D.Doc
  | AString
  | AArray
  | AOther

toAppendType :: T.Type -> AppendType
toAppendType tipe =
  case tipe of
    T.Type home name _
      | T.isInt home name -> ANumber "Int" "String.fromInt"
      | T.isFloat home name -> ANumber "Float" "String.fromFloat"
      | T.isString home name -> AString
      | T.isArray home name -> AArray
    T.FlexSuper _ _ -> ANumber "number" "String.fromInt"
    _ -> AOther

badAppendLeft :: L.Localizer -> Category -> T.Type -> T.Type -> (D.Doc, D.Doc)
badAppendLeft localizer category tipe expected =
  case toAppendType tipe of
    ANumber thing stringFromThing ->
      ( D.fillSep
          [ "The",
            "(++)",
            "operator",
            "can",
            "append",
            "Array",
            "and",
            "String",
            "values,",
            "but",
            "not",
            D.dullyellow thing,
            "values",
            "like",
            "this:"
          ],
        D.fillSep
          [ "Try",
            "using",
            D.green stringFromThing,
            "to",
            "turn",
            "it",
            "into",
            "a",
            "String?",
            "Or",
            "put",
            "it",
            "in",
            "[]",
            "to",
            "make",
            "it",
            "an",
            "array?"
          ]
      )
    _ ->
      ( D.reflow $
          "The (++) operator cannot append this type of value:",
        loneType
          localizer
          tipe
          expected
          (D.reflow (addCategory "I am seeing" category))
          [ D.fillSep
              [ "But",
                "the",
                "(++)",
                "operator",
                "is",
                "only",
                "for",
                "appending",
                D.dullyellow "Array",
                "and",
                D.dullyellow "String",
                "values.",
                "Maybe",
                "put",
                "this",
                "value",
                "in",
                "[]",
                "to",
                "make",
                "it",
                "an",
                "array?"
              ]
          ]
      )

badAppendRight :: L.Localizer -> Category -> T.Type -> T.Type -> RightDocs
badAppendRight localizer category tipe expected =
  case (toAppendType expected, toAppendType tipe) of
    (AString, ANumber thing stringFromThing) ->
      EmphRight
        ( D.fillSep
            [ "I",
              "thought",
              "I",
              "was",
              "appending",
              D.dullyellow "String",
              "values",
              "here,",
              "not",
              D.dullyellow thing,
              "values",
              "like",
              "this:"
            ],
          D.fillSep
            ["Try", "using", D.green stringFromThing, "to", "turn", "it", "into", "a", "string?"]
        )
    (AArray, ANumber thing _) ->
      EmphRight
        ( D.fillSep
            [ "I",
              "thought",
              "I",
              "was",
              "appending",
              D.dullyellow "Array",
              "values",
              "here,",
              "not",
              D.dullyellow thing,
              "values",
              "like",
              "this:"
            ],
          D.reflow "Try putting it in [] to make it an array?"
        )
    (AString, AArray) ->
      EmphBoth
        ( D.reflow $
            "The (++) operator needs the same type of value on both sides:",
          D.fillSep
            [ "I",
              "see",
              "a",
              D.dullyellow "String",
              "on",
              "the",
              "left",
              "and",
              "a",
              D.dullyellow "Array",
              "on",
              "the",
              "right.",
              "Which",
              "should",
              "it",
              "be?",
              "Does",
              "the",
              "string",
              "need",
              "[]",
              "around",
              "it",
              "to",
              "become",
              "an",
              "array?"
            ]
        )
    (AArray, AString) ->
      EmphBoth
        ( D.reflow $
            "The (++) operator needs the same type of value on both sides:",
          D.fillSep
            [ "I",
              "see",
              "an",
              D.dullyellow "Array",
              "on",
              "the",
              "left",
              "and",
              "a",
              D.dullyellow "String",
              "on",
              "the",
              "right.",
              "Which",
              "should",
              "it",
              "be?",
              "Does",
              "the",
              "string",
              "need",
              "[]",
              "around",
              "it",
              "to",
              "become",
              "an",
              "array?"
            ]
        )
    (_, _) ->
      EmphBoth
        ( D.reflow $
            "The (++) operator cannot append these two values:",
          typeComparison
            localizer
            expected
            tipe
            "I already figured out that the left side of (++) is:"
            (addCategory "But this clashes with the right side, which is" category)
            []
        )

-- BAD MATH

data ThisThenThat = FloatInt | IntFloat

badCast :: Name.Name -> ThisThenThat -> RightDocs
badCast op thisThenThat =
  EmphBoth
    ( D.reflow $
        "I need both sides of (" <> Name.toChars op <> ") to be the exact same type. Both Int or both Float.",
      let anInt = ["an", D.dullyellow "Int"]
          aFloat = ["a", D.dullyellow "Float"]
          toFloat = D.green "toFloat"
          round = D.green "Math.round"
       in case thisThenThat of
            FloatInt ->
              badCastHelp aFloat anInt round toFloat
            IntFloat ->
              badCastHelp anInt aFloat toFloat round
    )

badCastHelp :: [D.Doc] -> [D.Doc] -> D.Doc -> D.Doc -> D.Doc
badCastHelp anInt aFloat toFloat round =
  D.stack
    [ D.fillSep $
        ["But", "I", "see"]
          ++ anInt
          ++ ["on", "the", "left", "and"]
          ++ aFloat
          ++ ["on", "the", "right."],
      D.fillSep
        [ "Use",
          toFloat,
          "on",
          "the",
          "left",
          "(or",
          round,
          "on",
          "the",
          "right)",
          "to",
          "make",
          "both",
          "sides",
          "match!"
        ],
      D.link "Note" "Read" "implicit-casts" "to learn why Geng does not implicitly convert Ints to Floats."
    ]

badStringAdd :: (D.Doc, D.Doc)
badStringAdd =
  ( D.fillSep ["I", "cannot", "do", "addition", "with", D.dullyellow "String", "values", "like", "this", "one:"],
    D.stack
      [ D.fillSep
          [ "The",
            "(+)",
            "operator",
            "only",
            "works",
            "with",
            D.dullyellow "Int",
            "and",
            D.dullyellow "Float",
            "values."
          ],
        D.toFancyHint
          [ "Switch",
            "to",
            "the",
            D.green "(++)",
            "operator",
            "to",
            "append",
            "strings!"
          ]
      ]
  )

badArrayAdd :: L.Localizer -> Category -> String -> T.Type -> T.Type -> (D.Doc, D.Doc)
badArrayAdd localizer category direction tipe expected =
  ( "I cannot do addition with array:",
    loneType
      localizer
      tipe
      expected
      (D.reflow (addCategory ("The " <> direction <> " side of (+) is") category))
      [ D.fillSep
          [ "But",
            "(+)",
            "only",
            "works",
            "with",
            D.dullyellow "Int",
            "and",
            D.dullyellow "Float",
            "values."
          ],
        D.toFancyHint
          [ "Switch",
            "to",
            "the",
            D.green "(++)",
            "operator",
            "to",
            "append",
            "arrays!"
          ]
      ]
  )

badArrayMul :: L.Localizer -> Category -> String -> T.Type -> T.Type -> (D.Doc, D.Doc)
badArrayMul localizer category direction tipe expected =
  badMath
    localizer
    category
    "Multiplication"
    direction
    "*"
    tipe
    expected
    [ D.toFancyHint
        [ "Maybe",
          "you",
          "want",
          D.green "Array.repeat",
          "to",
          "build",
          "an",
          "array",
          "of",
          "repeated",
          "values?"
        ]
    ]

badMath :: L.Localizer -> Category -> String -> String -> String -> T.Type -> T.Type -> [D.Doc] -> (D.Doc, D.Doc)
badMath localizer category operation direction op tipe expected otherHints
  | isNumeric tipe && isNumeric expected =
      -- Two numeric types that are not the same one. Elm's text below says the
      -- operator "only works with Int and Float", which was true with two numeric
      -- types and is false of every pair D2 added: `UInt64` works with (+), it
      -- just does not work with an `Int`. D157 made this the error a value
      -- binding used at two widths gets (`classes.md` §0.3), so it says what
      -- happened instead.
      ( D.reflow $
          "The two sides of (" ++ op ++ ") are different numeric types:",
        typeComparison
          localizer
          tipe
          expected
          (addCategory ("The " <> direction <> " side of (" <> op <> ") is") category)
          "But the other side is:"
          [ D.reflow $
              "Arithmetic needs both sides to be the same type, and Geng never converts\
              \ between numeric types for you. A value defined without an annotation and\
              \ without arguments has one numeric type, the one its first use gives it.",
            D.toSimpleHint $
              "Give the value a type annotation, write one value per type, or convert\
              \ explicitly with a function from the module named after the type, like\
              \ `UInt64.fromInt` or `Int64.toInt`."
          ]
      )
  | otherwise =
      ( D.reflow $
          operation ++ " does not work with this value:",
        loneType
          localizer
          tipe
          expected
          (D.reflow (addCategory ("The " <> direction <> " side of (" <> op <> ") is") category))
          ( [ D.fillSep
                [ "But",
                  "(" <> D.fromChars op <> ")",
                  "only",
                  "works",
                  "with",
                  "a",
                  "type",
                  "in",
                  D.dullyellow "`Num`" <> ",",
                  "such",
                  "as",
                  D.dullyellow "Int" <> ",",
                  D.dullyellow "Float",
                  "or",
                  D.dullyellow "UInt64" <> "."
                ]
            ]
              ++ otherHints
          )
      )

badFDiv :: L.Localizer -> D.Doc -> T.Type -> T.Type -> (D.Doc, D.Doc)
badFDiv localizer direction tipe expected =
  ( D.reflow $
      "The (/) operator is specifically for floating-point division:",
    if isInt tipe
      then
        D.stack
          [ D.fillSep
              [ "The",
                direction,
                "side",
                "of",
                "(/)",
                "must",
                "be",
                "a",
                D.dullyellow "Float" <> ",",
                "but",
                "I",
                "am",
                "seeing",
                "an",
                D.dullyellow "Int" <> ".",
                "I",
                "recommend:"
              ],
            D.vcat
              [ D.green "toFloat" <> " for explicit conversions     " <> D.black "(toFloat 5 / 2) == 2.5",
                D.green "(//)   " <> " for integer division         " <> D.black "(5 // 2)        == 2"
              ],
            D.link "Note" "Read" "implicit-casts" "to learn why Geng does not implicitly convert Ints to Floats."
          ]
      else
        loneType
          localizer
          tipe
          expected
          ( D.fillSep
              [ "The",
                direction,
                "side",
                "of",
                "(/)",
                "must",
                "be",
                "a",
                D.dullyellow "Float" <> ",",
                "but",
                "instead",
                "I",
                "am",
                "seeing:"
              ]
          )
          []
  )

badIDiv :: L.Localizer -> D.Doc -> T.Type -> T.Type -> (D.Doc, D.Doc)
badIDiv localizer direction tipe expected =
  ( D.reflow $
      "The (//) operator is specifically for integer division:",
    if isFloat tipe
      then
        D.stack
          [ D.fillSep
              [ "The",
                direction,
                "side",
                "of",
                "(//)",
                "must",
                "be",
                "an",
                D.dullyellow "Int" <> ",",
                "but",
                "I",
                "am",
                "seeing",
                "a",
                D.dullyellow "Float" <> ".",
                "I",
                "recommend",
                "doing",
                "the",
                "conversion",
                "explicitly",
                "with",
                "one",
                "of",
                "these",
                "functions:"
              ],
            D.vcat
              [ D.green "Math.round" <> " 3.5     == 4",
                D.green "Math.floor" <> " 3.5     == 3",
                D.green "Math.ceiling" <> " 3.5   == 4",
                D.green "Math.truncate" <> " 3.5  == 3"
              ],
            D.link "Note" "Read" "implicit-casts" "to learn why Geng does not implicitly convert Ints to Floats."
          ]
      else
        loneType
          localizer
          tipe
          expected
          ( D.fillSep
              [ "The",
                direction,
                "side",
                "of",
                "(//)",
                "must",
                "be",
                "an",
                D.dullyellow "Int" <> ",",
                "but",
                "instead",
                "I",
                "am",
                "seeing:"
              ]
          )
          []
  )

-- BAD BOOLS

badBool :: L.Localizer -> D.Doc -> D.Doc -> T.Type -> T.Type -> (D.Doc, D.Doc)
badBool localizer op direction tipe expected =
  ( D.reflow $
      "I am struggling with this boolean operation:",
    loneType
      localizer
      tipe
      expected
      ( D.fillSep
          [ "Both",
            "sides",
            "of",
            "(" <> op <> ")",
            "must",
            "be",
            D.dullyellow "Bool",
            "values,",
            "but",
            "the",
            direction,
            "side",
            "is:"
          ]
      )
      []
  )

-- BAD COMPARISON

badCompLeft :: L.Localizer -> Category -> String -> String -> T.Type -> T.Type -> (D.Doc, D.Doc)
badCompLeft localizer category op direction tipe expected =
  ( D.reflow $
      "I cannot do a comparison with this value:",
    loneType
      localizer
      tipe
      expected
      (D.reflow (addCategory ("The " <> direction <> " side of (" <> op <> ") is") category))
      [ D.fillSep
          [ "But",
            "(" <> D.fromChars op <> ")",
            "only",
            "works",
            "on",
            D.dullyellow "Int" <> ",",
            D.dullyellow "Float" <> ",",
            D.dullyellow "Char" <> ",",
            "and",
            D.dullyellow "String",
            "values.",
            "It",
            "can",
            "work",
            "on",
            "arrays",
            "of",
            "comparable",
            "values",
            "as",
            "well,",
            "but",
            "it",
            "is",
            "usually",
            "better",
            "to",
            "find",
            "a",
            "different",
            "path."
          ]
      ]
  )

badCompRight :: L.Localizer -> String -> T.Type -> T.Type -> RightDocs
badCompRight localizer op tipe expected =
  EmphBoth
    ( D.reflow $
        "I need both sides of (" <> op <> ") to be the same type:",
      typeComparison
        localizer
        expected
        tipe
        ("The left side of (" <> op <> ") is:")
        "But the right side is:"
        [ D.reflow $
            "I cannot compare different types though! Which side of (" <> op <> ") is the problem?"
        ]
    )

-- BAD EQUALITY

badEquality :: L.Localizer -> String -> T.Type -> T.Type -> RightDocs
badEquality localizer op tipe expected =
  EmphBoth
    ( D.reflow $
        "I need both sides of (" <> op <> ") to be the same type:",
      typeComparison
        localizer
        expected
        tipe
        ("The left side of (" <> op <> ") is:")
        "But the right side is:"
        [ if isFloat tipe || isFloat expected
            then
              D.toSimpleNote $
                "Equality on floats is not 100% reliable due to the design of IEEE 754. I\
                \ recommend a check like (abs (x - y) < 0.0001) instead."
            else D.reflow "Different types can never be equal though! Which side is messed up?"
        ]
    )

-- ANNOTATIONS TOO GENERAL

toTooGeneralReport :: Code.Source -> A.Region -> Name.Name -> Name.Name -> Report.Report
toTooGeneralReport source region name variable =
  Report.Report "ANNOTATION TOO GENERAL" region [] $
    Code.toSnippet
      source
      region
      Nothing
      ( D.reflow $
          "The type annotation for `" <> Name.toChars name <> "` says it works for any type `"
            <> Name.toChars variable
            <> "`:",
        D.stack
          [ D.reflow $
              "But its definition uses something from outside the `let` whose type is\
              \ not general: it is one type for the whole of the enclosing definition, so\
              \ `" <> Name.toChars name <> "` can only ever be that one type.",
            D.toSimpleNote $
              "A type variable in an annotation inside a `let` is a new one: it is not the\
              \ same as a variable of the same name in the enclosing annotation, so it\
              \ cannot stand for a type that definition already fixed. Remove this\
              \ annotation and I will work the type out, or write the type itself if it\
              \ is a concrete one."
          ]
      )

-- INFINITE TYPES

toInfiniteReport :: Code.Source -> L.Localizer -> A.Region -> Name.Name -> T.Type -> Report.Report
toInfiniteReport source localizer region name overallType =
  Report.Report "INFINITE TYPE" region [] $
    Code.toSnippet
      source
      region
      Nothing
      ( D.reflow $
          "I am inferring a weird self-referential type for " <> Name.toChars name <> ":",
        D.stack
          [ D.reflow $
              "Here is my best effort at writing down the type. You will see ∞ for\
              \ parts of the type that repeat something already printed out infinitely.",
            D.indent 4 (D.dullyellow (T.toDoc localizer RT.None overallType)),
            D.reflowLink
              "Staring at this type is usually not so helpful, so I recommend reading the hints at"
              "infinite-type"
              "to get unstuck!"
          ]
      )

-- NOMINAL ALIASES

-- | What the reporter knows of nominal aliases, refined record aliases
-- (geng-lang @m4-refine-t1.md@ Dnene68): each one the module can see, by
-- its home and name, with its invariant as written (nothing for one refined
-- only on its fields' elements), and the module's own top-level
-- definitions, any of which can say in its type that it answers one.
data Nominals = Nominals
  { _nominalInvariants :: Map.Map (ModuleName.Canonical, Name.Name) (Maybe String),
    _nominalOwn :: Map.Map Name.Name ()
  }

-- | A nominal alias wanted where a record of its shape was given, or given
-- where a record of its shape was wanted.
data NominalMismatch = NominalMismatch
  { _nmAlias :: (ModuleName.Canonical, Name.Name),
    -- | The other side: the record, or another alias of the shape.
    _nmOther :: T.Type,
    -- | The alias is what was wanted.
    _nmWanted :: Bool
  }

wantedType :: Expected T.Type -> T.Type
wantedType expected =
  case expected of
    NoExpectation t -> t
    FromContext _ _ t -> t
    FromAnnotation _ _ _ t -> t

-- | Where two types differ only in a nominal alias, the first such place,
-- walking both at once.
nominalMismatch :: Nominals -> T.Type -> T.Type -> Maybe NominalMismatch
nominalMismatch nominals actual expected =
  let nominal t =
        case t of
          T.Alias home name _ _ | Map.member (home, name) (_nominalInvariants nominals) -> Just (home, name)
          T.Alias _ _ _ real -> nominal real
          _ -> Nothing
      plain t =
        case t of
          T.Alias home name _ real | not (Map.member (home, name) (_nominalInvariants nominals)) -> plain real
          _ -> t
      body t =
        case t of
          T.Alias _ _ _ real -> body real
          _ -> t
      a = nominal actual
      e = nominal expected
   in if a /= e && sameShape nominals (body actual) (body expected)
        then case (e, a) of
          (Just alias, _) -> Just (NominalMismatch alias actual True)
          (Nothing, Just alias) -> Just (NominalMismatch alias expected False)
          _ -> Nothing
        else case (plain actual, plain expected) of
          (T.Lambda a1 b1 cs1, T.Lambda a2 b2 cs2) ->
            firstJust (zipWith (nominalMismatch nominals) (a1 : b1 : cs1) (a2 : b2 : cs2))
          (T.Type h1 n1 args1, T.Type h2 n2 args2)
            | h1 == h2 && n1 == n2 -> firstJust (zipWith (nominalMismatch nominals) args1 args2)
          (T.Record fields1 _, T.Record fields2 _) ->
            firstJust (Map.elems (Map.intersectionWith (nominalMismatch nominals) fields1 fields2))
          _ ->
            Nothing

firstJust :: [Maybe a] -> Maybe a
firstJust found =
  case [x | Just x <- found] of
    x : _ -> Just x
    [] -> Nothing

-- | Two types alike field for field, a nominal alias in either only alike
-- the same alias.
sameShape :: Nominals -> T.Type -> T.Type -> Bool
sameShape nominals a b =
  case (a, b) of
    (T.Alias h1 n1 _ r1, T.Alias h2 n2 _ r2)
      | h1 == h2 && n1 == n2 -> True
      | isNominal h1 n1 || isNominal h2 n2 -> False
      | otherwise -> sameShape nominals r1 r2
    (T.Alias h n _ r, _) -> not (isNominal h n) && sameShape nominals r b
    (_, T.Alias h n _ r) -> not (isNominal h n) && sameShape nominals a r
    (T.Record f1 e1, T.Record f2 e2) ->
      Map.keys f1 == Map.keys f2
        && and (Map.elems (Map.intersectionWith (sameShape nominals) f1 f2))
        && sameExtension e1 e2
    (T.Type h1 n1 args1, T.Type h2 n2 args2) ->
      h1 == h2 && n1 == n2 && length args1 == length args2 && and (zipWith (sameShape nominals) args1 args2)
    (T.Lambda a1 b1 cs1, T.Lambda a2 b2 cs2) ->
      length cs1 == length cs2 && and (zipWith (sameShape nominals) (a1 : b1 : cs1) (a2 : b2 : cs2))
    (T.FlexVar x, T.FlexVar y) -> x == y
    (T.RigidVar x, T.RigidVar y) -> x == y
    (T.FlexSuper _ x, T.FlexSuper _ y) -> x == y
    (T.RigidSuper _ x, T.RigidSuper _ y) -> x == y
    _ -> False
  where
    isNominal h n = Map.member (h, n) (_nominalInvariants nominals)
    sameExtension e1 e2 =
      case (e1, e2) of
        (T.Closed, T.Closed) -> True
        (T.FlexOpen x, T.FlexOpen y) -> x == y
        (T.RigidOpen x, T.RigidOpen y) -> x == y
        _ -> False

-- | @REFINED TYPE NEEDED@: what was wanted, what was given and where it came from,
-- the alias's invariant, and how to give one.
toNominalReport :: Code.Source -> L.Localizer -> Nominals -> A.Region -> Category -> Expected T.Type -> NominalMismatch -> Report.Report
toNominalReport source localizer nominals exprRegion category expected (NominalMismatch (home, name) other wanted) =
  let alias = Name.toChars name
      quoted = "`" <> alias <> "`"
      title =
        if wanted
          then "REFINED TYPE NEEDED"
          else "RECORD NEEDED"
      (region, highlight) =
        case expected of
          FromContext r _ _ -> (r, Just exprRegion)
          _ -> (exprRegion, Nothing)
      otherDoc = D.indent 4 (D.dullyellow (T.toDoc localizer RT.None other))
      intro =
        case (expected, wanted) of
          (FromContext _ (CallArg (FuncName f) _) _, True) ->
            "`" <> Name.toChars f <> "` needs " <> article' <> quoted <> ", but this argument is a record of the same shape:"
          (FromAnnotation f _ _ _, True) ->
            "The type of `" <> Name.toChars f <> "` says this is " <> article' <> quoted <> ", but it is a record of the same shape:"
          (_, True) ->
            "This is used as " <> article' <> quoted <> ", but it is a record of the same shape:"
          (FromContext _ (CallArg (FuncName f) _) _, False) ->
            "`" <> Name.toChars f <> "` needs a record, but this argument is " <> article' <> quoted <> ":"
          (_, False) ->
            "This is used as a record, but it is " <> article' <> quoted <> ":"
      article' :: String
      article' = if take 1 (map Char.toLower alias) `elem` ["a", "e", "i", "o", "u"] then "an " else "a "
      origin =
        case category of
          CallResult (FuncName f) -> Just ("`" <> Name.toChars f <> "` answers")
          Local x -> Just ("`" <> shownLocal x <> "` is")
          Foreign x -> Just ("`" <> Name.toChars x <> "` is")
          _ -> Nothing
      fields =
        case T.iteratedDealias other of
          T.Record fs _ -> Map.keys fs
          _ -> []
      built var =
        "{ " <> List.intercalate ", " [Name.toChars f <> " = " <> var <> "." <> Name.toChars f | f <- fields] <> " }"
      keeps =
        case Map.findWithDefault Nothing (home, name) (_nominalInvariants nominals) of
          Just invariant ->
            [ D.reflow (capital article' <> quoted <> " is more than its shape: every one must keep"),
              D.indent 4 (D.dullyellow (D.fromChars invariant)),
              D.reflow ("and a record becomes " <> article' <> quoted <> " only where it is built as one, so that this can be checked there.")
            ]
          Nothing ->
            [ D.reflow (capital article' <> quoted <> " is more than its shape: what its fields' elements must be holds of every one, and a record becomes " <> article' <> quoted <> " only where it is built as one, so that this can be checked there.")
            ]
      hint =
        case category of
          CallResult (FuncName f)
            | Map.member f (_nominalOwn nominals) ->
                [ D.reflow ("Hint: If `" <> Name.toChars f <> "` makes " <> article' <> quoted <> ", say so in its type, so that it answers " <> article' <> quoted <> " and its record is checked where it is built, inside `" <> Name.toChars f <> "`.")
                ]
          Local x
            | not (null fields) ->
                [ D.reflow ("Hint: Build " <> article' <> quoted <> " from it, and the check happens where you build it:"),
                  D.indent 4 (D.dullyellow (D.fromChars (built (shownLocal x))))
                ]
          _
            | not (null fields) ->
                [ D.reflow ("Hint: Build " <> article' <> quoted <> " from it, and the check happens where you build it:"),
                  D.indent 4 (D.dullyellow (D.fromChars (built "r"))),
                  D.reflow $
                    case category of
                      CallResult (FuncName f) -> "where `r` is what `" <> Name.toChars f <> "` answers."
                      _ -> "where `r` is the record."
                ]
          _ ->
            []
      details =
        if wanted
          then
            maybe [] (\o -> [D.reflow (o <> ":"), otherDoc]) origin
              ++ keeps
              ++ hint
          else
            [ D.reflow (quoted <> " is a type of its own, and is not a record of its shape: take what you need from its fields, " <> built "s" <> " with `s` the " <> quoted <> ".")
            ]
      capital word =
        case word of
          c : rest -> Char.toUpper c : rest
          [] -> []
   in Report.Report title exprRegion [] $
        Code.toSnippet source region highlight (D.reflow intro, D.stack details)
