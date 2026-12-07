{-# LANGUAGE OverloadedStrings #-}

module Reporting.Error.Canonicalize
  ( Error (..),
    BadArityContext (..),
    DuplicatePatternContext (..),
    PossibleNames (..),
    RefinementPlace (..),
    MeasureRule (..),
    ExponentProblem (..),
    TakenPlace (..),
    VarKind (..),
    toReport,
  )
where

import AST.Canonical qualified as Can
import AST.Source qualified as Src
import Core.AST qualified as Core
import Core.Extern qualified as Extern
import Core.Pretty qualified as Pretty
import Data.ByteString.Builder qualified as B
import Data.ByteString.Lazy.Char8 qualified as LChar8
import Data.Char qualified as Char
import Data.Index qualified as Index
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Name qualified as Name
import Data.OneOrMore qualified as OneOrMore
import Data.Set qualified as Set
import Gren.ModuleName qualified as ModuleName
import Reporting.Annotation qualified as A
import Reporting.Doc (Doc, (<+>))
import Reporting.Doc qualified as D
import Reporting.Render.Code qualified as Code
import Reporting.Render.Type qualified as RT
import Reporting.Render.Type.Localizer qualified as L
import Reporting.Report qualified as Report
import Reporting.Suggest qualified as Suggest

-- CANONICALIZATION ERRORS

data Error
  = AnnotationTooShort A.Region Name.Name Index.ZeroBased Int
  | AmbiguousVar A.Region (Maybe Name.Name) Name.Name ModuleName.Canonical (OneOrMore.OneOrMore ModuleName.Canonical)
  | AmbiguousType A.Region (Maybe Name.Name) Name.Name ModuleName.Canonical (OneOrMore.OneOrMore ModuleName.Canonical)
  | AmbiguousVariant A.Region (Maybe Name.Name) Name.Name ModuleName.Canonical (OneOrMore.OneOrMore ModuleName.Canonical)
  | AmbiguousBinop A.Region Name.Name ModuleName.Canonical (OneOrMore.OneOrMore ModuleName.Canonical)
  | AmbiguousClass A.Region (Maybe Name.Name) Name.Name ModuleName.Canonical (OneOrMore.OneOrMore ModuleName.Canonical)
  | BadArity A.Region BadArityContext Name.Name Int Int
  | ClassDeclThirdParty A.Region Name.Name
  | ClassMethodWithoutParam A.Region Name.Name Name.Name Name.Name
  | ConstraintDuplicate A.Region Name.Name Name.Name
  | RefinementMisplaced A.Region Bool RefinementPlace
  | RefinedAliasMisplaced A.Region Name.Name RefinementPlace
  | FieldRefinementMisplaced A.Region RefinementPlace
  | FieldRefinementExtensible A.Region
  | FieldRefinementUnknown A.Region Name.Name [Name.Name]
  | TakenMisplaced A.Region TakenPlace
  | RefinementNameUnknown A.Region Name.Name [Name.Name]
  | RefinementNameOutOfScope A.Region Name.Name Bool
  | RefinementElementOutOfScope A.Region Name.Name
  | RefinementNameDuplicate Name.Name A.Region A.Region
  | RefinementNameShadows Name.Name A.Region A.Region
  | RefinementNameUnused A.Region Name.Name
  | RefinementNameNotInt A.Region Name.Name
  | RefinementNotMeasure A.Region Name.Name Name.Name
  | RefinementBigIntFunction A.Region Name.Name Name.Name
  | -- | A container's @member@ in a predicate not given a name and the
    -- container's name (geng-lang @m4-refine-wrap.md@ §WR47).
    RefinementMemberArguments A.Region Name.Name Name.Name
  | RefinementNoSuchField A.Region Name.Name Name.Name [Name.Name]
  | RefinementNotCore A.Region Name.Name
  | RefinementNonlinear A.Region
  | -- | A @^@ in a predicate the checker cannot read (geng-lang
    -- @m4-refine-wrap.md@ §WR37, §WR38): the operand at fault, and why.
    RefinementExponent A.Region ExponentProblem
  | RefinementComparesConditions A.Region
  | -- | A @\@measure@ that breaks one of its rules (geng-lang
    -- @m4-refine-t1.md@ TO14): where, the measure's name, and the rule.
    MeasureBroken A.Region Name.Name MeasureRule
  | -- | A @\@candidate@ whose annotation refines nothing, one the module
    -- exposes, and a use of one (geng-lang @m4-refine-wrap.md@ §WR11).
    CandidateAsksNothing A.Region Name.Name
  | CandidateExposed A.Region Name.Name
  | CandidateUsed A.Region Name.Name
  | ConstraintNotAClass A.Region Name.Name
  | ConstraintVarUnbound A.Region Name.Name Name.Name
  | -- | A constraint on a variable the type uses only as a record's extension
    -- (the review of 2026-11-21, T6).
    ConstraintOnRow A.Region Name.Name Name.Name
  | DeriveComponentIsFunction A.Region Name.Name Int [Name.Name]
  | DeriveMethodMissing A.Region Name.Name Name.Name
  | DeriveMethodShape A.Region Name.Name Name.Name
  | DeriveNotStructural A.Region Name.Name Name.Name
  | DeriveOnTransparent A.Region Name.Name Name.Name Bool
  | DeriveTwice A.Region Name.Name Name.Name
  | InstanceDeclThirdParty A.Region Name.Name
  | InstanceHeadNotApplied A.Region
  | InstanceHeadNotType A.Region Name.Name
  | InstanceHeadIsAlias A.Region Name.Name Name.Name
  | InstanceHeadArgumentNotVariable A.Region Name.Name Name.Name
  | InstanceHeadRepeatsVariable A.Region Name.Name Name.Name Name.Name
  | InstanceDuplicate A.Region Name.Name Name.Name
  | InstanceForClosedClass A.Region Name.Name
  | ClosedClassMissingInstance A.Region Name.Name Name.Name
  | InstanceMethodUnknown A.Region Name.Name Name.Name [Name.Name]
  | InstanceMethodMissing A.Region Name.Name Name.Name [Name.Name]
  | Binop A.Region Name.Name Name.Name
  | CustomTypeTooManyParams A.Region Name.Name Int
  | DuplicateDecl Name.Name A.Region A.Region
  | DuplicateType Name.Name A.Region A.Region
  | DuplicateCtor Name.Name A.Region A.Region
  | DuplicateBinop Name.Name A.Region A.Region
  | DuplicateField Name.Name A.Region A.Region
  | DuplicateAliasArg Name.Name Name.Name A.Region A.Region
  | DuplicateUnionArg Name.Name Name.Name A.Region A.Region
  | DuplicatePattern DuplicatePatternContext Name.Name A.Region A.Region
  | ExportDuplicate Name.Name A.Region A.Region
  | ExportNotFound A.Region VarKind Name.Name [Name.Name]
  | ExportOpenAlias A.Region Name.Name
  | ExportOpenClass A.Region Name.Name
  | ExportMethodByName A.Region Name.Name Name.Name
  | ImportCtorByName A.Region Name.Name Name.Name
  | ImportNotFound A.Region Name.Name [ModuleName.Canonical]
  | ImportOpenAlias A.Region Name.Name
  | ImportOpenClass A.Region Name.Name
  | ImportMethodByName A.Region Name.Name Name.Name
  | ImportExposingNotFound A.Region ModuleName.Canonical Name.Name [Name.Name]
  | -- | A written @import X exposing (..)@, with its alias and the names the
    -- module uses from it unqualified (geng-lang @releasing.md@ Dnene121).
    ImportExposesEverything A.Region Name.Name (Maybe Name.Name) [String]
  | -- | A written @module X exposing (..)@, with everything it declares.
    ModuleExposesEverything A.Region Name.Name [String]
  | NotFoundVar A.Region (Maybe Name.Name) Name.Name PossibleNames
  | NotFoundClass A.Region (Maybe Name.Name) Name.Name PossibleNames
  | NotFoundType A.Region (Maybe Name.Name) Name.Name PossibleNames
  | NotFoundVariant A.Region (Maybe Name.Name) Name.Name PossibleNames
  | NotFoundBinop A.Region Name.Name (Set.Set Name.Name)
  | -- | @meant@'s reason is a constructor that takes arguments (geng-lang
    -- @m4-refine-t1.md@ TO23).
    MeantReasonTakesArguments A.Region Name.Name Int
  | PrimOutsideCore A.Region Name.Name
  | InlineOutsideCore A.Region Name.Name
  | PrimUnknown A.Region Name.Name
  | PrimHasNoTypeYet A.Region Name.Name
  | ExternUnknownLanguage A.Region Name.Name
  | ExternNames A.Region Name.Name Int Int
  | ExternDuplicateLanguage A.Region Name.Name A.Region
  | ExternMixedPurity A.Region Name.Name
  | ExternNotTask A.Region Name.Name Can.Type
  | ExternJsModule A.Region String
  | ExternJsFunction A.Region String
  | ExternErlangModule A.Region String
  | ExternErlangVariable A.Region Name.Name Name.Name
  | ExternErlangFunction A.Region String
  | ExternCName A.Region String
  | ExternDoesNotCross A.Region Name.Name Extern.Problem
  | ExternNotCompiledYet A.Region Name.Name
  | RecursiveAlias A.Region Name.Name [Name.Name] Src.Type [Name.Name]
  | RecursiveDecl A.Region Name.Name [Name.Name]
  | RecursiveLet (A.Located Name.Name) [Name.Name]
  | Shadowing Name.Name A.Region A.Region
  | TypeVarsUnboundInUnion A.Region Name.Name [Name.Name] (Name.Name, A.Region) [(Name.Name, A.Region)]
  | TypeVarsMessedUpInAlias A.Region Name.Name [Name.Name] [(Name.Name, A.Region)] [(Name.Name, A.Region)]

-- | Where a named or refined type was written that is not a value's
-- signature (geng-lang @m4-refine.md@ §RF17).
data RefinementPlace
  = InAlias
  | InConstructor
  | InMethod
  | InInstance
  | InAnnotation
  | InExtern
  | InTypeArgument
  | InRecordField

-- | Where @taken@ was written that is not an argument of a signature's own
-- arrows (geng-lang @m4-own.md@ D943).
-- | The rule a @\@measure@ breaks (geng-lang @m4-refine-t1.md@ TO14).
data MeasureRule
  = MeasureArgument
  | MeasureNotOwnType
  | MeasureAnswer
  | MeasureTerm
  | MeasureRecursion
  deriving (Show)

-- | Why a predicate's @^@ does not fold (geng-lang @m4-refine-wrap.md@
-- §WR37).
data ExponentProblem
  = ExponentBaseNotLiteral
  | ExponentBaseBelowTwo
  | ExponentNegative
  | ExponentTooLarge
  deriving (Show)

data TakenPlace
  = TakenOnResult
  | TakenInCallback
  | TakenInAlias
  | TakenOnElement

data BadArityContext
  = TypeArity
  | PatternArity

data DuplicatePatternContext
  = DPLambdaArgs
  | DPFuncArgs Name.Name
  | DPCaseBranch
  | DPLetBinding
  | DPDestruct

data PossibleNames = PossibleNames
  { _locals :: Set.Set Name.Name,
    _quals :: Map.Map Name.Name (Set.Set Name.Name)
  }

-- KIND

data VarKind
  = BadOp
  | BadVar
  | BadPattern
  | BadType

toKindInfo :: VarKind -> Name.Name -> (Doc, Doc, Doc)
toKindInfo kind name =
  case kind of
    BadOp ->
      ("an", "operator", "(" <> D.fromName name <> ")")
    BadVar ->
      ("a", "value", "`" <> D.fromName name <> "`")
    BadPattern ->
      ("a", "pattern", "`" <> D.fromName name <> "`")
    BadType ->
      ("a", "type", "`" <> D.fromName name <> "`")

-- TO REPORT

toReport :: Code.Source -> Error -> Report.Report
toReport source err =
  case err of
    AnnotationTooShort region name index leftovers ->
      let numTypeArgs = Index.toMachine index
          numDefArgs = numTypeArgs + leftovers
       in Report.Report "BAD TYPE ANNOTATION" region [] $
            Code.toSnippet
              source
              region
              Nothing
              ( D.reflow $
                  "The type annotation for `"
                    <> Name.toChars name
                    <> "` says it can accept "
                    <> D.args numTypeArgs
                    <> ", but the definition says it has "
                    <> D.args numDefArgs
                    <> ":",
                D.reflow $
                  "Is the type annotation missing something? Should some argument"
                    <> (if leftovers == 1 then "" else "s")
                    <> " be deleted? Maybe some parentheses are missing?"
              )
    AmbiguousVar region maybePrefix name h hs ->
      ambiguousName source region maybePrefix name h hs "variable"
    AmbiguousType region maybePrefix name h hs ->
      ambiguousName source region maybePrefix name h hs "type"
    AmbiguousVariant region maybePrefix name h hs ->
      ambiguousName source region maybePrefix name h hs "variant"
    AmbiguousClass region maybePrefix name h hs ->
      ambiguousName source region maybePrefix name h hs "class"
    AmbiguousBinop region name h hs ->
      ambiguousName source region Nothing name h hs "operator"
    BadArity region badArityContext name expected actual ->
      let thing =
            case badArityContext of
              TypeArity -> "type"
              PatternArity -> "variant"
       in if actual < expected
            then
              Report.Report "TOO FEW ARGS" region [] $
                Code.toSnippet
                  source
                  region
                  Nothing
                  ( D.reflow $
                      "The `"
                        <> Name.toChars name
                        <> "` "
                        <> thing
                        <> " needs "
                        <> D.args expected
                        <> ", but I see "
                        <> show actual
                        <> " instead:",
                    D.reflow $
                      "What is missing? Are some parentheses misplaced?"
                  )
            else
              Report.Report "TOO MANY ARGS" region [] $
                Code.toSnippet
                  source
                  region
                  Nothing
                  ( D.reflow $
                      "The `"
                        <> Name.toChars name
                        <> "` "
                        <> thing
                        <> " needs "
                        <> D.args expected
                        <> ", but I see "
                        <> show actual
                        <> " instead:",
                    if actual - expected == 1
                      then "Which is the extra one? Maybe some parentheses are missing?"
                      else "Which are the extra ones? Maybe some parentheses are missing?"
                  )
    Binop region op1 op2 ->
      Report.Report "INFIX PROBLEM" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "You cannot mix (" <> Name.toChars op1 <> ") and (" <> Name.toChars op2 <> ") without parentheses.",
            D.reflow
              "I do not know how to group these expressions. Add parentheses for me!"
          )
    CustomTypeTooManyParams region name actual ->
      Report.Report "TOO MANY PARAMETERS" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "The `"
                <> Name.toChars name
                <> "` "
                <> " variant can have at most 1 parameter, but I see "
                <> show actual
                <> ".",
            D.reflow $
              "Reduce the number of parameters to 1 or 0. You can always use a record to attach\
              \ multiple pieces of information."
          )
    DuplicateDecl name r1 r2 ->
      nameClash source r1 r2 $
        "This file has multiple `" <> Name.toChars name <> "` declarations."
    DuplicateType name r1 r2 ->
      nameClash source r1 r2 $
        "This file defines multiple `" <> Name.toChars name <> "` types."
    DuplicateCtor name r1 r2 ->
      nameClash source r1 r2 $
        "This file defines multiple `" <> Name.toChars name <> "` type constructors."
    DuplicateBinop name r1 r2 ->
      nameClash source r1 r2 $
        "This file defines multiple (" <> Name.toChars name <> ") operators."
    DuplicateField name r1 r2 ->
      nameClash source r1 r2 $
        "This record has multiple `" <> Name.toChars name <> "` fields."
    DuplicateAliasArg typeName name r1 r2 ->
      nameClash source r1 r2 $
        "The `" <> Name.toChars typeName <> "` type alias has multiple `" <> Name.toChars name <> "` type variables."
    DuplicateUnionArg typeName name r1 r2 ->
      nameClash source r1 r2 $
        "The `" <> Name.toChars typeName <> "` type has multiple `" <> Name.toChars name <> "` type variables."
    DuplicatePattern context name r1 r2 ->
      nameClash source r1 r2 $
        case context of
          DPLambdaArgs ->
            "This anonymous function has multiple `" <> Name.toChars name <> "` arguments."
          DPFuncArgs funcName ->
            "The `" <> Name.toChars funcName <> "` function has multiple `" <> Name.toChars name <> "` arguments."
          DPCaseBranch ->
            "This `when` pattern has multiple `" <> Name.toChars name <> "` variables."
          DPLetBinding ->
            "This `let` expression defines `" <> Name.toChars name <> "` more than once!"
          DPDestruct ->
            "This pattern contains multiple `" <> Name.toChars name <> "` variables."
    ExportDuplicate name r1 r2 ->
      let messageThatEndsWithPunctuation =
            "You are trying to expose `" <> Name.toChars name <> "` multiple times!"
       in Report.Report "REDUNDANT EXPORT" r2 [] $
            Code.toPair
              source
              r1
              r2
              ( D.reflow messageThatEndsWithPunctuation,
                "Remove one of them and you should be all set!"
              )
              ( D.reflow (messageThatEndsWithPunctuation <> " Once here:"),
                "And again right here:",
                "Remove one of them and you should be all set!"
              )
    ExportNotFound region kind rawName possibleNames ->
      let suggestions =
            map Name.toChars $
              take 4 $
                Suggest.sort (Name.toChars rawName) Name.toChars possibleNames
       in Report.Report "UNKNOWN EXPORT" region suggestions $
            let (a, thing, name) = toKindInfo kind rawName
             in D.stack
                  [ D.fillSep
                      [ "You",
                        "are",
                        "trying",
                        "to",
                        "expose",
                        a,
                        thing,
                        "named",
                        name,
                        "but",
                        "I",
                        "cannot",
                        "find",
                        "its",
                        "definition."
                      ],
                    case map D.fromChars suggestions of
                      [] ->
                        D.reflow $
                          "I do not see any super similar names in this file. Is the definition missing?"
                      [alt] ->
                        D.fillSep ["Maybe", "you", "want", D.dullyellow alt, "instead?"]
                      alts ->
                        D.stack
                          [ "These names seem close though:",
                            D.indent 4 $ D.vcat $ map D.dullyellow alts
                          ]
                  ]
    ClassDeclThirdParty region name ->
      Report.Report "CLASS DECLARATION NOT ALLOWED HERE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "The `"
                ++ Name.toChars name
                ++ "` class is declared in a package that is not allowed to declare one:",
            D.reflow $
              "Only the packages the toolchain ships may declare classes and instances for\
              \ now. The restriction is on who writes the declaration, not on what it says,\
              \ and it lifts when user-defined classes open up."
          )
    ClassMethodWithoutParam region className param methodName ->
      Report.Report "BAD CLASS METHOD" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "The type of `"
                ++ Name.toChars methodName
                ++ "` does not mention `"
                ++ Name.toChars param
                ++ "`, which is what the `"
                ++ Name.toChars className
                ++ "` class is about:",
            D.reflow $
              "A method is picked by what its class parameter turns out to be, so a method\
              \ whose type never mentions the parameter can never be called: there would be\
              \ nothing at the call to say which instance is meant."
          )
    RefinementMisplaced region refined place ->
      Report.Report "MISPLACED REFINEMENT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              (if refined then "This type is refined" else "This type is named")
                ++ ", and "
                ++ placeText place
                ++ ":",
            D.reflow $
              "A name or a refinement goes on an argument or the result of a value's signature, top-level or in a `let`, "
                ++ placeHint place
          )
    RefinedAliasMisplaced region name place ->
      Report.Report "MISPLACED REFINEMENT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`" ++ Name.toChars name ++ "` is a refined type alias, and " ++ placeText place ++ ":",
            D.reflow $
              "A refined alias goes where a signature names a value, an argument or the result of a value's signature, top-level or in a `let`, or a field of a record there or of a type alias's record, as the whole argument of a variant, or as the element of an `Array`, an `Array.Builder` or a `Set`, the payload of a `Maybe` or a `Result`'s `Ok`, or the key or value of a `Dict` there, since its predicate is about that value (D869, Dnene14, Dnene17, Dnene21, Dgmk25, Dgmk29, Dgmk35)."
          )
    FieldRefinementMisplaced region place ->
      Report.Report "MISPLACED REFINEMENT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This record has a refinement on a field, and " ++ placeText place ++ ":",
            D.reflow $
              "A record with refined fields goes where a refined alias may go: a type alias's body or a field of its record, an argument or the result of a value's signature, top-level or in a `let`, or the whole argument of a variant, since its predicate is about that value (D869, Dnene15, Dnene17, Dnene21)."
          )
    FieldRefinementExtensible region ->
      Report.Report "MISPLACED REFINEMENT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow "This extensible record has a refinement on a field:",
            D.reflow
              "A refined field goes in a closed record, `{ items : Array Int, index : Int where index < Array.length items }`; an extensible one waits until programs show it is wanted (Dnene15)."
          )
    FieldRefinementUnknown region name fields ->
      Report.Report "UNKNOWN NAME IN REFINEMENT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This field's refinement reads `" ++ Name.toChars name ++ "`, which is not a field of its record:",
            D.reflow $
              "A field's predicate names the record's fields, "
                ++ commaList (map (\f -> "`" ++ Name.toChars f ++ "`") fields)
                ++ ", and measures of them; one that reads an argument goes on the whole record, `(r : { ... } where r.index < n)` (Dnene15)."
          )
    TakenMisplaced region place ->
      Report.Report "MISPLACED TAKEN" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              case place of
                TakenOnResult -> "This signature says its result is `taken`:"
                TakenInCallback -> "This signature says a callback's argument is `taken`:"
                TakenInAlias -> "This type alias says its value is `taken`:"
                TakenOnElement -> "This signature says an element, a `Maybe`'s payload, a `Result`'s `Ok` or a `Dict`'s key or value is `taken`:",
            D.reflow $
              "`taken` says that a function takes the value of one of its arguments, so that its caller cannot use it after the call. It goes on an argument of a value's signature, top-level or in a `let`, and nowhere else. "
                ++ case place of
                  TakenOnResult -> "A function's result is its own to give."
                  TakenInCallback -> "What a callback does with its arguments is worked out from the function that calls it, and never written."
                  TakenInAlias -> "Write it on the argument that has this type."
                  TakenOnElement -> "An element is taken with what holds it, a payload with its `Maybe` and a key or value with its `Dict`, so write it on the argument that holds it."
          )
    RefinementNameUnknown region name seen ->
      Report.Report "UNKNOWN NAME IN REFINEMENT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This refinement reads `" ++ Name.toChars name ++ "`, which is not an argument of its signature or of one around it:",
            D.reflow $
              "A refinement names only the arguments of the signature it is in, and of the signatures around a `let`, never a value in scope. "
                ++ case seen of
                  [] -> "This one can see no names."
                  _ -> "It can see " ++ commaList (map (\n -> "`" ++ Name.toChars n ++ "`") seen) ++ "."
          )
    RefinementNameOutOfScope region name isResult ->
      Report.Report "NAME OUT OF REACH" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This refinement reads `" ++ Name.toChars name ++ "`, which it cannot see:",
            D.reflow $
              if isResult
                then "`" ++ Name.toChars name ++ "` names a result, and only that result's own refinement may read it: the arguments are what a call is checked against, before there is a result."
                else "`" ++ Name.toChars name ++ "` names an argument of a callback, and only the callback's own refinements may read it: it has a value only when the callback is called."
          )
    RefinementElementOutOfScope region name ->
      Report.Report "NAME OUT OF REACH" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This refinement reads `" ++ Name.toChars name ++ "`, which it cannot see:",
            D.reflow $
              "`" ++ Name.toChars name ++ "` names an element, a `Maybe`'s payload, a `Result`'s `Ok` or a `Dict`'s key or value, and only its own refinement may read it: it stands for each in turn, or for a payload that may not be there, not for one value."
          )
    RefinementNameDuplicate name r1 r2 ->
      nameClash source r1 r2 $
        "This signature names `" <> Name.toChars name <> "` more than once."
    RefinementNameShadows name outer inner ->
      nameClash source outer inner $
        "This signature names `" <> Name.toChars name <> "`, and so does a signature around it."
    RefinementNameUnused region name ->
      Report.Report "UNUSED NAME" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This signature names `" ++ Name.toChars name ++ "`, and no refinement reads it:",
            D.reflow $
              "A name is there for a refinement to read. One nothing reads would look as if it meant something, so write the type without it, or refine it."
          )
    RefinementNameNotInt region name ->
      Report.Report "REFINEMENT READS A NON-INTEGER" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This refinement reads `" ++ Name.toChars name ++ "` directly, and it is not an integer or a `Bool`:",
            D.reflow $
              "A refinement's arithmetic and comparisons are on integers, `Int` or one of `Int8`, `UInt8`, `Int16`, `UInt16`, `UInt32`, `Int64`, `UInt64` and `BigInt`, and a `Bool` is a condition. An argument of any other type is read through a measure, `Array.length`, `Bytes.length`, `String.count`, `Dict.count` or `Set.count`."
          )
    RefinementNotMeasure region prefix name ->
      Report.Report "NOT A MEASURE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This refinement calls `" ++ (if Name.toChars prefix == "" then "" else Name.toChars prefix ++ ".") ++ Name.toChars name ++ "`, which is not a measure here:",
            D.reflow $
              "A refinement may apply only a measure, each to a name or a name's field, so that the checker knows what each means: core's `Array.length`, `Array.Builder.length`, `Bytes.length`, `Bytes.Owned.length`, `String.count`, `Dict.count`, `Set.count`, `Maybe.isJust` and `Result.isOk`, or a function declared `@measure`, applied to the type it measures."
          )
    RefinementBigIntFunction region prefix name ->
      Report.Report "NOT A MEASURE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This refinement calls `" ++ Name.toChars prefix ++ "." ++ Name.toChars name ++ "`, which a refinement cannot call:",
            D.stack
              [ D.reflow "A refinement may call the `BigInt` functions the checker reads exactly: `add`, `mul`, `subBy`, `negate`, `abs`, `min`, `max`, `fromInt`, `fromInt64`, `isZero`, `isNegative`, `isEven`, `isOdd`, `fitsSigned`, `fitsUnsigned`, `and`, `or`, `xor`, `complement`, `shiftLeftBy`, `shiftRightBy`, `maskTo` and `toSigned`, each with all its arguments.",
                D.reflow "The divisions answer a `Maybe`, and the counts, `bitLength` and `popCount`, are not a refinement's arithmetic."
              ]
          )
    RefinementMemberArguments region prefix name ->
      Report.Report "NOT A MEASURE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This refinement calls `" ++ Name.toChars prefix ++ "." ++ Name.toChars name ++ "` with something other than two names:",
            D.stack
              [ D.reflow $ "A refinement may say a value is one of a container's, `" ++ Name.toChars prefix ++ "." ++ Name.toChars name ++ " x items`, where `x` and `items` are each a name of the signature or a field of one. The checker reads it as where `x` came from, so it takes no other expression.",
                D.reflow "A callback whose argument says so, `(x : a where Array.member x items) -> b`, is handed only values read out of `items`, and a caller's lambda knows what `items`' elements are known to be."
              ]
          )
    RefinementNoSuchField region record field fields ->
      Report.Report "NO SUCH FIELD IN A REFINEMENT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This refinement reads the field `"
                ++ Name.toChars field
                ++ "` of `"
                ++ Name.toChars record
                ++ "`, "
                ++ (if null fields then "which is not a record:" else "which has no such field:"),
            D.reflow $
              if null fields
                then "A refinement reads a field of a record only, written `" ++ Name.toChars record ++ ".field`."
                else "Its fields are " ++ List.intercalate ", " (map (\f -> "`" ++ Name.toChars f ++ "`") fields) ++ "."
          )
    RefinementNotCore region name ->
      Report.Report "NOT CORE'S IN A REFINEMENT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This refinement uses `" ++ Name.toChars name ++ "`, and it does not name core's:",
            D.reflow $
              "In a refinement, `not`, `modBy`, `divFloor`, `remainderBy`, `True`, `False` and the operators mean what core's Basics defines, since the checker reads them as that. Make sure nothing in this module hides them."
          )
    CandidateAsksNothing region name ->
      Report.Report "CANDIDATE ASKS NOTHING" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`" ++ Name.toChars name ++ "` is declared `@candidate`, and its annotation refines nothing:",
            D.reflow $
              "A candidate asks the checker whether the refinements in its annotation hold, without requiring them. Refine something in it, as in `(ok : Bool where r.size <= 4)`, or take the attribute away."
          )
    CandidateExposed region name ->
      Report.Report "EXPOSED CANDIDATE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`" ++ Name.toChars name ++ "` is declared `@candidate`, and this module exposes it:",
            D.reflow $
              "A candidate's refinements are asked, not proved, so nothing outside this module may call it and rely on them. Take it out of the module's `exposing` list; with `exposing (..)`, list what the module exposes instead."
          )
    CandidateUsed region name ->
      Report.Report "CANDIDATE USED" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This uses `" ++ Name.toChars name ++ "`, which is declared `@candidate`:",
            D.reflow $
              "A candidate's refinements are asked, not proved, so nothing may call it, pass it on or otherwise use it: a refinement it could not show would become a fact its user relied on. Use a function without the attribute here."
          )
    MeasureBroken region name rule ->
      Report.Report "NOT A MEASURE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`" ++ Name.toChars name ++ "` is declared `@measure`, and " ++ measureProblem rule,
            D.reflow $
              measureRuleText rule
          )
    RefinementComparesConditions region ->
      Report.Report "COMPARED CONDITIONS" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This refinement compares a condition:",
            D.reflow $
              "A comparison in a refinement compares two `Int`s, or with `==` and `/=` two conditions, never a condition and an `Int`. Conditions are joined with `&&`, `||` and `not`."
          )
    RefinementNonlinear region ->
      Report.Report "NONLINEAR REFINEMENT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This refinement multiplies more than two values:",
            D.reflow $
              "A refinement may multiply two values, as in `rows * cols`, which the checker reads as a value of its own; a product of three, `a * b * c`, it cannot reason about. State what you need of it another way, with a product of two."
          )
    RefinementExponent region problem ->
      Report.Report "EXPONENT IN A REFINEMENT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              case problem of
                ExponentBaseNotLiteral -> "This base of a `^` is not a literal:"
                ExponentBaseBelowTwo -> "This base of a `^` is below 2:"
                ExponentNegative -> "This exponent is below zero:"
                ExponentTooLarge -> "This exponent is larger than a refinement takes:",
            D.reflow $
              case problem of
                ExponentBaseNotLiteral ->
                  "A refinement's `^` has a literal base, as in `a < 2 ^ 128` or `a < 2 ^ k`. A base the refinement names, as `b ^ 2` does, is not linear, and the checker cannot reason about it; write a product of two values as `b * b`."
                ExponentBaseBelowTwo ->
                  "A refinement's `^` of an exponent a value names, as in `a < 2 ^ k`, has a base of at least 2. At 0, 1 and -1 every exponent gives 0, 1 or -1: write the value it is."
                ExponentNegative ->
                  "A refinement's `^` makes a whole number, and an exponent below zero makes a fraction at every base but 1 and -1. Write the bound as the number it is."
                ExponentTooLarge ->
                  "A refinement's `^` takes an exponent of at most 4096, past every width a type is written at. Write a larger number in its digits."
          )
    ConstraintDuplicate region className var ->
      Report.Report "DUPLICATE CONSTRAINT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This annotation says `"
                ++ Name.toChars var
                ++ "` is a `"
                ++ Name.toChars className
                ++ "` more than once:",
            D.reflow
              "Saying it twice says nothing the first one did not. Remove one of them."
          )
    ConstraintNotAClass region name ->
      Report.Report "NOT A CLASS" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`" ++ Name.toChars name ++ "` is a type, and a constraint has to name a class:",
            D.reflow $
              "A class and a type share the same namespace here, so I can tell you which one\
              \ this is. `"
                ++ Name.toChars name
                ++ " a` on the left of a `=>` means \"whatever `a` turns out to be, it is one\
                   \ of these\", and only a class says that."
          )
    ConstraintVarUnbound region className var ->
      Report.Report "CONSTRAINT ON NOTHING" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This annotation constrains `"
                ++ Name.toChars var
                ++ "` to be a `"
                ++ Name.toChars className
                ++ "`, and its type never mentions `"
                ++ Name.toChars var
                ++ "`:",
            D.reflow
              "A constraint says something about a variable the type binds, so one on a\
              \ variable that does not appear says nothing at all. Either use it in the type\
              \ or drop the constraint."
          )
    ConstraintOnRow region className var ->
      Report.Report "CONSTRAINT ON A RECORD'S REST" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This annotation constrains `"
                ++ Name.toChars var
                ++ "` to be a `"
                ++ Name.toChars className
                ++ "`, and its type uses `"
                ++ Name.toChars var
                ++ "` only for the rest of a record's fields:",
            D.reflow
              "A class is about a type, and a record's other fields are not one, so there is\
              \ no instance to pick for them. A constraint on the type of a field, as in\
              \ `Eq a => { r | x : a } -> Bool`, is one that can be kept."
          )
    -- Which of the two transparent cases it is (geng-lang @m1b-classes.md@
    -- §G25.2, @classes.md@ §2.5): exposed with its constructors, or not exposed
    -- at all. The message said the first for both (@m3-sweep.md@ D653).
    DeriveOnTransparent region typeName className exposed ->
      Report.Report "REDUNDANT DERIVE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`"
                ++ Name.toChars typeName
                ++ "` does not have to ask to derive `"
                ++ Name.toChars className
                ++ "`:",
            D.reflow $
              "`@derive` is for an abstract type — one its module exposes without its\
              \ constructors, so that nobody outside can see what it is made of and it means\
              \ nothing to derive from. "
                ++ ( if exposed
                       then
                         "This type exposes its constructors, so its structure is already\
                         \ public and deriving from it is what that structure means. Expose it\
                         \ without its constructors, or drop the attribute."
                       else
                         "This module does not expose this type at all, so the only code that can\
                         \ name it is here, where its constructors are in view, and it derives\
                         \ from its structure already. Drop the attribute, or expose the type\
                         \ without its constructors."
                   )
          )
    DeriveNotStructural region typeName className ->
      Report.Report "CANNOT DERIVE THIS" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "I do not know how to derive `"
                ++ Name.toChars className
                ++ "` for `"
                ++ Name.toChars typeName
                ++ "`:",
            D.reflow
              "Deriving means building the instance from the type's structure, and that is\
              \ defined for `Eq`, `Ord` and `Inspect` and for nothing else. Any other class\
              \ needs an `instance` declaration saying what it does."
          )
    DeriveTwice region typeName className ->
      Report.Report "DUPLICATE DERIVE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`"
                ++ Name.toChars typeName
                ++ "` asks to derive `"
                ++ Name.toChars className
                ++ "` twice:",
            D.reflow "Remove one of them."
          )
    DeriveComponentIsFunction region typeName index path ->
      Report.Report "CANNOT DERIVE THIS" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`"
                ++ Name.toChars typeName
                ++ "` holds a function in "
                ++ ( case path of
                       [] -> ""
                       _ -> "the field `" ++ List.intercalate "." (map Name.toChars path) ++ "` of "
                   )
                ++ "argument "
                ++ show (index + 1)
                ++ " of one of its constructors, so it cannot be derived:",
            D.reflow
              "Deriving compares, orders or renders a value by its parts, and there is no\
              \ answer for a function: whether two functions are the same is undecidable.\
              \ Write the instance by hand, or keep functions out of the type."
          )
    DeriveMethodMissing region typeName methodName ->
      Report.Report "CANNOT DERIVE THIS" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "I cannot derive this instance for `"
                ++ Name.toChars typeName
                ++ "` because the class does not declare `"
                ++ Name.toChars methodName
                ++ "`:",
            D.reflow
              "The structural rule knows what this class's methods mean, so the class has to\
              \ be the one it knows."
          )
    DeriveMethodShape region typeName methodName ->
      Report.Report "CANNOT DERIVE THIS" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "I cannot derive this instance for `"
                ++ Name.toChars typeName
                ++ "` because `"
                ++ Name.toChars methodName
                ++ "` does not have the type the structural rule is written for:",
            D.reflow
              "Deriving builds the method from the type's structure, and it can only do that\
              \ for the signature the class is specified to have."
          )
    InstanceDeclThirdParty region className ->
      Report.Report "INSTANCE DECLARATION NOT ALLOWED HERE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This `"
                ++ Name.toChars className
                ++ "` instance is declared in a package that is not allowed to declare one:",
            D.reflow $
              "Only the packages the toolchain ships may declare classes and instances for\
              \ now. An instance is not exported and not imported — it holds for every\
              \ module that depends on this one — so who may write one is the whole of what\
              \ keeps two packages from disagreeing about the same type. The restriction\
              \ lifts when user-defined classes open up."
          )
    InstanceForClosedClass region className ->
      Report.Report "INSTANCE FOR A CLOSED CLASS" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`"
                ++ Name.toChars className
                ++ "` is a closed class, so only `core` may declare an instance of it:",
            D.reflow $
              "Which types are in `"
                ++ Name.toChars className
                ++ "` is fixed by the compiler and cannot be added to, now or later. The\
                   \ instances `core` writes are what its methods do at each of those\
                   \ types, and they are the whole list -- there is no type left for\
                   \ another one to be about."
          )
    ClosedClassMissingInstance region className typeName ->
      Report.Report "CLOSED CLASS WITHOUT AN INSTANCE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`"
                ++ Name.toChars typeName
                ++ "` is a member of `"
                ++ Name.toChars className
                ++ "` and this module does not declare an instance for it:",
            D.reflow $
              "A closed class says which types belong to it in `Type.Class.members`, and the\
              \ instances beside the declaration are what its methods do at each of them. A\
              \ member with no instance is a type the compiler will accept the constraint\
              \ for and then have no method to call at, which is a confusing error a long\
              \ way from here. Add the instance, or take the type out of the table."
          )
    InstanceHeadNotApplied region ->
      Report.Report "BAD INSTANCE HEAD" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow
              "An instance head is a class applied to one type, and this is not that:",
            D.reflow
              "It looks like `instance Eq (Array a) where`: the class first, then the one\
              \ type the instance is for. A class takes exactly one argument here, so there\
              \ is never more than one type after it."
          )
    InstanceHeadNotType region className ->
      Report.Report "BAD INSTANCE HEAD" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This says which `"
                ++ Name.toChars className
                ++ "` instance to declare, and it does not name a type:",
            D.reflow
              "An instance is for a type — `Int`, `Array a`, a custom type of your own —\
              \ because that is what a call site has in its hand when it looks one up. A\
              \ type variable, a record or a function has nothing to look up."
          )
    InstanceHeadArgumentNotVariable region className typeName ->
      Report.Report "BAD INSTANCE HEAD" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This `"
                ++ Name.toChars className
                ++ "` instance is for `"
                ++ Name.toChars typeName
                ++ "` applied to something other than a type variable:",
            D.reflow $
              "An instance is chosen by its type alone, so it is for every `"
                ++ Name.toChars typeName
                ++ "`, whatever it holds. Write each argument as a variable, as in\
                   \ `instance Eq a => Eq (Array a)`, and put what the instance needs of it\
                   \ in the context."
          )
    InstanceHeadRepeatsVariable region className typeName var ->
      Report.Report "BAD INSTANCE HEAD" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This `"
                ++ Name.toChars className
                ++ "` instance names `"
                ++ Name.toChars var
                ++ "` twice among the arguments of `"
                ++ Name.toChars typeName
                ++ "`:",
            D.reflow $
              "An instance is chosen by its type alone, so it is for every `"
                ++ Name.toChars typeName
                ++ "`, including one whose arguments differ. Give each argument a variable\
                   \ of its own."
          )
    InstanceHeadIsAlias region className aliasName ->
      Report.Report "BAD INSTANCE HEAD" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`"
                ++ Name.toChars aliasName
                ++ "` is a type alias, so it cannot be what a `"
                ++ Name.toChars className
                ++ "` instance is for:",
            D.reflow $
              "An alias is another spelling of a type rather than a type of its own, so an\
              \ instance for `"
                ++ Name.toChars aliasName
                ++ "` and an instance for what it stands for would be two instances for one\
                   \ type and I could not tell which one a call meant. Name the type it\
                   \ stands for instead."
          )
    InstanceDuplicate region className typeName ->
      Report.Report "DUPLICATE INSTANCE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "There is already a `"
                ++ Name.toChars className
                ++ "` instance for `"
                ++ Name.toChars typeName
                ++ "`:",
            D.reflow
              "A type belongs to a class in one way, and that is what lets a call site pick\
              \ an instance without being told which. The other one may be in this module\
              \ or in something it depends on — an instance holds everywhere, so both are\
              \ in scope here."
          )
    InstanceMethodUnknown region className methodName methodNames ->
      Report.Report "UNKNOWN METHOD" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "The `"
                ++ Name.toChars className
                ++ "` class does not declare a `"
                ++ Name.toChars methodName
                ++ "` method:",
            D.stack
              [ D.reflow "These are the methods it declares:",
                D.indent 4 $ D.vcat $ map (D.dullyellow . D.fromName) methodNames,
                D.reflow
                  "An instance says what the class's methods do for one type, so a\
                  \ definition of anything else has nothing to be."
              ]
          )
    InstanceMethodMissing region className typeName methodNames ->
      Report.Report "MISSING METHODS" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This `"
                ++ Name.toChars className
                ++ "` instance for `"
                ++ Name.toChars typeName
                ++ "` does not define every method:",
            D.stack
              [ D.reflow "These are missing:",
                D.indent 4 $ D.vcat $ map (D.dullyellow . D.fromName) methodNames,
                D.reflow
                  "A class has no default implementations, so an instance that leaves a\
                  \ method out is an instance a call to that method cannot use."
              ]
          )
    ExportOpenAlias region name ->
      Report.Report "BAD EXPORT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "The (..) syntax is for exposing variants of a custom type. It cannot be used with a type alias like `"
                ++ Name.toChars name
                ++ "` though.",
            D.reflow $
              "Remove the (..) and you should be fine!"
          )
    ExportOpenClass region name ->
      Report.Report "BAD EXPORT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "The (..) syntax is for exposing variants of a custom type. It cannot be used with a class like `"
                ++ Name.toChars name
                ++ "` though.",
            D.reflow $
              "Remove the (..). A class always exposes its methods, so there is nothing the\
              \ dots could add."
          )
    ExportMethodByName region method className ->
      Report.Report "BAD EXPORT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "You are trying to expose `"
                ++ Name.toChars method
                ++ "`, which is a method of the `"
                ++ Name.toChars className
                ++ "` class:",
            D.fillSep
              [ "Expose",
                D.green (D.fromName className),
                "instead.",
                "A",
                "method",
                "travels",
                "with",
                "its",
                "class",
                "rather",
                "than",
                "on",
                "its",
                "own."
              ]
          )
    ImportCtorByName region ctor tipe ->
      Report.Report "BAD IMPORT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "You are trying to import the `"
                <> Name.toChars ctor
                <> "` variant by name:",
            D.fillSep
              [ "Try",
                "importing",
                D.green (D.fromName tipe <> "(..)"),
                "instead.",
                "The",
                "dots",
                "mean",
                "“expose",
                "the",
                D.fromName tipe,
                "type",
                "and",
                "all",
                "its",
                "variants",
                "so",
                "it",
                "gives",
                "you",
                "access",
                "to",
                D.fromName ctor <> "."
              ]
          )
    ImportNotFound region name _ ->
      --
      -- NOTE: this should always be detected by `builder`
      -- So this error should never actually get printed out.
      --
      Report.Report "UNKNOWN IMPORT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "I could not find a `" <> Name.toChars name <> "` module to import!",
            mempty
          )
    ImportExposesEverything region name maybeAlias names ->
      let prefix = Name.toChars (maybe name id maybeAlias)
          asPart = maybe [] (\a -> ["as", Name.toChars a]) maybeAlias
          suggestion =
            if null names
              then ["import", Name.toChars name] ++ asPart
              else ["import", Name.toChars name] ++ asPart ++ ["exposing"] ++ listed names
       in Report.Report "EXPOSING EVERYTHING" region [] $
            Code.toSnippet
              source
              region
              Nothing
              ( D.reflow $
                  "This import exposes everything `" <> Name.toChars name <> "` exposes, and an import names what it uses:",
                D.stack
                  [ D.reflow $
                      if null names
                        then "Nothing this module writes without `" <> prefix <> ".` in front needs this import to expose it, so the import is:"
                        else "These are the names this module uses from it without `" <> prefix <> ".` in front, so the import is:",
                    D.indent 4 (D.fillSep (map D.fromChars suggestion)),
                    D.toSimpleNote
                      "Naming them says where each name comes from, and a new name in the other module cannot take the place of one of yours."
                  ]
              )
    ModuleExposesEverything region name names ->
      Report.Report "EXPOSING EVERYTHING" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow "This module exposes everything it declares, and a module names what it exposes:",
            D.stack
              [ D.reflow "This is everything it declares, so the header that exposes the same is:",
                D.indent 4 (D.fillSep (map D.fromChars (["module", Name.toChars name, "exposing"] ++ listed names))),
                D.toSimpleNote
                  "Keep the names other modules use. What a module exposes is its interface, and a helper left out of it can change without breaking them."
              ]
          )
    ImportOpenAlias region name ->
      Report.Report "BAD IMPORT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "The `" <> Name.toChars name <> "` type alias cannot be followed by (..) like this:",
            D.reflow $
              "Remove the (..) and it should work."
          )
    ImportOpenClass region name ->
      Report.Report "BAD IMPORT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "The `" <> Name.toChars name <> "` class cannot be followed by (..) like this:",
            D.reflow $
              "Remove the (..). A class always brings its methods with it, so there is\
              \ nothing the dots could add."
          )
    ImportMethodByName region method className ->
      Report.Report "BAD IMPORT" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "You are trying to import `"
                <> Name.toChars method
                <> "`, which is a method of the `"
                <> Name.toChars className
                <> "` class:",
            D.fillSep
              [ "Try",
                "importing",
                D.green (D.fromName className),
                "instead.",
                "A",
                "method",
                "comes",
                "with",
                "its",
                "class",
                "rather",
                "than",
                "on",
                "its",
                "own."
              ]
          )
    ImportExposingNotFound region (ModuleName.Canonical _ home) value possibleNames ->
      let suggestions =
            map Name.toChars $
              take 4 $
                Suggest.sort (Name.toChars home) Name.toChars possibleNames
       in Report.Report "BAD IMPORT" region suggestions $
            Code.toSnippet
              source
              region
              Nothing
              ( D.reflow $
                  "The `"
                    <> Name.toChars home
                    <> "` module does not expose `"
                    <> Name.toChars value
                    <> "`:",
                case map D.fromChars suggestions of
                  [] ->
                    "I cannot find any super similar exposed names. Maybe it is private?"
                  [alt] ->
                    D.fillSep ["Maybe", "you", "want", D.dullyellow alt, "instead?"]
                  alts ->
                    D.stack
                      [ "These names seem close though:",
                        D.indent 4 $ D.vcat $ map D.dullyellow alts
                      ]
              )
    NotFoundVar region prefix name possibleNames ->
      notFound source region prefix name "variable" possibleNames
    NotFoundClass region prefix name possibleNames ->
      notFound source region prefix name "class" possibleNames
    NotFoundType region prefix name possibleNames ->
      notFound source region prefix name "type" possibleNames
    NotFoundVariant region prefix name possibleNames ->
      notFound source region prefix name "variant" possibleNames
    MeantReasonTakesArguments region name count ->
      Report.Report "MEANT REASON TAKES ARGUMENTS" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "The reason after `meant` is `"
                <> Name.toChars name
                <> "`, a constructor that takes "
                <> (if count == 1 then "an argument" else show count <> " arguments")
                <> ":",
            D.reflow $
              "A reason names why a fallback runs, and nothing more: it is a constructor with no\
              \ arguments, such as `Input` of `type Reason = Input | Closed`."
          )
    NotFoundBinop region op locals ->
      if op == "==="
        then
          Report.Report "UNKNOWN OPERATOR" region ["=="] $
            Code.toSnippet
              source
              region
              Nothing
              ( "Geng does not have a (===) operator like JavaScript.",
                "Switch to (==) instead."
              )
        else
          if op == "!=" || op == "!=="
            then
              Report.Report "UNKNOWN OPERATOR" region ["/="] $
                Code.toSnippet
                  source
                  region
                  Nothing
                  ( D.reflow $
                      "Geng uses a different name for the “not equal” operator:",
                    D.stack
                      [ D.reflow "Switch to (/=) instead.",
                        D.toSimpleNote $
                          "Our (/=) operator is supposed to look like a real “not equal” sign (≠). I hope that history will remember ("
                            ++ Name.toChars op
                            ++ ") as a weird and temporary choice."
                      ]
                  )
            else
              if op == "**"
                then
                  Report.Report "UNKNOWN OPERATOR" region ["^", "*"] $
                    Code.toSnippet
                      source
                      region
                      Nothing
                      ( D.reflow $
                          "I do not recognize the (**) operator:",
                        D.reflow $
                          "Switch to (^) for exponentiation. Or switch to (*) for multiplication."
                      )
                else
                  if op == "%"
                    then
                      Report.Report "UNKNOWN OPERATOR" region [] $
                        Code.toSnippet
                          source
                          region
                          Nothing
                          ( D.reflow $
                              "Geng does not use (%) as the remainder operator:",
                            D.stack
                              [ D.reflow $
                                  "If you want the behavior of (%) like in JavaScript, switch to remainderBy.",
                                D.reflow $
                                  "If you want modular arithmetic like in math, switch to modBy.",
                                D.reflow $
                                  "Both are methods of the Integral class: geng doc Basics.Integral shows them.",
                                D.reflow $
                                  "The difference is how things work when negative numbers are involved."
                              ]
                          )
                    else
                      let suggestions =
                            map Name.toChars $
                              take 2 $
                                Suggest.sort (Name.toChars op) Name.toChars (Set.toList locals)

                          format altOp =
                            D.green $ "(" <> altOp <> ")"
                       in Report.Report "UNKNOWN OPERATOR" region suggestions $
                            Code.toSnippet
                              source
                              region
                              Nothing
                              ( D.reflow $
                                  "I do not recognize the (" ++ Name.toChars op ++ ") operator.",
                                D.fillSep $
                                  ["Is", "there", "an", "`import`", "and", "`exposing`", "entry", "for", "it?"]
                                    ++ case map D.fromChars suggestions of
                                      [] ->
                                        []
                                      alts ->
                                        ["Maybe", "you", "want"] ++ D.commaSep "or" format alts ++ ["instead?"]
                              )
    PrimOutsideCore region name ->
      Report.Report "PRIMITIVE OUTSIDE CORE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This `@prim` names the `"
                ++ Name.toChars name
                ++ "` primitive, and only `core` may name a primitive:",
            D.reflow
              "A primitive is not a capability a package can be granted -- it is the language\
              \ itself, and its preconditions are guarded by the functions `core` wraps it in.\
              \ Whatever you were reaching for, a `core` function is the way to reach it."
          )
    InlineOutsideCore region name ->
      Report.Report "INLINE OUTSIDE CORE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "This `@inline` is on `"
                ++ Name.toChars name
                ++ "`, and only `core` may write `@inline`:",
            D.reflow
              "It makes the compiler copy a function into every call whatever its size, which\
              \ `core` promises only for the few functions a count showed hot. The compiler\
              \ already copies every small function without being asked."
          )
    PrimUnknown region name ->
      Report.Report "UNKNOWN PRIMITIVE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "I do not know a primitive named `" ++ Name.toChars name ++ "`:",
            D.reflow
              "The primitive table is the compiler's own, so this is a name that does not\
              \ exist rather than one that has not been implemented. Primitives are spelled\
              \ <type>_<operation>, as in `i32_add`, `f64_sqrt` or `str_length`."
          )
    PrimHasNoTypeYet region name ->
      Report.Report "PRIMITIVE NOT AVAILABLE YET" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`" ++ Name.toChars name ++ "` is a real primitive, but I do not know what its Geng type is yet:",
            D.reflow
              "The compiler checks a `@prim` declaration against its own table of types, and\
              \ that table is filled in group by group as the Geng types each group names\
              \ come to exist. This primitive's group is not in it yet."
          )
    ExternUnknownLanguage region language ->
      Report.Report "UNKNOWN EXTERN LANGUAGE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`" ++ Name.toChars language ++ "` is not a language an extern can be implemented in:",
            D.reflow
              "An extern names the language its implementation is written in, and each\
              \ language serves the targets that can run it: `js` for the JavaScript and\
              \ WebAssembly targets, `erlang` for the BEAM, and `c` for native code."
          )
    ExternNames region language wanted got ->
      Report.Report "EXTERN NAMES" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "An extern in `"
                ++ Name.toChars language
                ++ "` names its implementation with "
                ++ (if wanted == 1 then "one string" else show wanted ++ " strings")
                ++ ", and this one has "
                ++ show got
                ++ ":",
            D.reflow
              "`js` and `erlang` take a module and a function, as in\
              \ `@extern(js, \"GengTime\", \"now\")`. `c` takes one symbol, as in\
              \ `@extern(c, \"geng_time_now\")`."
          )
    ExternDuplicateLanguage region language first ->
      Report.Report "DUPLICATE EXTERN LANGUAGE" region [] $
        Code.toPair
          source
          first
          region
          ( D.reflow $
              "This extern names two `" ++ Name.toChars language ++ "` implementations.",
            D.reflow "Each language has one implementation, so remove one of the two attributes."
          )
          ( D.reflow $
              "This extern names a `" ++ Name.toChars language ++ "` implementation here:",
            "And a second one here:",
            D.reflow "Each language has one implementation, so remove one of the two attributes."
          )
    ExternMixedPurity region name ->
      Report.Report "MIXED EXTERN PURITY" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "The attributes on `" ++ Name.toChars name ++ "` mix `@extern` and `@externPure`:",
            D.reflow
              "Purity is a property of the declaration and not of one language's\
              \ implementation, since the same code has to mean the same thing on every\
              \ target. Write every row with the same one."
          )
    ExternNotTask region name tipe ->
      Report.Report "EXTERN IS NOT A TASK" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`" ++ Name.toChars name ++ "` is an `@extern`, so its type has to end in a `Task`, and it is:",
            D.stack
              [ D.indent 4 (RT.canToDoc L.empty RT.None tipe),
                D.reflow
                  "Calling the host is an effect, and an effect is a Task. If the host\
                  \ function really is pure, declare it with `@externPure` instead, which says\
                  \ so where anyone can find it and is counted in the package interface."
              ]
          )
    ExternJsModule region modul ->
      Report.Report "EXTERN MODULE NAME" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "A `js` extern's module names its implementation file, and `" ++ modul ++ "` cannot:",
            D.reflow
              "The file is `src/Ext/<Module>.js`, so the module is written the way a Geng module\
              \ name's part is: a capital letter, then letters and digits, as in\
              \ `@extern(js, \"GengTime\", \"now\")`."
          )
    ExternJsFunction region function ->
      Report.Report "EXTERN FUNCTION NAME" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "A `js` extern's function is a declaration in its implementation file, and `" ++ function ++ "` is not a JavaScript name:",
            D.reflow
              "Write it as the file declares it: letters, digits, `_` and `$`, not starting with a digit."
          )
    ExternErlangModule region modul ->
      Report.Report "EXTERN MODULE NAME" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "An `erlang` extern's module names its implementation file, and `" ++ modul ++ "` cannot:",
            D.reflow
              "The file is `src/Ext/<module>.erl`, and its name is the Erlang module's own atom,\
              \ so the module is written as a bare atom: a lowercase letter, then letters, digits\
              \ and `_`, and not one of Erlang's reserved words, as in\
              \ `@extern(erlang, \"geng_time\", \"now\")`."
          )
    ExternErlangVariable region name variable ->
      Report.Report "EXTERN HANDS IN A TYPE VARIABLE" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "The `erlang` extern `"
                ++ Name.toChars name
                ++ "` has Erlang hand Geng a value at the type variable `"
                ++ Name.toChars variable
                ++ "`, and only Erlang could say what that value is:",
            D.reflow
              "Nothing checks such a value, so a wrong one fails later, wherever Geng first\
              \ uses it, naming neither this extern nor the type. Have the row answer an\
              \ `Extern.Handle`, which is the host's own value and is never looked inside,\
              \ and put the constraint on the Geng function around it, as in\
              \ `call : Inbound reply => Server req reply -> req -> Task x reply`, whose body\
              \ applies `inbound` to the handle. The check is then made at the type each\
              \ caller asks for (D419, D421, D422)."
          )
    ExternErlangFunction region function ->
      Report.Report "EXTERN FUNCTION NAME" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "An `erlang` extern's function is exported by its implementation file, and `" ++ function ++ "` is not written as an Erlang function name:",
            D.reflow
              "Write it as a bare atom: a lowercase letter, then letters, digits, `_` and `@`,\
              \ and not one of Erlang's reserved words."
          )
    ExternCName region symbol ->
      Report.Report "EXTERN C NAME" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "A `c` extern names a C function, and `" ++ symbol ++ "` is not written as a C identifier:",
            D.reflow
              "Write it as one: a letter or `_`, then letters, digits and `_`, and not one of\
              \ C's keywords. The name is written into the C the compiler makes as it is, so\
              \ anything else would be C of its own."
          )
    ExternDoesNotCross region name problem ->
      Report.Report "EXTERN TYPE DOES NOT CROSS" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`" ++ Name.toChars name ++ "` has a `js` implementation, and its type cannot cross to JavaScript:",
            D.stack (externProblem problem)
          )
    ExternNotCompiledYet region name ->
      Report.Report "EXTERN NOT COMPILED YET" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "`" ++ Name.toChars name ++ "` is a well-formed extern, but this compiler cannot compile one yet:",
            D.reflow
              "The declaration's attributes and type have been checked. Lowering an extern\
              \ to Core and emitting it for a backend are the next two steps of the work\
              \ (m1b-extern.md §H8), and until they land a program that declares one is\
              \ refused here."
          )
    RecursiveAlias region name args tipe others ->
      aliasRecursionReport source region name args tipe others
    RecursiveDecl region name names ->
      let makeTheory question details =
            D.fillSep $ map (D.dullyellow . D.fromChars) (words question) ++ map D.fromChars (words details)
       in Report.Report "CYCLIC DEFINITION" region [] $
            Code.toSnippet source region Nothing $
              case names of
                [] ->
                  ( D.reflow $
                      "The `" <> Name.toChars name <> "` value is defined directly in terms of itself, causing an infinite loop.",
                    D.stack
                      [ makeTheory "Are you trying to mutate a variable?" $
                          "Geng does not have mutation, so when I see "
                            ++ Name.toChars name
                            ++ " defined in terms of "
                            ++ Name.toChars name
                            ++ ", I treat it as a recursive definition. Try giving the new value a new name!",
                        makeTheory "Maybe you DO want a recursive value?" $
                          "To define "
                            ++ Name.toChars name
                            ++ " we need to know what "
                            ++ Name.toChars name
                            ++ " is, so let’s expand it. Wait, but now we need to know what "
                            ++ Name.toChars name
                            ++ " is, so let’s expand it... This will keep going infinitely!",
                        D.link
                          "Hint"
                          "The root problem is often a typo in some variable name, but I recommend reading"
                          "bad-recursion"
                          "for more detailed advice, especially if you actually do need a recursive value."
                      ]
                  )
                _ : _ ->
                  ( D.reflow $
                      "The `" <> Name.toChars name <> "` definition is causing a very tricky infinite loop.",
                    D.stack
                      [ D.reflow $
                          "The `"
                            <> Name.toChars name
                            <> "` value depends on itself through the following chain of definitions:",
                        D.cycle 4 name names,
                        D.link
                          "Hint"
                          "The root problem is often a typo in some variable name, but I recommend reading"
                          "bad-recursion"
                          "for more detailed advice, especially if you actually do want mutually recursive values."
                      ]
                  )
    RecursiveLet (A.At region name) names ->
      Report.Report "CYCLIC VALUE" region [] $
        Code.toSnippet source region Nothing $
          case names of
            [] ->
              let makeTheory question details =
                    D.fillSep $ map (D.dullyellow . D.fromChars) (words question) ++ map D.fromChars (words details)
               in ( D.reflow $
                      "The `" <> Name.toChars name <> "` value is defined directly in terms of itself, causing an infinite loop.",
                    D.stack
                      [ makeTheory "Are you trying to mutate a variable?" $
                          "Geng does not have mutation, so when I see "
                            ++ Name.toChars name
                            ++ " defined in terms of "
                            ++ Name.toChars name
                            ++ ", I treat it as a recursive definition. Try giving the new value a new name!",
                        makeTheory "Maybe you DO want a recursive value?" $
                          "To define "
                            ++ Name.toChars name
                            ++ " we need to know what "
                            ++ Name.toChars name
                            ++ " is, so let’s expand it. Wait, but now we need to know what "
                            ++ Name.toChars name
                            ++ " is, so let’s expand it... This will keep going infinitely!",
                        D.link
                          "Hint"
                          "The root problem is often a typo in some variable name, but I recommend reading"
                          "bad-recursion"
                          "for more detailed advice, especially if you actually do need a recursive value."
                      ]
                  )
            _ ->
              ( D.reflow $
                  "I do not allow cyclic values in `let` expressions.",
                D.stack
                  [ D.reflow $
                      "The `"
                        <> Name.toChars name
                        <> "` value depends on itself through the following chain of definitions:",
                    D.cycle 4 name names,
                    D.link
                      "Hint"
                      "The root problem is often a typo in some variable name, but I recommend reading"
                      "bad-recursion"
                      "for more detailed advice, especially if you actually do want mutually recursive values."
                  ]
              )
    Shadowing name r1 r2 ->
      Report.Report "SHADOWING" r2 [] $
        Code.toPair
          source
          r1
          r2
          ( "These variables cannot have the same name:",
            advice
          )
          ( D.reflow $ "The name `" <> Name.toChars name <> "` is first defined here:",
            "But then it is defined AGAIN over here:",
            advice
          )
      where
        advice =
          D.stack
            [ D.reflow $
                "Think of a more helpful name for one of them and you should be all set!",
              D.link
                "Note"
                "Linters advise against shadowing, so Geng makes “best practices” the default. Read"
                "shadowing"
                "for more details on this choice."
            ]
    TypeVarsUnboundInUnion unionRegion typeName allVars unbound unbounds ->
      unboundTypeVars source unionRegion ["type"] typeName allVars unbound unbounds
    TypeVarsMessedUpInAlias aliasRegion typeName allVars unusedVars unboundVars ->
      case (unusedVars, unboundVars) of
        (unused : unuseds, []) ->
          let backQuote name =
                "`" <> D.fromName name <> "`"

              allUnusedNames =
                map fst unusedVars

              (title, subRegion, overview, stuff) =
                case unuseds of
                  [] ->
                    ( "UNUSED TYPE VARIABLE",
                      Just (snd unused),
                      [ "Type",
                        "alias",
                        backQuote typeName,
                        "does",
                        "not",
                        "use",
                        "the",
                        backQuote (fst unused),
                        "type",
                        "variable."
                      ],
                      [D.dullyellow (backQuote (fst unused))]
                    )
                  _ : _ ->
                    ( "UNUSED TYPE VARIABLES",
                      Nothing,
                      ["Type", "variables"]
                        ++ D.commaSep "and" id (map D.fromName allUnusedNames)
                        ++ ["are", "unused", "in", "the", backQuote typeName, "definition."],
                      D.commaSep "and" D.dullyellow (map D.fromName allUnusedNames)
                    )
           in Report.Report title aliasRegion [] $
                Code.toSnippet
                  source
                  aliasRegion
                  subRegion
                  ( D.fillSep overview,
                    D.stack
                      [ D.fillSep $
                          ["I", "recommend", "removing"] ++ stuff ++ ["from", "the", "declaration,", "like", "this:"],
                        D.indent 4 $
                          D.hsep $
                            ["type", "alias", D.green (D.fromName typeName)]
                              ++ map D.fromName (filter (`notElem` allUnusedNames) allVars)
                              ++ ["=", "..."],
                        D.reflow $
                          "Why? Well, if I allowed `type alias Height a = Float` I would need to answer\
                          \ some weird questions. Is `Height Bool` the same as `Float`? Is `Height Bool`\
                          \ the same as `Height Int`? My solution is to not need to ask them!"
                      ]
                  )
        ([], unbound : unbounds) ->
          unboundTypeVars source aliasRegion ["type", "alias"] typeName allVars unbound unbounds
        (_, _) ->
          let unused = map fst unusedVars
              unbound = map fst unboundVars

              theseAreUsed =
                case unbound of
                  [x] ->
                    [ "Type",
                      "variable",
                      D.dullyellow ("`" <> D.fromName x <> "`"),
                      "appears",
                      "in",
                      "the",
                      "definition,",
                      "but",
                      "I",
                      "do",
                      "not",
                      "see",
                      "it",
                      "declared."
                    ]
                  _ ->
                    ["Type", "variables"]
                      ++ D.commaSep "and" D.dullyellow (map D.fromName unbound)
                      ++ ["are", "used", "in", "the", "definition,", "but", "I", "do", "not", "see", "them", "declared."]

              butTheseAreUnused =
                case unused of
                  [x] ->
                    [ "Likewise,",
                      "type",
                      "variable",
                      D.dullyellow ("`" <> D.fromName x <> "`"),
                      "is",
                      "delared,",
                      "but",
                      "not",
                      "used."
                    ]
                  _ ->
                    ["Likewise,", "type", "variables"]
                      ++ D.commaSep "and" D.dullyellow (map D.fromName unused)
                      ++ ["are", "delared,", "but", "not", "used."]
           in Report.Report "TYPE VARIABLE PROBLEMS" aliasRegion [] $
                Code.toSnippet
                  source
                  aliasRegion
                  Nothing
                  ( D.reflow $
                      "Type alias `" <> Name.toChars typeName <> "` has some type variable problems.",
                    D.stack
                      [ D.fillSep $ theseAreUsed ++ butTheseAreUnused,
                        D.reflow $
                          "My guess is that a definition like this will work better:",
                        D.indent 4 $
                          D.hsep $
                            ["type", "alias", D.fromName typeName]
                              ++ map D.fromName (filter (`notElem` unused) allVars)
                              ++ map (D.green . D.fromName) unbound
                              ++ ["=", "..."]
                      ]
                  )

-- BAD TYPE VARIABLES

unboundTypeVars :: Code.Source -> A.Region -> [D.Doc] -> Name.Name -> [Name.Name] -> (Name.Name, A.Region) -> [(Name.Name, A.Region)] -> Report.Report
unboundTypeVars source declRegion tipe typeName allVars (unboundVar, varRegion) unboundVars =
  let backQuote name =
        "`" <> D.fromName name <> "`"

      (title, subRegion, overview) =
        case map fst unboundVars of
          [] ->
            ( "UNBOUND TYPE VARIABLE",
              Just varRegion,
              ["The", backQuote typeName]
                ++ tipe
                ++ ["uses", "an", "unbound", "type", "variable", D.dullyellow (backQuote unboundVar), "in", "its", "definition:"]
            )
          vars ->
            ( "UNBOUND TYPE VARIABLES",
              Nothing,
              ["Type", "variables"]
                ++ D.commaSep "and" D.dullyellow (D.fromName unboundVar : map D.fromName vars)
                ++ ["are", "unbound", "in", "the", backQuote typeName]
                ++ tipe
                ++ ["definition:"]
            )
   in Report.Report title declRegion [] $
        Code.toSnippet
          source
          declRegion
          subRegion
          ( D.fillSep overview,
            D.stack
              [ D.reflow $
                  "You probably need to change the declaration to something like this:",
                D.indent 4 $
                  D.hsep $
                    tipe
                      ++ [D.fromName typeName]
                      ++ map D.fromName allVars
                      ++ map (D.green . D.fromName) (unboundVar : map fst unboundVars)
                      ++ ["=", "..."],
                D.reflow $
                  "Why? Well, imagine one `"
                    ++ Name.toChars typeName
                    ++ "` where `"
                    ++ Name.toChars unboundVar
                    ++ "` is an Int and another where it is a Bool. When we explicitly list the type\
                       \ variables, the type checker can see that they are actually different types."
              ]
          )

-- NAME CLASH

nameClash :: Code.Source -> A.Region -> A.Region -> String -> Report.Report
nameClash source r1 r2 messageThatEndsWithPunctuation =
  Report.Report "NAME CLASH" r2 [] $
    Code.toPair
      source
      r1
      r2
      ( D.reflow messageThatEndsWithPunctuation,
        "How can I know which one you want? Rename one of them!"
      )
      ( D.reflow (messageThatEndsWithPunctuation <> " One here:"),
        "And another one here:",
        "How can I know which one you want? Rename one of them!"
      )

-- AMBIGUOUS NAME

ambiguousName :: Code.Source -> A.Region -> Maybe Name.Name -> Name.Name -> ModuleName.Canonical -> OneOrMore.OneOrMore ModuleName.Canonical -> String -> Report.Report
ambiguousName source region maybePrefix name h hs thing =
  let possibleHomes = List.sort (h : OneOrMore.destruct (:) hs)
   in Report.Report "AMBIGUOUS NAME" region [] $
        Code.toSnippet source region Nothing $
          case maybePrefix of
            Nothing ->
              let homeToYellowDoc (ModuleName.Canonical _ home) =
                    D.dullyellow (D.fromName home <> "." <> D.fromName name)
               in ( D.reflow $ "This usage of `" ++ Name.toChars name ++ "` is ambiguous:",
                    D.stack
                      [ D.reflow $
                          "This name is exposed by "
                            ++ show (length possibleHomes)
                            ++ " of your imports, so I am not\
                               \ sure which one to use:",
                        D.indent 4 $ D.vcat $ map homeToYellowDoc possibleHomes,
                        D.reflow $
                          "I recommend using qualified names for imported values. I also recommend having\
                          \ at most one `exposing (..)` per file to make name clashes like this less common\
                          \ in the long run.",
                        D.link "Note" "Check out" "imports" "for more info on the import syntax."
                      ]
                  )
            Just prefix ->
              let homeToYellowDoc (ModuleName.Canonical _ home) =
                    if prefix == home
                      then D.cyan "import" <+> D.fromName home
                      else D.cyan "import" <+> D.fromName home <+> D.cyan "as" <+> D.fromName prefix

                  eitherOrAny =
                    if length possibleHomes == 2 then "either" else "any"
               in ( D.reflow $ "This usage of `" ++ toQualString prefix name ++ "` is ambiguous.",
                    D.stack
                      [ D.reflow $
                          "It could refer to a "
                            ++ thing
                            ++ " from "
                            ++ eitherOrAny
                            ++ " of these imports:",
                        D.indent 4 $ D.vcat $ map homeToYellowDoc possibleHomes,
                        D.reflowLink "Read" "imports" "to learn how to clarify which one you want."
                      ]
                  )

-- NOT FOUND

notFound :: Code.Source -> A.Region -> Maybe Name.Name -> Name.Name -> String -> PossibleNames -> Report.Report
notFound source region maybePrefix name thing (PossibleNames locals quals) =
  let givenName =
        maybe Name.toChars toQualString maybePrefix name

      possibleNames =
        let addQuals prefix localSet allNames =
              Set.foldr (\x xs -> toQualString prefix x : xs) allNames localSet
         in Map.foldrWithKey addQuals (map Name.toChars (Set.toList locals)) quals

      nearbyNames =
        take 4 (Suggest.sort givenName id possibleNames)

      toDetails noSuggestionDetails yesSuggestionDetails =
        case nearbyNames of
          [] ->
            D.stack
              [ D.reflow noSuggestionDetails,
                D.link "Hint" "Read" "imports" "to see how `import` declarations work in Geng."
              ]
          suggestions ->
            D.stack
              [ D.reflow yesSuggestionDetails,
                D.indent 4 $ D.vcat $ map D.dullyellow $ map D.fromChars suggestions,
                D.link "Hint" "Read" "imports" "to see how `import` declarations work in Geng."
              ]
   in Report.Report "NAMING ERROR" region nearbyNames $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              "I cannot find a `" ++ givenName ++ "` " ++ thing ++ ":",
            case maybePrefix of
              Nothing ->
                toDetails
                  "Is there an `import` or `exposing` missing up top?"
                  "These names seem close though:"
              Just prefix ->
                case Map.lookup prefix quals of
                  Nothing ->
                    toDetails
                      ("I cannot find a `" ++ Name.toChars prefix ++ "` module. Is there an `import` for it?")
                      ("I cannot find a `" ++ Name.toChars prefix ++ "` import. These names seem close though:")
                  Just _ ->
                    toDetails
                      ("The `" ++ Name.toChars prefix ++ "` module does not expose a `" ++ Name.toChars name ++ "` " ++ thing ++ ".")
                      ("The `" ++ Name.toChars prefix ++ "` module does not expose a `" ++ Name.toChars name ++ "` " ++ thing ++ ". These names seem close though:")
          )

toQualString :: Name.Name -> Name.Name -> String
toQualString prefix name =
  Name.toChars prefix ++ "." ++ Name.toChars name

-- ARG MISMATCH

_argMismatchReport :: Code.Source -> A.Region -> String -> Name.Name -> Int -> Int -> Report.Report
_argMismatchReport source region kind name expected actual =
  let numArgs =
        "too "
          <> (if actual < expected then "few" else "many")
          <> " arguments"
   in Report.Report (map Char.toUpper numArgs) region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( D.reflow $
              kind <> " " <> Name.toChars name <> " has " <> numArgs <> ".",
            D.reflow $
              "Expecting " <> show expected <> ", but got " <> show actual <> "."
          )

-- BAD ALIAS RECURSION

aliasRecursionReport :: Code.Source -> A.Region -> Name.Name -> [Name.Name] -> Src.Type -> [Name.Name] -> Report.Report
aliasRecursionReport source region name args tipe others =
  case others of
    [] ->
      Report.Report "ALIAS PROBLEM" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( "This type alias is recursive, forming an infinite type!",
            D.stack
              [ D.reflow $
                  "When I expand a recursive type alias, it just keeps getting bigger and bigger.\
                  \ So dealiasing results in an infinitely large type! Try this instead:",
                D.indent 4 $
                  aliasToUnionDoc name args tipe,
                D.link
                  "Hint"
                  "This is kind of a subtle distinction. I suggested the naive fix, but I recommend reading"
                  "recursive-alias"
                  "for ideas on how to do better."
              ]
          )
    _ ->
      Report.Report "ALIAS PROBLEM" region [] $
        Code.toSnippet
          source
          region
          Nothing
          ( "This type alias is part of a mutually recursive set of type aliases.",
            D.stack
              [ "It is part of this cycle of type aliases:",
                D.cycle 4 name others,
                D.reflow $
                  "You need to convert at least one of these type aliases into a `type`.",
                D.link
                  "Note"
                  "Read"
                  "recursive-alias"
                  "to learn why this `type` vs `type alias` distinction matters. It is subtle but important!"
              ]
          )

aliasToUnionDoc :: Name.Name -> [Name.Name] -> Src.Type -> Doc
aliasToUnionDoc name args tipe =
  D.vcat
    [ D.dullyellow $
        "type" <+> D.fromName name <+> (foldr (<+>) "=" (map D.fromName args)),
      D.green $
        D.indent 4 (D.fromName name),
      D.dullyellow $
        D.indent 8 (RT.srcToDoc RT.App tipe)
    ]

-- | The part of an extern's type that does not cross, and why (@m1b-extern.md@
-- §H13, D192, D201, D203).
externProblem :: Extern.Problem -> [D.Doc]
externProblem problem =
  case problem of
    Extern.DoesNotCross tipe ->
      [ D.indent 4 (coreType tipe),
        D.reflow
          "Only JavaScript's own values cross an extern: the number types, `Bool`, `Char`,\
          \ `String`, `Bytes`, an `Array` of those, an `Extern.Handle`, a type variable, and a\
          \ function passed in. A record or a custom type is built on the Geng side, by a\
          \ function the extern is handed and calls."
      ]
    Extern.UnitArgument ->
      [ D.reflow
          "It takes a `{}`, which an implementation has nothing to do with. A Task is\
          \ already run only when it is performed, so leave the argument out."
      ]
    Extern.FunctionPosition tipe ->
      [ D.indent 4 (coreType tipe),
        D.reflow
          "A function crosses only as an argument, and its own arguments and result have to\
          \ cross as values. An extern cannot return a function, and a function passed in\
          \ cannot return a Task."
      ]
    Extern.NeverPosition ->
      [ D.reflow
          "`Never` can only be a Task's error type, where it says the implementation never\
          \ fails."
      ]

-- | An error names a module the reader can import. A @Task@'s type is declared
-- in the unexposed @Task.Internal@ (@m1b-source.md@ §SO11), and nobody writes
-- that: what the source said was @Task@, so that is what this prints.
coreType :: Core.Type -> D.Doc
coreType tipe =
  D.fromChars (LChar8.unpack (B.toLazyByteString (Pretty.typeToBuilder Pretty.defaultOptions (asWritten tipe))))

asWritten :: Core.Type -> Core.Type
asWritten tipe =
  case tipe of
    Core.TVar _ -> tipe
    Core.TCon (Core.QualName home name) args
      | home == ModuleName.taskInternal ->
          Core.TCon (Core.QualName ModuleName.taskModule name) (map asWritten args)
      | otherwise -> Core.TCon (Core.QualName home name) (map asWritten args)
    Core.TFun args result -> Core.TFun (map asWritten args) (asWritten result)
    Core.TRecord fields ext -> Core.TRecord [(f, asWritten t) | (f, t) <- fields] ext
    Core.TForall vars constraints body -> Core.TForall vars constraints (asWritten body)

placeText :: RefinementPlace -> String
placeText place =
  case place of
    InAlias -> "it is in a type alias"
    InConstructor -> "it is a variant's argument"
    InMethod -> "it is in a class method's signature"
    InInstance -> "it is in an instance's head"
    InAnnotation -> "it is in an expression's annotation"
    InExtern -> "it is in an extern's signature"
    InTypeArgument -> "it is an argument of a type"
    InRecordField -> "it is a record's field"

placeHint :: RefinementPlace -> String
placeHint place =
  case place of
    InAlias -> "and a type alias is refined only as the whole of its body, `type alias Nat = (n : Int where 0 <= n)` (D867)."
    InRecordField -> "and a record's field is refined by a predicate after its type, `index : Int where 0 <= index` (Dnene15)."
    InAnnotation -> "and a refined expression annotation waits until programs show it is wanted (D816)."
    InTypeArgument -> "where it names a value the function takes or gives; an argument of a type is no such value, but for an `Array`'s, an `Array.Builder`'s or a `Set`'s element, a `Maybe`'s payload, a `Result`'s `Ok` or a `Dict`'s key or value at a signature's argument or result, `Array (c : Int where 0 <= c)`, or at a field of a record alias with no parameters (Dgmk28, Dgmk29, Dgmk35)."
    _ -> "and this is not one."

commaList :: [String] -> String
commaList items =
  case reverse items of
    [] -> ""
    [one] -> one
    final : rest -> List.intercalate ", " (reverse rest) ++ " and " ++ final

measureProblem :: MeasureRule -> String
measureProblem rule =
  case rule of
    MeasureArgument -> "it does not take one argument by name:"
    MeasureNotOwnType -> "the type it measures is not declared in this module:"
    MeasureAnswer -> "it does not answer an `Int` or a `Bool`:"
    MeasureTerm -> "this is not something a refinement can say:"
    MeasureRecursion -> "it calls itself here:"

measureRuleText :: MeasureRule -> String
measureRuleText rule =
  case rule of
    MeasureArgument ->
      "A measure takes one argument, named in its definition, `size tree = ...`, so that the checker can read its body with that argument's value."
    MeasureNotOwnType ->
      "A measure is declared in the module of the type it measures, a custom type or a record alias, so that what it says is known wherever that type is matched."
    MeasureAnswer ->
      "A measure answers an `Int`, which a refinement compares, or a `Bool`, which is a condition."
    MeasureTerm ->
      "A measure's body is one `when` over its argument whose every branch is a refinement's term, or such a term over the argument itself: an `Int`, `True`, `False`, a name the pattern binds or its field, a measure applied to one, `not`, and the arithmetic and comparisons a refinement may use."
    MeasureRecursion ->
      "A measure may not call itself yet: a recursive measure, a tree's size, is a later step."

-- | An exposing list as words to fill a line with: @(a,@ @b,@ @C(..))@.
listed :: [String] -> [String]
listed names =
  case names of
    [] -> ["()"]
    [only] -> ["(" ++ only ++ ")"]
    first : rest ->
      ("(" ++ first ++ ",") : map (++ ",") (init rest) ++ [last rest ++ ")"]
