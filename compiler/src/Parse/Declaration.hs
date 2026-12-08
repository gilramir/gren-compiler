-- Temporary while implementing gren format
{-# OPTIONS_GHC -Wno-unused-do-bind #-}
{-# OPTIONS_GHC -Wno-unused-local-binds #-}
{-# OPTIONS_GHC -Wno-unused-matches #-}

module Parse.Declaration
  ( Decl (..),
    declaration,
    infix_,
  )
where

import AST.Source qualified as Src
import AST.SourceComments qualified as SC
import AST.Utils.Binop qualified as Binop
import Data.List qualified as List
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Name qualified as Name
import Gren.String qualified as ES
import Parse.Expression qualified as Expr
import Parse.Keyword qualified as Keyword
import Parse.Number qualified as Number
import Parse.Pattern qualified as Pattern
import Parse.Primitives hiding (State)
import Parse.Primitives qualified as P
import Parse.Space qualified as Space
import Parse.String qualified as String
import Parse.Symbol qualified as Symbol
import Parse.Type qualified as Type
import Parse.Variable qualified as Var
import Reporting.Annotation qualified as A
import Reporting.Error.Syntax qualified as E

-- DECLARATION

data Decl
  = Value (Maybe Src.DocComment) (A.Located Src.Value)
  | -- | A value declaration under @\@capability@ (D258, @m1b-source.md@
    -- §SO12.4): an ordinary value, and a name "Parse.Module" collects.
    Capability (Maybe Src.DocComment) (A.Located Src.Value)
  | -- | A value declaration under @\@inline@ (D545, geng-lang
    -- @m3-bytes-access.md@ §BA13): an ordinary value, and a name "Parse.Module"
    -- collects for the inliner. Only @core@ may write one, which
    -- canonicalization checks, as it does for @\@prim@.
    Inline (Maybe Src.DocComment) (A.Located Src.Value)
  | -- | A value declaration under @\@measure@ (geng-lang @m4-refine-t1.md@
    -- TO14, Dnene17): an ordinary value, and a name "Parse.Module" collects;
    -- canonicalization holds it to a measure's rules. With its declaration's
    -- text, which the documentation keeps (review-2026-11-21 R17).
    Measure (Maybe Src.DocComment) (A.Located Src.Value) String
  | -- | A value declaration under @\@candidate@ (geng-lang
    -- @m4-refine-wrap.md@ §WR11, Dgmk11): an ordinary value, and a name
    -- "Parse.Module" collects; canonicalization holds it to a candidate's
    -- rules, and the checker asks its refinements without requiring them.
    Candidate (Maybe Src.DocComment) (A.Located Src.Value)
  | -- | A custom type under @\@affine@ (geng-lang @m4-own.md@ D921): an
    -- ordinary custom type, and a name "Parse.Module" collects for Core.
    Affine (Maybe Src.DocComment) (A.Located Src.Union)
  | Class (Maybe Src.DocComment) (A.Located Src.Class)
  | Instance (Maybe Src.DocComment) (A.Located Src.Instance)
  | Union (Maybe Src.DocComment) (A.Located Src.Union)
  | Alias (Maybe Src.DocComment) (A.Located Src.Alias)
  | TopLevelComments (NonEmpty Src.Comment)
  deriving (Show)

declaration :: Space.Parser E.Decl (Decl, [Src.Comment])
declaration =
  do
    maybeDocs <- chompDocComment
    attribute <- chompAttribute
    start <- getPosition
    case attribute of
      Just (Derive classes) ->
        -- `@derive` says which classes an abstract type derives (D53,
        -- `classes.md` §8.1), so the declaration it is attached to has to be a
        -- custom type. Anything else is a misplaced attribute rather than a
        -- declaration that quietly ignores it. The fallback only fires when
        -- `type` is absent, so a real error *inside* the type declaration is
        -- still reported as itself.
        oneOf
          E.DeclStart
          [ typeDecl maybeDocs start classes,
            attributeNotOnCustomType
          ]
      Just (Prim primName) ->
        -- No fallback list: `@prim` is followed by an annotation and nothing
        -- else, so an error inside one is that error rather than "this is not
        -- a primitive declaration".
        primDecl maybeDocs start primName
      Just (Extern first) ->
        externDecl maybeDocs first
      Just CapabilityAttribute ->
        -- A capability is minted by an ordinary value (D258), so what follows
        -- is a value declaration and nothing else, and it is annotated: it is
        -- a package's published way to obtain a capability, and its type is
        -- what a reader learns that from.
        do
          ((decl, comments), end) <- valueDecl maybeDocs start
          case decl of
            Value docs value@(A.At _ (Src.Value _ _ _ (Just _) _)) ->
              return ((Capability docs value, comments), end)
            _ ->
              capabilityNeedsAnnotation start
      Just InlineAttribute ->
        -- What follows is an annotated value declaration and nothing else, as
        -- after `@capability` (the formatter lays the attribute out with the
        -- annotation); anything else is a misplaced attribute, as `@derive` on
        -- something other than a custom type is.
        oneOf
          E.DeclStart
          [ do
              ((decl, comments), end) <- valueDecl maybeDocs start
              case decl of
                Value docs value@(A.At _ (Src.Value _ _ _ (Just _) _)) -> return ((Inline docs value, comments), end)
                _ -> inlineNotOnValue start,
            inlineNotOnValue start
          ]
      Just MeasureAttribute ->
        -- An annotated value and nothing else, as after `@inline`: a
        -- measure's annotation says what it measures and what it answers.
        oneOf
          E.DeclStart
          [ do
              ((decl, comments), end, source) <- Type.withSource (valueDecl maybeDocs start)
              case decl of
                Value docs value@(A.At _ (Src.Value _ _ _ (Just _) _)) -> return ((Measure docs value source, comments), end)
                _ -> measureNotOnValue start,
            measureNotOnValue start
          ]
      Just CandidateAttribute ->
        -- An annotated value and nothing else, as after `@measure`: what a
        -- candidate asks is its annotation's refinements.
        oneOf
          E.DeclStart
          [ do
              ((decl, comments), end) <- valueDecl maybeDocs start
              case decl of
                Value docs value@(A.At _ (Src.Value _ _ _ (Just _) _)) -> return ((Candidate docs value, comments), end)
                _ -> candidateNotOnValue start,
            candidateNotOnValue start
          ]
      Just AffineAttribute ->
        -- A custom type and nothing else (D944): a record is affine by its
        -- fields, so a type alias has nothing to declare, and a value is not a
        -- type.
        oneOf
          E.DeclStart
          [ do
              ((decl, comments), end) <- typeDecl maybeDocs start []
              case decl of
                Union docs union -> return ((Affine docs union, comments), end)
                _ -> affineNotOnCustomType start,
            affineNotOnCustomType start
          ]
      Nothing ->
        oneOf
          E.DeclStart
          [ typeDecl maybeDocs start [],
            classDecl maybeDocs start,
            instanceDecl maybeDocs start,
            valueDecl maybeDocs start
          ]

-- ATTRIBUTES

-- | The attributes the language has: @\@derive(Eq, Ord, Inspect)@ on a custom
-- type (D53, `classes.md` §8.1), @\@prim("i32_add")@ on an annotation
-- (`core.md` C13), and @\@extern@ and @\@externPure@ on an annotation (`ffi.md`
-- F1, `m1b-extern.md` §H8 step 2). An attribute follows the doc comment and
-- precedes the declaration, which is the order Rust and Gren's own doc comments
-- already read in.
data Attribute
  = Derive [A.Located Name.Name]
  | Prim (A.Located Name.Name)
  | Extern Src.ExternImpl
  | -- | @\@capability@, bare, on a value that mints a capability (D258): only
    -- the application and the declaring package may refer to it.
    CapabilityAttribute
  | -- | @\@inline@, bare, on a value in @core@ that the inliner opens whatever
    -- its size (D545).
    InlineAttribute
  | -- | @\@affine@, bare, on a custom type whose values are used at most once
    -- (geng-lang @m4-own.md@ D921).
    AffineAttribute
  | -- | @\@measure@, bare, on a value a refinement's predicate may call
    -- (geng-lang @m4-refine-t1.md@ TO14).
    MeasureAttribute
  | -- | @\@candidate@, bare, on a value whose refinements are asked of the
    -- checker and not required (geng-lang @m4-refine-wrap.md@ §WR11).
    CandidateAttribute

chompAttribute :: Parser E.Decl (Maybe Attribute)
chompAttribute =
  oneOfWithFallback
    [ inContext E.DeclAttribute (word1 0x40 {-\@-} E.DeclStart) $
        do
          name <- Var.lower E.AttributeName
          nameEnd <- getPosition
          if name == Name.fromChars "derive"
            then Just . Derive <$> chompDeriveArgs
            else if name == Name.fromChars "capability"
            then Just CapabilityAttribute <$ chompBareAttributeEnd
            else if name == Name.fromChars "inline"
            then Just InlineAttribute <$ chompBareAttributeEnd
            else if name == Name.fromChars "affine"
            then Just AffineAttribute <$ chompBareAttributeEnd
            else if name == Name.fromChars "measure"
            then Just MeasureAttribute <$ chompBareAttributeEnd
            else if name == Name.fromChars "candidate"
            then Just CandidateAttribute <$ chompBareAttributeEnd
            else
              if name == Name.fromChars "prim"
                then Just . Prim <$> chompPrimArg
                else case externPurity name of
                  Just isPure -> Just . Extern <$> chompExternArgs isPure
                  Nothing -> attributeUnknown name nameEnd
    ]
    Nothing

-- | The end of an attribute with no arguments: the declaration starts on the
-- next fresh line, as it does after every other attribute.
chompBareAttributeEnd :: Parser E.Attribute ()
chompBareAttributeEnd =
  do
    Space.chomp E.AttributeSpace
    Space.checkFreshLine E.AttributeIndentDecl

chompDeriveArgs :: Parser E.Attribute [A.Located Name.Name]
chompDeriveArgs =
  do
    Space.chompAndCheckIndent E.AttributeSpace E.AttributeIndentOpen
    word1 0x28 {-(-} E.AttributeOpen
    Space.chompAndCheckIndent E.AttributeSpace E.AttributeIndentClass
    classes <- chompDeriveClasses []
    Space.chomp E.AttributeSpace
    Space.checkFreshLine E.AttributeIndentDecl
    return classes

-- | The primitive's name, as a string literal: @\@prim("i32_add")@.
--
-- A string rather than a bare word because @i32_add@ is not an identifier —
-- Gren names have no underscores — and inventing a second lexical class for
-- the inside of one attribute would be worse than quoting it. The compiler
-- checks the name against `Core.Prim`'s table at canonicalization, so a typo
-- is caught there rather than here.
chompPrimArg :: Parser E.Attribute (A.Located Name.Name)
chompPrimArg =
  do
    Space.chompAndCheckIndent E.AttributeSpace E.AttributeIndentOpen
    word1 0x28 {-(-} E.AttributeOpen
    Space.chompAndCheckIndent E.AttributeSpace E.AttributeIndentPrimName
    name <- addLocation (chompPrimName)
    Space.chompAndCheckIndent E.AttributeSpace E.AttributeIndentEnd
    word1 0x29 {-)-} E.AttributeEnd
    Space.chomp E.AttributeSpace
    Space.checkFreshLine E.AttributeIndentDecl
    return name

chompPrimName :: Parser E.Attribute Name.Name
chompPrimName =
  do
    (str, _) <- String.string E.AttributePrimName E.AttributePrimString
    return (Name.fromChars (ES.toChars str))

-- EXTERN ATTRIBUTES

-- | Whether an attribute's name is one of the two extern spellings, and which.
-- `syntax.md` S2 spells purity differently on purpose, so it is greppable.
externPurity :: Name.Name -> Maybe Bool
externPurity name
  | name == Name.fromChars "extern" = Just False
  | name == Name.fromChars "externPure" = Just True
  | otherwise = Nothing

-- | @(js, "geng_time", "now")@: a language, then its names as strings.
--
-- How many strings a language takes is D77's table, and canonicalization's
-- business: `js` and `erlang` take a module and a name, `c` a symbol.
chompExternArgs :: Bool -> Parser E.Attribute Src.ExternImpl
chompExternArgs isPure =
  do
    Space.chompAndCheckIndent E.AttributeSpace E.AttributeIndentOpen
    word1 0x28 {-(-} E.AttributeOpen
    Space.chompAndCheckIndent E.AttributeSpace E.AttributeIndentLanguage
    language <- addLocation (Var.lower E.AttributeLanguage)
    Space.chompAndCheckIndent E.AttributeSpace E.AttributeIndentEnd
    names <- chompExternNames []
    Space.chomp E.AttributeSpace
    Space.checkFreshLine E.AttributeIndentDecl
    return (Src.ExternImpl isPure language names)

chompExternNames :: [A.Located ES.String] -> Parser E.Attribute [A.Located ES.String]
chompExternNames revNames =
  oneOf
    E.AttributeEnd
    [ do
        word1 0x2C {-,-} E.AttributeEnd
        Space.chompAndCheckIndent E.AttributeSpace E.AttributeIndentExternName
        name <- addLocation (fst <$> String.string E.AttributeExternName E.AttributePrimString)
        Space.chompAndCheckIndent E.AttributeSpace E.AttributeIndentEnd
        chompExternNames (name : revNames),
      do
        word1 0x29 {-)-} E.AttributeEnd
        return (reverse revNames)
    ]

-- | The rest of an extern declaration: any further @\@extern@ rows, one per
-- language, and then the annotation, exactly as 'primDecl' reads it.
externDecl :: Maybe Src.DocComment -> Src.ExternImpl -> Space.Parser E.Decl (Decl, [Src.Comment])
externDecl maybeDocs first =
  do
    impls <- chompMoreExterns [first]
    start <- getPosition
    name <- Var.lower E.DeclStart
    nameEnd <- getPosition
    specialize (E.DeclDef name) $
      do
        commentsBeforeColon <- Space.chompAndCheckIndent E.DeclDefSpace E.DeclDefIndentEquals
        word1 0x3A {-:-} E.DeclDefEquals
        commentsAfterColon <- Space.chompAndCheckIndent E.DeclDefSpace E.DeclDefIndentType
        -- `Type.expression`, as for a primitive: an extern is never
        -- constrained, since there is no witness a host function could be
        -- handed.
        ((tipe, commentsAfterTipe), end) <- specialize E.DeclDefType Type.expression
        -- A Geng body is optional (D222): a definition of the same name on the
        -- next fresh line. `lookAhead` reads the name and throws the reading
        -- away, so a following declaration with another name is left whole.
        hasBody <- oneOfWithFallback [lookAhead (definitionAhead name) >> return True] False
        if hasBody
          then do
            defName <- chompMatchingName name
            commentsAfterMatchingName <- Space.chompAndCheckIndent E.DeclDefSpace E.DeclDefIndentEquals
            let tipeComments = SC.ValueTypeComments commentsBeforeColon commentsAfterColon commentsAfterTipe
            let annotation = Src.Annotation Nothing tipe tipeComments
            ((decl, commentsAfterDef), defEnd) <- chompDefArgsAndBody maybeDocs start defName (Just annotation) [] commentsAfterMatchingName
            case decl of
              Value docs (A.At region (Src.Value _ args geng _ comments)) ->
                let body = A.At (A.Region start nameEnd) (Src.Extern impls (Just geng))
                    value = Src.Value (A.at start nameEnd name) args body (Just annotation) comments
                 in return ((Value docs (A.At region value), commentsAfterDef), defEnd)
              _ ->
                error "Parse.Declaration.externDecl: a definition parsed as something else"
          else do
            let tipeComments = SC.ValueTypeComments commentsBeforeColon commentsAfterColon []
            let annotation = Src.Annotation Nothing tipe tipeComments
            let body = A.At (A.Region start nameEnd) (Src.Extern impls Nothing)
            let value = Src.Value (A.at start nameEnd name) [] body (Just annotation) (SC.ValueComments [] [] [])
            return ((Value maybeDocs (A.at start end value), commentsAfterTipe), end)

-- | Whether the next thing is the start of a definition of @name@: on a fresh
-- line, the same name. Only ever run under 'lookAhead'.
definitionAhead :: Name.Name -> Parser E.DeclDef ()
definitionAhead name =
  do
    Space.checkFreshLine E.DeclDefNameRepeat
    _ <- chompMatchingName name
    return ()

-- | Further attribute rows under an @\@extern@, which may only be externs.
chompMoreExterns :: [Src.ExternImpl] -> Parser E.Decl [Src.ExternImpl]
chompMoreExterns revImpls =
  oneOfWithFallback
    [ inContext E.DeclAttribute (word1 0x40 {-\@-} E.DeclStart) $
        do
          name <- Var.lower E.AttributeName
          nameEnd <- getPosition
          case externPurity name of
            Just isPure ->
              do
                impl <- chompExternArgs isPure
                return (Just impl)
            Nothing ->
              attributeNotExtern name nameEnd
    ]
    Nothing
    >>= \more ->
      case more of
        Just impl -> chompMoreExterns (impl : revImpls)
        Nothing -> return (reverse revImpls)

attributeNotExtern :: Name.Name -> A.Position -> Parser E.Attribute a
attributeNotExtern name (A.Position row col) =
  P.Parser $ \_ _ _ cerr _ -> cerr row col (E.AttributeAfterExtern name)

attributeNotOnCustomType :: Space.Parser E.Decl (Decl, [Src.Comment])
attributeNotOnCustomType =
  P.Parser $ \(P.State _ _ _ _ row col) _ _ cerr _ ->
    cerr row col (E.DeclAttribute (E.AttributeNotOnCustomType row col))

capabilityNeedsAnnotation :: A.Position -> Space.Parser E.Decl (Decl, [Src.Comment])
capabilityNeedsAnnotation (A.Position row col) =
  P.Parser $ \_ _ _ cerr _ ->
    cerr row col (E.DeclAttribute (E.AttributeCapabilityAnnotation row col))

affineNotOnCustomType :: A.Position -> Space.Parser E.Decl (Decl, [Src.Comment])
affineNotOnCustomType (A.Position row col) =
  P.Parser $ \_ _ _ cerr _ ->
    cerr row col (E.DeclAttribute (E.AttributeAffineNotOnCustomType row col))

candidateNotOnValue :: A.Position -> Space.Parser E.Decl (Decl, [Src.Comment])
candidateNotOnValue (A.Position row col) =
  P.Parser $ \_ _ _ cerr _ ->
    cerr row col (E.DeclAttribute (E.AttributeCandidateNotOnValue row col))

measureNotOnValue :: A.Position -> Space.Parser E.Decl (Decl, [Src.Comment])
measureNotOnValue (A.Position row col) =
  P.Parser $ \_ _ _ cerr _ ->
    cerr row col (E.DeclAttribute (E.AttributeMeasureNotOnValue row col))

inlineNotOnValue :: A.Position -> Space.Parser E.Decl (Decl, [Src.Comment])
inlineNotOnValue (A.Position row col) =
  P.Parser $ \_ _ _ cerr _ ->
    cerr row col (E.DeclAttribute (E.AttributeInlineNotOnValue row col))

attributeUnknown :: Name.Name -> A.Position -> Parser E.Attribute a
attributeUnknown name (A.Position row col) =
  P.Parser $ \_ _ _ cerr _ -> cerr row col (E.AttributeUnknown name)

chompDeriveClasses :: [A.Located Name.Name] -> Parser E.Attribute [A.Located Name.Name]
chompDeriveClasses revClasses =
  do
    class_ <- addLocation (Var.upper E.AttributeClass)
    Space.chompAndCheckIndent E.AttributeSpace E.AttributeIndentEnd
    oneOf
      E.AttributeEnd
      [ do
          word1 0x2C {-,-} E.AttributeEnd
          Space.chompAndCheckIndent E.AttributeSpace E.AttributeIndentClass
          chompDeriveClasses (class_ : revClasses),
        do
          word1 0x29 {-)-} E.AttributeEnd
          return (reverse (class_ : revClasses))
      ]

-- DOC COMMENT

chompDocComment :: Parser E.Decl (Maybe Src.DocComment)
chompDocComment =
  oneOfWithFallback
    [ do
        docComment <- Space.docComment E.DeclStart E.DeclSpace
        Space.chomp E.DeclSpace
        Space.checkFreshLine E.DeclFreshLineAfterDocComment
        return (Just docComment)
    ]
    Nothing

-- DEFINITION and ANNOTATION

valueDecl :: Maybe Src.DocComment -> A.Position -> Space.Parser E.Decl (Decl, [Src.Comment])
valueDecl maybeDocs start =
  do
    name <- Var.lower E.DeclStart
    end <- getPosition
    specialize (E.DeclDef name) $
      do
        commentsAfterName <- Space.chompAndCheckIndent E.DeclDefSpace E.DeclDefIndentEquals
        oneOf
          E.DeclDefEquals
          [ do
              word1 0x3A {-:-} E.DeclDefEquals
              let commentsBeforeColon = commentsAfterName
              commentsAfterColon <- Space.chompAndCheckIndent E.DeclDefSpace E.DeclDefIndentType
              ((maybeContext, tipe, commentsAfterTipe), _) <- specialize E.DeclDefType Type.annotation
              Space.checkFreshLine E.DeclDefNameRepeat
              defName <- chompMatchingName name
              commentsAfterMatchingName <- Space.chompAndCheckIndent E.DeclDefSpace E.DeclDefIndentEquals
              let tipeComments = SC.ValueTypeComments commentsBeforeColon commentsAfterColon commentsAfterTipe
              chompDefArgsAndBody maybeDocs start defName (Just (Src.Annotation maybeContext tipe tipeComments)) [] commentsAfterMatchingName,
            chompDefArgsAndBody maybeDocs start (A.at start end name) Nothing [] commentsAfterName
          ]

chompDefArgsAndBody :: Maybe Src.DocComment -> A.Position -> A.Located Name.Name -> Maybe Src.Annotation -> [([Src.Comment], Src.Pattern)] -> [Src.Comment] -> Space.Parser E.DeclDef (Decl, [Src.Comment])
chompDefArgsAndBody maybeDocs start name tipe revArgs commentsBefore =
  oneOf
    E.DeclDefEquals
    [ do
        arg <- specialize E.DeclDefArg Pattern.term
        commentsAfterArg <- Space.chompAndCheckIndent E.DeclDefSpace E.DeclDefIndentEquals
        chompDefArgsAndBody maybeDocs start name tipe ((commentsBefore, arg) : revArgs) commentsAfterArg,
      do
        word1 0x3D {-=-} E.DeclDefEquals
        commentsAfterEquals <- Space.chompAndCheckIndent E.DeclDefSpace E.DeclDefIndentBody
        ((body, commentsAfter), end) <- specialize E.DeclDefBody Expr.expression
        let (commentsAfterBody, commentsAfterDef) = List.span (A.isIndentedMoreThan 1) commentsAfter
        let comments = SC.ValueComments commentsBefore commentsAfterEquals commentsAfterBody
        let value = Src.Value name (reverse revArgs) body tipe comments
        let avalue = A.at start end value
        return ((Value maybeDocs avalue, commentsAfterDef), end)
    ]

chompMatchingName :: Name.Name -> Parser E.DeclDef (A.Located Name.Name)
chompMatchingName expectedName =
  let (P.Parser parserL) = Var.lower E.DeclDefNameRepeat
   in P.Parser $ \state@(P.State _ _ _ _ sr sc) cok eok cerr eerr ->
        let cokL name newState@(P.State _ _ _ _ er ec) =
              if expectedName == name
                then cok (A.At (A.Region (A.Position sr sc) (A.Position er ec)) name) newState
                else cerr sr sc (E.DeclDefNameMatch name)

            eokL name newState@(P.State _ _ _ _ er ec) =
              if expectedName == name
                then eok (A.At (A.Region (A.Position sr sc) (A.Position er ec)) name) newState
                else eerr sr sc (E.DeclDefNameMatch name)
         in parserL state cokL eokL cerr eerr

-- | @\@prim("i32_add")@ and the annotation under it (`core.md` C13).
--
-- A primitive declaration is an annotation with no equation: the body is the
-- primitive, and an author writing one out would be writing down the thing the
-- attribute has already named. What this builds is therefore an ordinary
-- `Src.Value` whose body is `Src.Prim` -- see that constructor for why a
-- primitive is a value rather than a declaration of its own.
--
-- Nothing here says the module is in `core`, or that the name is one the
-- compiler knows. Both are canonicalization's (`Canonicalize.Expression`),
-- because both are questions about the package and the primitive table rather
-- than about the shape of the source.
primDecl :: Maybe Src.DocComment -> A.Position -> A.Located Name.Name -> Space.Parser E.Decl (Decl, [Src.Comment])
primDecl maybeDocs start primName =
  do
    name <- Var.lower E.DeclStart
    nameEnd <- getPosition
    specialize (E.DeclDef name) $
      do
        commentsBeforeColon <- Space.chompAndCheckIndent E.DeclDefSpace E.DeclDefIndentEquals
        word1 0x3A {-:-} E.DeclDefEquals
        commentsAfterColon <- Space.chompAndCheckIndent E.DeclDefSpace E.DeclDefIndentType
        -- `Type.expression` and not `Type.annotation`: a primitive is never
        -- constrained, so `@prim("i32_add") add : Num a => a -> a -> a` is not
        -- a type error to be found later but a sentence the language does not
        -- have. The second parser (D86) reads the same shape.
        ((tipe, commentsAfterTipe), end) <- specialize E.DeclDefType Type.expression
        let tipeComments = SC.ValueTypeComments commentsBeforeColon commentsAfterColon []
        let annotation = Src.Annotation Nothing tipe tipeComments
        let body = A.At (A.toRegion primName) (Src.Prim primName)
        let value = Src.Value (A.at start nameEnd name) [] body (Just annotation) (SC.ValueComments [] [] [])
        return ((Value maybeDocs (A.at start end value), commentsAfterTipe), end)

-- CLASS DECLARATIONS

-- | @class Eq a where@ and the annotations under it, or @class Num a@ alone.
--
-- `class` is a contextual keyword (D117), so this has to establish that the
-- declaration really is one before committing to it: `class` followed by an
-- upper-case name is a class, and `class` followed by anything else is a value
-- named `class`, which `Html.Attributes` and `Svg.Attributes` both are. The
-- test is the whole head, read once under `lookAhead` and then read again for
-- real, which is the same shape `Parse.Type.annotation` uses and for the same
-- reason.
--
-- __The body is optional__ (D133). A class with no methods is not a degenerate
-- case to be tolerated: `classes.md` §1.2's closed classes have none — their
-- membership is a table in "Type.Class" and there is nothing for an instance to
-- implement — and `core` has to be able to write `class Num a` for the
-- constraint to be nameable at all. §1.2 writes it that way itself.
--
-- The same `lookAhead` does the work again: `where` is read once without
-- committing, so a declaration that has no body ends at its variable and the
-- space after it belongs to whatever comes next. Its cost is the same one
-- §G14 already pays -- a misindented `where` is now "no body" rather than an
-- indentation error.
classDecl :: Maybe Src.DocComment -> A.Position -> Space.Parser E.Decl (Decl, [Src.Comment])
classDecl maybeDocs start =
  do
    _ <- lookAhead classDeclAhead
    inContext E.DeclClass (Keyword.class_ E.DeclStart) $
      do
        commentsAfterKeyword <- Space.chompAndCheckIndent E.ClassSpace E.ClassIndentName
        name <- addLocation (Var.upper E.ClassName)
        commentsAfterName <- Space.chompAndCheckIndent E.ClassSpace E.ClassIndentVar
        var@(A.At (A.Region _ varEnd) _) <- addLocation (Var.lower E.ClassVar)
        hasBody <- oneOfWithFallback [lookAhead classBodyAhead >> return True] False
        ((methods, commentsAfterVar, commentsAfterWhere, commentsAfter), end) <-
          if hasBody
            then do
              afterVar <- Space.chompAndCheckIndent E.ClassSpace E.ClassIndentWhere
              Keyword.where_ E.ClassWhere
              afterWhere <- Space.chompAndCheckIndent E.ClassSpace E.ClassIndentBody
              ((ms, after), bodyEnd) <-
                withIndent $
                  do
                    ((method, commentsAfterMethod), methodEnd) <- chompClassMethod []
                    chompClassMethods (NonEmpty.singleton method) commentsAfterMethod methodEnd
              return ((ms, afterVar, afterWhere, after), bodyEnd)
            else do
              -- `Space.chomp` rather than `chompAndCheckIndent`: a declaration
              -- consumes the whitespace after it and hands back the comments in
              -- it, and what follows this one starts in column 1.
              after <- Space.chomp E.ClassSpace
              return (([], [], [], after), varEnd)
        let comments = SC.ClassComments commentsAfterKeyword commentsAfterName commentsAfterVar commentsAfterWhere
        let class_ = A.at start end (Src.Class name var methods comments)
        return ((Class maybeDocs class_, commentsAfter), end)

-- | `class` and then an upper-case name, consumed and thrown away by
-- `lookAhead` so that only a real class declaration commits.
classDeclAhead :: Parser E.Decl ()
classDeclAhead =
  do
    Keyword.class_ E.DeclStart
    Space.chompAndCheckIndent E.DeclSpace E.DeclStart
    _ <- Var.upper E.DeclStart
    return ()

-- | `where`, after the class variable, read without committing so that a class
-- with no body is not an indentation error.
classBodyAhead :: Parser E.DeclClass ()
classBodyAhead =
  do
    _ <- Space.chompAndCheckIndent E.ClassSpace E.ClassIndentWhere
    Keyword.where_ E.ClassWhere

chompClassMethods :: NonEmpty Src.ClassMethod -> [Src.Comment] -> A.Position -> Space.Parser E.DeclClass ([Src.ClassMethod], [Src.Comment])
chompClassMethods methods@(lastMethod :| rest) commentsBefore end =
  oneOfWithFallback
    [ do
        Space.checkAligned E.ClassMethodAlignment
        ((method, commentsAfter), newEnd) <- chompClassMethod commentsBefore
        chompClassMethods (NonEmpty.cons method methods) commentsAfter newEnd
    ]
    ( let (commentsAfterLastMethod, commentsAfter) = List.span (A.isIndentedMoreThan 1) commentsBefore
       in ((reverse (withTrailingComments lastMethod commentsAfterLastMethod : rest), commentsAfter), end)
    )

-- | The comments after the last method belong to it when they are indented
-- under the class, and to whatever follows the declaration when they are not
-- -- the same split `chompVariants` makes for a custom type's last variant.
withTrailingComments :: Src.ClassMethod -> [Src.Comment] -> Src.ClassMethod
withTrailingComments (commentsBefore, doc, name, Src.Annotation context tipe typeComments) trailing =
  ( commentsBefore,
    doc,
    name,
    Src.Annotation context tipe typeComments {SC._afterValueType = trailing}
  )

chompClassMethod :: [Src.Comment] -> Space.Parser E.DeclClass (Src.ClassMethod, [Src.Comment])
chompClassMethod commentsBefore =
  do
    -- a method's own doc comment, on the rows above its name and at its
    -- column (geng-lang @geng-doc.md@ Dnene128): the alignment check keeps
    -- a declaration in column 1 after a stray doc from becoming a method
    doc <-
      oneOfWithFallback
        [ do
            d <- Space.docComment E.ClassMethodName E.ClassSpace
            _ <- Space.chomp E.ClassSpace
            Space.checkAligned E.ClassMethodAlignment
            return (Just d)
        ]
        Nothing
    name@(A.At _ methodName) <- addLocation (Var.lower E.ClassMethodName)
    commentsAfterName <- Space.chompAndCheckIndent E.ClassSpace E.ClassIndentMethodColon
    word1 0x3A {-:-} E.ClassMethodColon
    commentsAfterColon <- Space.chompAndCheckIndent E.ClassSpace E.ClassIndentMethodType
    ((maybeContext, tipe, commentsAfterTipe), end) <- specialize (E.ClassMethodType methodName) Type.annotation
    let typeComments = SC.ValueTypeComments commentsAfterName commentsAfterColon []
    return (((commentsBefore, doc, name, Src.Annotation maybeContext tipe typeComments), commentsAfterTipe), end)

-- INSTANCE DECLARATIONS

-- | @instance Eq a => Eq (Array a) where@ and the definitions under it.
--
-- The head is parsed by `Type.annotation`, which is not a shortcut: an
-- instance head *is* an annotation's shape — an optional context and then a
-- type — and `Eq (Array a)` is a type expression whether or not `Eq` turns out
-- to name a class. Asking the parser to split it into a class and an argument
-- would be asking it a question only the environment can answer, and the
-- resolver would have to ask it again.
--
-- `instance` is contextual (D117), so the same `lookAhead` guard `classDecl`
-- uses applies here.
instanceDecl :: Maybe Src.DocComment -> A.Position -> Space.Parser E.Decl (Decl, [Src.Comment])
instanceDecl maybeDocs start =
  do
    _ <- lookAhead instanceDeclAhead
    inContext E.DeclInstance (Keyword.instance_ E.DeclStart) $
      do
        commentsAfterKeyword <- Space.chompAndCheckIndent E.InstanceSpace E.InstanceIndentHead
        ((maybeContext, head_, commentsAfterHead), _) <- specialize E.InstanceHead Type.annotation
        Keyword.where_ E.InstanceWhere
        commentsAfterWhere <- Space.chompAndCheckIndent E.InstanceSpace E.InstanceIndentBody
        ((methods, commentsAfter), end) <-
          withIndent $
            do
              ((method, commentsAfterMethod), methodEnd) <- chompInstanceMethod []
              chompInstanceMethods [method] commentsAfterMethod methodEnd
        let comments = SC.InstanceComments commentsAfterKeyword commentsAfterHead commentsAfterWhere
        let instance_ = A.at start end (Src.Instance maybeContext head_ methods comments)
        return ((Instance maybeDocs instance_, commentsAfter), end)

-- | `instance` and then the start of a head, consumed and thrown away by
-- `lookAhead` so that only a real instance declaration commits.
--
-- An unparenthesized head begins with an upper-case name, whether or not a
-- one-constraint context comes first: both `instance Eq Int` and
-- `instance Eq a => Eq (Array a)` start with `Eq`. A head with a **context of
-- two or more constraints** does not — `instance (Eq k, Eq v) => Eq (Dict k v)`
-- starts with `(` — and `(` is also how an ordinary definition of a function
-- named `instance` starts when its first argument is a parenthesized pattern.
-- The two are told apart the way `Type.annotation` tells a context from a type:
-- by reading the whole thing and looking for the `=>`, which a pattern does not
-- have. `lookAhead` throws the reading away either way, so the cost is paying
-- for the context twice on the declarations that have one.
instanceDeclAhead :: Parser E.Decl ()
instanceDeclAhead =
  do
    Keyword.instance_ E.DeclStart
    Space.chompAndCheckIndent E.DeclSpace E.DeclStart
    oneOf
      E.DeclStart
      [ do
          _ <- Var.upper E.DeclStart
          return (),
        do
          _ <- specialize (\t row col -> E.DeclInstance (E.InstanceHead t row col) row col) Type.context
          return ()
      ]

chompInstanceMethods :: [Src.InstanceMethod] -> [Src.Comment] -> A.Position -> Space.Parser E.DeclInstance ([Src.InstanceMethod], [Src.Comment])
chompInstanceMethods revMethods commentsBefore end =
  oneOfWithFallback
    [ do
        Space.checkAligned E.InstanceMethodAlignment
        ((method, commentsAfter), newEnd) <- chompInstanceMethod commentsBefore
        chompInstanceMethods (method : revMethods) commentsAfter newEnd
    ]
    ((reverse revMethods, commentsBefore), end)

chompInstanceMethod :: [Src.Comment] -> Space.Parser E.DeclInstance (Src.InstanceMethod, [Src.Comment])
chompInstanceMethod commentsBefore =
  do
    start <- getPosition
    name <- addLocation (Var.lower E.InstanceMethodName)
    commentsAfterName <- Space.chompAndCheckIndent E.InstanceSpace E.InstanceIndentMethodEquals
    chompInstanceMethodArgs start name commentsBefore [] commentsAfterName

chompInstanceMethodArgs :: A.Position -> A.Located Name.Name -> [Src.Comment] -> [([Src.Comment], Src.Pattern)] -> [Src.Comment] -> Space.Parser E.DeclInstance (Src.InstanceMethod, [Src.Comment])
chompInstanceMethodArgs start@(A.Position _ startCol) name@(A.At _ methodName) commentsBefore revArgs commentsAfterPrev =
  oneOf
    E.InstanceMethodEquals
    [ do
        arg <- specialize E.InstanceMethodArg Pattern.term
        commentsAfterArg <- Space.chompAndCheckIndent E.InstanceSpace E.InstanceIndentMethodEquals
        chompInstanceMethodArgs start name commentsBefore ((commentsAfterPrev, arg) : revArgs) commentsAfterArg,
      do
        word1 0x3D {-=-} E.InstanceMethodEquals
        commentsAfterEquals <- Space.chompAndCheckIndent E.InstanceSpace E.InstanceIndentMethodBody
        ((body, commentsAfter), end) <- specialize (E.InstanceMethodBody methodName) Expr.expression
        let (commentsAfterBody, commentsAfterMethod) = List.span (A.isIndentedMoreThan startCol) commentsAfter
        let comments = SC.ValueComments commentsAfterPrev commentsAfterEquals commentsAfterBody
        let value = A.at start end (Src.Value name (reverse revArgs) body Nothing comments)
        return (((commentsBefore, value), commentsAfterMethod), end)
    ]

-- TYPE DECLARATIONS

typeDecl :: Maybe Src.DocComment -> A.Position -> [A.Located Name.Name] -> Space.Parser E.Decl (Decl, [Src.Comment])
typeDecl maybeDocs start derives =
  inContext E.DeclType (Keyword.type_ E.DeclStart) $
    do
      commentsAfterTypeKeyword <- Space.chompAndCheckIndent E.DT_Space E.DT_IndentName
      oneOf
        E.DT_Name
        [ inContext E.DT_Alias (Keyword.alias_ E.DT_Name) $
            do
              -- A type alias is transparent, so whatever it stands for already
              -- derives structurally and `@derive` on one is the redundancy
              -- `classes.md` §8.1 calls an error rather than a no-op.
              aliasTakesNoAttribute derives
              -- TODO: use commentsAfterTypeKeyword
              Space.chompAndCheckIndent E.AliasSpace E.AliasIndentEquals
              (name, args) <- chompAliasNameToEquals
              ((tipe, commentsAfterTipe), end) <- specialize E.AliasBody Type.expression
              let alias = A.at start end (Src.Alias name args tipe)
              return ((Alias maybeDocs alias, commentsAfterTipe), end),
          specialize E.DT_Union $
            do
              (name, args, commentsAfterArgs, commentsAfterEquals) <- chompCustomNameToEquals
              ((firstDoc, firstName, firstArgs, commentsAfterFirst), firstEnd) <- Type.variant
              let firstVariant = (commentsAfterEquals, firstDoc, firstName, firstArgs, commentsAfterFirst)
              ((variants, commentsAfter), end) <- chompVariants (NonEmpty.singleton firstVariant) firstEnd
              let comments = SC.UnionComments commentsAfterTypeKeyword commentsAfterArgs
              let union = A.at start end (Src.Union name args variants derives comments)
              return ((Union maybeDocs union, commentsAfter), end)
        ]

aliasTakesNoAttribute :: [A.Located Name.Name] -> Parser E.TypeAlias ()
aliasTakesNoAttribute derives =
  case derives of
    [] ->
      P.Parser $ \state _ eok _ _ -> eok () state
    _ : _ ->
      P.Parser $ \(P.State _ _ _ _ row col) _ _ cerr _ ->
        cerr row col E.AliasTakesNoAttribute

-- TYPE ALIASES

chompAliasNameToEquals :: Parser E.TypeAlias (A.Located Name.Name, [A.Located Name.Name])
chompAliasNameToEquals =
  do
    name <- addLocation (Var.upper E.AliasName)
    Space.chompAndCheckIndent E.AliasSpace E.AliasIndentEquals
    chompAliasNameToEqualsHelp name []

chompAliasNameToEqualsHelp :: A.Located Name.Name -> [A.Located Name.Name] -> Parser E.TypeAlias (A.Located Name.Name, [A.Located Name.Name])
chompAliasNameToEqualsHelp name args =
  oneOf
    E.AliasEquals
    [ do
        arg <- addLocation (Var.lower E.AliasEquals)
        Space.chompAndCheckIndent E.AliasSpace E.AliasIndentEquals
        chompAliasNameToEqualsHelp name (arg : args),
      do
        word1 0x3D {-=-} E.AliasEquals
        Space.chompAndCheckIndent E.AliasSpace E.AliasIndentBody
        return (name, reverse args)
    ]

-- CUSTOM TYPES

chompCustomNameToEquals :: Parser E.CustomType (A.Located Name.Name, [([Src.Comment], A.Located Name.Name)], [Src.Comment], [Src.Comment])
chompCustomNameToEquals =
  do
    name <- addLocation (Var.upper E.CT_Name)
    commentsAfterName <- Space.chompAndCheckIndent E.CT_Space E.CT_IndentEquals
    chompCustomNameToEqualsHelp name commentsAfterName []

chompCustomNameToEqualsHelp :: A.Located Name.Name -> [Src.Comment] -> [([Src.Comment], A.Located Name.Name)] -> Parser E.CustomType (A.Located Name.Name, [([Src.Comment], A.Located Name.Name)], [Src.Comment], [Src.Comment])
chompCustomNameToEqualsHelp name commentsAfterPrev args =
  oneOf
    E.CT_Equals
    [ do
        arg <- addLocation (Var.lower E.CT_Equals)
        commentsAfterArg <- Space.chompAndCheckIndent E.CT_Space E.CT_IndentEquals
        chompCustomNameToEqualsHelp name commentsAfterArg ((commentsAfterPrev, arg) : args),
      do
        word1 0x3D {-=-} E.CT_Equals
        commentsAfter <- Space.chompAndCheckIndent E.CT_Space E.CT_IndentAfterEquals
        return (name, reverse args, commentsAfterPrev, commentsAfter)
    ]

chompVariants :: NonEmpty (Src.UnionVariant) -> A.Position -> Space.Parser E.CustomType ([Src.UnionVariant], [Src.Comment])
chompVariants variants@((lastCommentsBefore, lastDoc, lastName, lastArgs, lastCommentsAfter) :| rest) end =
  oneOfWithFallback
    [ do
        Space.checkIndent end E.CT_IndentBar
        word1 0x7C E.CT_Bar
        commentsAfterBar <- Space.chompAndCheckIndent E.CT_Space E.CT_IndentAfterBar
        ((doc, name, args, commentsAfter), newEnd) <- Type.variant
        let variant = (commentsAfterBar, doc, name, args, commentsAfter)
        chompVariants (NonEmpty.cons variant variants) newEnd
    ]
    ( let (commentsAfterLastVariant, commentsAfter) = List.span (A.isIndentedMoreThan 1) lastCommentsAfter
       in ((reverse ((lastCommentsBefore, lastDoc, lastName, lastArgs, commentsAfterLastVariant) : rest), commentsAfter), end)
    )

-- INFIX

-- INVARIANT: always chomps to a freshline
--
infix_ :: Parser E.Module (A.Located Src.Infix, [Src.Comment])
infix_ =
  let err = E.Infix
      _err = \_ -> E.Infix
   in do
        start <- getPosition
        Keyword.infix_ err
        Space.chompAndCheckIndent _err err
        associativity <-
          oneOf
            err
            [ Keyword.left_ err >> return Binop.Left,
              Keyword.right_ err >> return Binop.Right,
              Keyword.non_ err >> return Binop.Non
            ]
        Space.chompAndCheckIndent _err err
        precedence <- Number.precedence err
        Space.chompAndCheckIndent _err err
        word1 0x28 {-(-} err
        op <- Symbol.operator err _err
        word1 0x29 {-)-} err
        Space.chompAndCheckIndent _err err
        word1 0x3D {-=-} err
        Space.chompAndCheckIndent _err err
        name <- Var.lower err
        end <- getPosition
        commentsAfter <- Space.chomp _err
        Space.checkFreshLine err
        return (A.at start end (Src.Infix op associativity precedence name), commentsAfter)
