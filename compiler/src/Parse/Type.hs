{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE OverloadedStrings #-}

module Parse.Type
  ( annotation,
    context,
    expression,
    variant,
    withSource,
  )
where

import AST.Predicate qualified as Predicate
import AST.Source qualified as Src
import AST.SourceComments qualified as SC
import Data.Name qualified as Name
import Data.Utf8 qualified as Utf8
import Parse.Keyword qualified as Keyword
import Parse.Number qualified as Number
import Parse.Primitives (Parser, addEnd, addLocation, getPosition, inContext, lookAhead, oneOf, oneOfWithFallback, specialize, word1, word2)
import Parse.Primitives qualified as P
import Parse.Symbol qualified as Symbol
import Parse.Space qualified as Space
import Parse.Variable qualified as Var
import Reporting.Annotation qualified as A
import Reporting.Error.Syntax qualified as E

-- TYPE TERMS

term :: Parser E.Type Src.Type
term =
  do
    start <- getPosition
    oneOf
      E.TStart
      [ -- types with no arguments (Int, Float, etc.)
        do
          upper <- Var.foreignUpper E.TStart
          end <- getPosition
          let region = A.Region start end
          return $
            A.At region $
              case upper of
                Var.Unqualified name ->
                  Src.TType region name []
                Var.Qualified home name ->
                  Src.TTypeQual region home name [],
        -- type variables
        do
          var <- Var.lower E.TStart
          addEnd start (Src.TVar var),
        -- parenthesis
        inContext E.TParenthesis (word1 0x28 {-(-} E.TStart) $
          do
            commentsAfterOpeningParen <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisIndentOpen
            named <-
              oneOfWithFallback
                [ lookAhead takenHead >> return (Just True),
                  lookAhead movedHead >> refuseMoved,
                  lookAhead namedHead >> return (Just False)
                ]
                Nothing
            case named of
              Just taken -> namedType taken start
              Nothing -> do
                ((tipe, commentsBeforeClosingParen), end) <- specialize E.TParenthesisType expression
                Space.checkIndent end E.TParenthesisIndentEnd
                word1 0x29 {-)-} E.TParenthesisEnd
                let comments = SC.TParensComments commentsAfterOpeningParen commentsBeforeClosingParen
                addEnd start (Src.TParens tipe comments),
        -- records
        inContext E.TRecord (word1 0x7B {- { -} E.TStart) $
          do
            commentsAfterOpenBrace <- Space.chompAndCheckIndent E.TRecordSpace E.TRecordIndentOpen
            oneOf
              E.TRecordOpen
              [ do
                  word1 0x7D {-}-} E.TRecordEnd
                  addEnd start (Src.TRecord [] Nothing),
                do
                  name <- addLocation (Var.lower E.TRecordField)
                  commentsAfterFirstName <- Space.chompAndCheckIndent E.TRecordSpace E.TRecordIndentColon
                  oneOf
                    E.TRecordColon
                    [ do
                        word1 0x7C E.TRecordColon
                        commentsAfterBar <- Space.chompAndCheckIndent E.TRecordSpace E.TRecordIndentField
                        let baseComments = SC.UpdateComments commentsAfterOpenBrace commentsAfterFirstName
                        field <- chompField commentsAfterBar
                        fields <- chompRecordEnd [field]
                        addEnd start (Src.TRecord fields (Just (name, baseComments))),
                      do
                        word1 0x3A {-:-} E.TRecordColon
                        commentsAfterColon <- Space.chompAndCheckIndent E.TRecordSpace E.TRecordIndentType
                        (tipe, commentsAfterTipe) <- fieldType
                        let fieldComments = SC.RecordFieldComments commentsAfterOpenBrace commentsAfterFirstName commentsAfterColon commentsAfterTipe
                        let field = (name, tipe, fieldComments)
                        fields <- chompRecordEnd [field]
                        addEnd start (Src.TRecord fields Nothing)
                    ]
              ]
      ]

-- NAMED TYPES

-- | Whether a parenthesis opens a named type: a lowercase name and then a
-- colon. Without the colon it is a parenthesized type that starts with a type
-- variable, @(a -> b)@, so this is only looked at, never consumed.
namedHead :: Parser E.TParenthesis ()
namedHead =
  do
    _ <- Var.lower E.TParenthesisEnd
    _ <- Space.chomp E.TParenthesisSpace
    word1 0x3A {-:-} E.TParenthesisEnd

-- | Whether a parenthesis opens a taken name, @(taken b : Builder a)@
-- (geng-lang @m4-own.md@ D920): @taken@, a name and a colon. @(taken : Int)@
-- is not one, and 'namedHead' reads it as a name.
takenHead :: Parser E.TParenthesis ()
takenHead =
  do
    Keyword.taken_ E.TParenthesisEnd
    _ <- Space.chomp E.TParenthesisSpace
    namedHead

-- | Whether a parenthesis opens a name marked with @moved@, the mark's word
-- until geng-lang Dnene18 renamed it @taken@: @(moved b : Builder a)@. Only
-- looked at, so that 'refuseMoved' can say what to write; @(moved : Int)@ is
-- still a name.
movedHead :: Parser E.TParenthesis ()
movedHead =
  do
    Keyword.retiredMoved_ E.TParenthesisEnd
    _ <- Space.chomp E.TParenthesisSpace
    namedHead

-- | The error for a name marked @moved@, at the word, which says to write
-- @taken@.
refuseMoved :: Parser E.TParenthesis a
refuseMoved =
  P.Parser $ \(P.State _ _ _ _ row col) _ _ cerr _ ->
    cerr row col E.TParenthesisMoved

-- | @(name : Type)@ or @(name : Type where predicate)@ (geng-lang
-- @m4-refine.md@ D814), after its @(@, with @taken@ before the name when
-- 'takenHead' saw it (@m4-own.md@ D920).
namedType :: Bool -> A.Position -> Parser E.TParenthesis Src.Type
namedType taken start =
  do
    takenAt <-
      if taken
        then do
          takenStart <- getPosition
          Keyword.taken_ E.TParenthesisEnd
          takenEnd <- getPosition
          _ <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisIndentEnd
          return (Just (A.Region takenStart takenEnd))
        else return Nothing
    name <- addLocation (Var.lower E.TParenthesisEnd)
    _ <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisIndentEnd
    word1 0x3A {-:-} E.TParenthesisEnd
    _ <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisIndentOpen
    ((tipe, _), end) <- specialize E.TParenthesisType expression
    Space.checkIndent end E.TParenthesisIndentEnd
    maybePredicate <-
      oneOfWithFallback
        [ do
            Keyword.where_ E.TParenthesisEnd
            _ <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisPredicate
            (predicate, predicateEnd, text) <- withText chain
            Space.checkIndent predicateEnd E.TParenthesisIndentEnd
            return (Just (predicate, text))
        ]
        Nothing
    word1 0x29 {-)-} E.TParenthesisEnd
    addEnd start (Src.TNamed takenAt name tipe maybePredicate)

-- PREDICATES

-- | A predicate and its source text (D812): the bytes from where the parser
-- started to the end of the predicate's region, so the whitespace and
-- comments a chain chomps after its last operand are not in it. The bytes are
-- copied while the parse holds the source.
withText :: Parser x (Src.Expr, A.Position) -> Parser x (Src.Expr, A.Position, String)
withText (P.Parser parser) =
  P.Parser $ \state@(P.State _ start _ _ row col) cok eok cerr eerr ->
    let finish ok (predicate, end) s@(P.State _ stop _ _ _ _) =
          let !bytes = Utf8.fromPtr start stop :: Utf8.Utf8 ()
           in ok (predicate, end, upTo (A.Position row col) (regionEnd predicate) (Utf8.toChars bytes)) s
     in parser state (finish cok) (finish eok) cerr eerr
  where
    regionEnd (A.At (A.Region _ end) _) = end

-- | What a parser reads and its source text, from where it started to the
-- end it answers: a @\@measure@'s declaration, whose text the documentation
-- keeps so that @geng package diff@ sees its body change (geng-lang
-- review-2026-11-21 R17).
withSource :: Parser x (a, A.Position) -> Parser x (a, A.Position, String)
withSource (P.Parser parser) =
  P.Parser $ \state@(P.State _ start _ _ row col) cok eok cerr eerr ->
    let finish ok (a, end) s@(P.State _ stop _ _ _ _) =
          let !bytes = Utf8.fromPtr start stop :: Utf8.Utf8 ()
           in ok (a, end, upTo (A.Position row col) end (Utf8.toChars bytes)) s
     in parser state (finish cok) (finish eok) cerr eerr

-- | The characters from one position up to another, counting a column a
-- character and a row a newline, as the parser counts them.
upTo :: A.Position -> A.Position -> String -> String
upTo here@(A.Position r c) end chars =
  case chars of
    ch : rest
      | here /= end ->
          ch : upTo (if ch == '\n' then A.Position (r + 1) 1 else A.Position r (c + 1)) end rest
    _ -> []

-- | A refinement's predicate, read by its own grammar rather than by the
-- expression parser, which imports this module (D815). It holds what D808
-- allows: integer literals, names, a qualified function applied to one name
-- (a measure, @Bytes.length b@), @True@, @False@, @not@, unary @-@, the
-- operators @+ - * < <= > >= == /= && ||@ and parentheses; and since
-- Dnene13 a name's fields, @m.index@, alone or as a measure's argument,
-- @Array.length m.items@ (geng-lang @m4-refine-t1.md@ TO5); and since
-- Dgmk6, @//@ and the remainders @modBy@, @divFloor@ and @remainderBy@ of
-- two operands (geng-lang @m4-refine-wrap.md@ §WR5); and since Dgmk12,
-- @Bitwise@'s methods, qualified as code writes them, @Bitwise.and 255 x@,
-- each operand as a remainder's is (§WR12); and since Dgmk31, @^@ between
-- two literals, folded where the predicate is canonicalized (§WR37), and
-- since Dgmk32 of a literal base and an exponent a value names (§WR38).
--
-- The operators are read as a chain, @Src.Binops@, as the expression parser
-- reads them, and canonicalization gives them their precedence, so a predicate
-- is the expression it would be anywhere else. That @a < b < c@ does not
-- type, or that a @*@ needs a literal side, is for the checker to say.
chain :: Parser E.TParenthesis (Src.Expr, A.Position)
chain =
  do
    start <- getPosition
    (first, firstEnd) <- operand
    chainHelp start [] first firstEnd

chainHelp :: A.Position -> [Src.BinopsSegment] -> Src.Expr -> A.Position -> Parser E.TParenthesis (Src.Expr, A.Position)
chainHelp start ops current currentEnd =
  do
    -- Chomped outside the choice, as `expression` chomps before its `->`:
    -- a chomp succeeds as having consumed, so inside it the `)` that ends
    -- the predicate would be an error rather than the end.
    commentsBefore <- Space.chomp E.TParenthesisSpace
    chainOperator start ops current currentEnd commentsBefore

chainOperator :: A.Position -> [Src.BinopsSegment] -> Src.Expr -> A.Position -> [Src.Comment] -> Parser E.TParenthesis (Src.Expr, A.Position)
chainOperator start ops current currentEnd commentsBefore =
  oneOfWithFallback
    [ do
        Space.checkIndent currentEnd E.TParenthesisIndentEnd
        opStart <- getPosition
        op <- Symbol.operator E.TParenthesisPredicate (\_ -> E.TParenthesisPredicate)
        opEnd <- getPosition
        if op `elem` predicateOperators
          then return ()
          else refuseAt opStart
        commentsAfter <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisPredicate
        (next, nextEnd) <- operand
        let segment = (current, A.At (A.Region opStart opEnd) op, SC.BinopsSegmentComments commentsBefore commentsAfter)
        chainHelp start (segment : ops) next nextEnd
    ]
    (finish start ops current currentEnd, currentEnd)
  where
    finish s revOps lastExpr end =
      case revOps of
        [] -> lastExpr
        _ -> A.at s end (Src.Binops (reverse revOps) lastExpr)

-- | The operators of the chain ("AST.Predicate", where the grammar's tables
-- are written once).
predicateOperators :: [Name.Name]
predicateOperators =
  map Name.fromChars Predicate.operators

-- | The remainders a predicate may call with two operands (geng-lang
-- @m4-refine-wrap.md@ §WR5).
remainders :: [Name.Name]
remainders =
  map Name.fromChars Predicate.remainders

-- | The qualified functions a predicate may call with operands that are not
-- paths: @Bitwise@'s methods (geng-lang @m4-refine-wrap.md@ §WR12, §WR27),
-- the @BigInt@ module's exact functions (§WR43), and a container's @member@
-- (§WR47), each by its name, the canonicalizer saying which module it must be.
-- Those of one operand are 'oneOperand'; the rest take two.
bitOperations :: [Name.Name]
bitOperations =
  map (Name.fromChars . fst) Predicate.qualifiedArities

oneOperand :: [Name.Name]
oneOperand =
  [Name.fromChars name | (name, 1) <- Predicate.qualifiedArities]

operand :: Parser E.TParenthesis (Src.Expr, A.Position)
operand =
  do
    start <- getPosition
    oneOf
      E.TParenthesisPredicate
      [ parenthesized start,
        do
          word1 0x2D {---} E.TParenthesisPredicate
          (inner, end) <- operand
          return (A.at start end (Src.Negate inner), end),
        literal start,
        do
          var <- Var.foreignAlpha E.TParenthesisPredicate
          end <- getPosition
          let func = A.at start end var
          case var of
            Src.Var Src.LowVar name
              | name == Name.fromChars "not" ->
                  do
                    comments <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisPredicate
                    (arg, argEnd) <- operand
                    return (A.at start argEnd (Src.Call func [(comments, arg)]), argEnd)
              | name `elem` remainders ->
                  -- @modBy d n@, @divFloor d n@ and @remainderBy d n@, each
                  -- operand a literal, a name or a parenthesized chain
                  -- (geng-lang @m4-refine-wrap.md@ §WR5).
                  do
                    commentsD <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisPredicate
                    (divisor, _) <- remainderOperand
                    commentsN <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisPredicate
                    (dividend, dividendEnd) <- remainderOperand
                    return (A.at start dividendEnd (Src.Call func [(commentsD, divisor), (commentsN, dividend)]), dividendEnd)
              | otherwise ->
                  -- A name followed by a name is a call: a measure of the
                  -- program's own, written bare in its module or exposed by
                  -- an import, @size t@ (geng-lang @m4-refine-t1.md@ TO14).
                  -- Looked at first, so that a name followed by an operator
                  -- or the predicate's end is a name, as before.
                  do
                    called <- oneOfWithFallback [lookAhead (Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisPredicate >> Var.lower E.TParenthesisPredicate) >> return True] False
                    if called
                      then do
                        comments <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisPredicate
                        argStart <- getPosition
                        argName <- Var.lower E.TParenthesisPredicate
                        nameEnd <- getPosition
                        (arg, argEnd) <- predicateFields argStart (A.at argStart nameEnd (Src.Var Src.LowVar argName)) nameEnd
                        return (A.at start argEnd (Src.Call func [(comments, arg)]), argEnd)
                      else predicateFields start func end
            Src.Var Src.CapVar name
              | name == Name.fromChars "True" || name == Name.fromChars "False" ->
                  return (func, end)
            Src.VarQual Src.LowVar _ name
              | name `elem` bitOperations ->
                  -- @Bitwise.and c x@ and the rest of two operands, and
                  -- @Bitwise.complement x@ and @Bitwise.popCount x@ of one,
                  -- each operand as a remainder's (geng-lang
                  -- @m4-refine-wrap.md@ §WR12, §WR27); @BigInt@'s the same
                  -- (§WR43)
                  do
                    commentsA <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisPredicate
                    (a, aEnd) <- remainderOperand
                    if name `elem` oneOperand
                      then return (A.at start aEnd (Src.Call func [(commentsA, a)]), aEnd)
                      else do
                        commentsB <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisPredicate
                        (b, bEnd) <- remainderOperand
                        return (A.at start bEnd (Src.Call func [(commentsA, a), (commentsB, b)]), bEnd)
            Src.VarQual Src.LowVar _ _ ->
              do
                comments <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisPredicate
                argStart <- getPosition
                argName <- Var.lower E.TParenthesisPredicate
                nameEnd <- getPosition
                (arg, argEnd) <- predicateFields argStart (A.at argStart nameEnd (Src.Var Src.LowVar argName)) nameEnd
                return (A.at start argEnd (Src.Call func [(comments, arg)]), argEnd)
            _ ->
              refuseAt start
      ]

-- | A name's fields, each @.field@ glued to what it reads, as the expression
-- parser's @accessible@ reads them (Dnene13).
-- | A remainder's divisor or dividend: a literal, a name and its fields, a
-- negation of one of these, or a chain in parentheses; never a call, so that
-- @modBy d n@ reads as it does in code. A name followed by a name would
-- otherwise be a call, @d n@ (found by the formatter's random modules), and a
-- measure, @modBy Array.length a n@, would mean what no expression means: in
-- code that is @modBy@ given three arguments. A measure is written in
-- parentheses here, as it is in code (geng-lang @m4-refine-wrap.md@ §WR9).
remainderOperand :: Parser E.TParenthesis (Src.Expr, A.Position)
remainderOperand =
  do
    start <- getPosition
    oneOf
      E.TParenthesisPredicate
      [ do
          name <- Var.lower E.TParenthesisPredicate
          end <- getPosition
          predicateFields start (A.at start end (Src.Var Src.LowVar name)) end,
        do
          word1 0x2D {---} E.TParenthesisPredicate
          (inner, end) <- remainderOperand
          return (A.at start end (Src.Negate inner), end),
        literal start,
        parenthesized start
      ]

-- | A chain in parentheses, an operand of its own.
parenthesized :: A.Position -> Parser E.TParenthesis (Src.Expr, A.Position)
parenthesized start =
  do
    word1 0x28 {-(-} E.TParenthesisPredicate
    commentsAfterOpen <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisPredicate
    (inner, innerEnd) <- chain
    commentsBeforeClose <- Space.chompAndCheckIndent E.TParenthesisSpace E.TParenthesisIndentEnd
    Space.checkIndent innerEnd E.TParenthesisIndentEnd
    word1 0x29 {-)-} E.TParenthesisEnd
    end <- getPosition
    return (A.at start end (Src.Parens commentsAfterOpen inner commentsBeforeClose), end)

-- | An integer literal; a float is refused where it stands.
literal :: A.Position -> Parser E.TParenthesis (Src.Expr, A.Position)
literal start =
  do
    nmbr <- Number.number E.TParenthesisPredicate (\_ -> E.TParenthesisPredicate)
    end <- getPosition
    case nmbr of
      Number.Int int intFormat ->
        return (A.at start end (Src.Int int intFormat), end)
      Number.Float _ ->
        refuseAt start

predicateFields :: A.Position -> Src.Expr -> A.Position -> Parser E.TParenthesis (Src.Expr, A.Position)
predicateFields start expr end =
  oneOfWithFallback
    [ do
        word1 0x2E {-.-} E.TParenthesisPredicate
        pos <- getPosition
        field <- Var.lower E.TParenthesisPredicate
        fieldEnd <- getPosition
        predicateFields start (A.at start fieldEnd (Src.Access expr (A.at pos fieldEnd field))) fieldEnd
    ]
    (expr, end)

-- | A predicate holds something D808 does not allow: an operator outside its
-- list, a float, a constructor other than @True@ and @False@.
refuseAt :: A.Position -> Parser E.TParenthesis a
refuseAt (A.Position row col) =
  P.Parser $ \_ _ _ cerr _ -> cerr row col E.TParenthesisPredicate

-- ANNOTATIONS

-- | A type, optionally qualified by a constraint context: @Eq a => a -> Bool@.
--
-- The context has to be recognized before it can be parsed, because both of
-- its shapes are already something else. @Eq a@ is a perfectly good type, and
-- @(@ opens a parenthesized type as readily as a multi-constraint list; the
-- only thing that separates them is the @=>@ several tokens later, and by then
-- an ordinary `oneOf` has committed. So the context is parsed once under
-- `lookAhead` to find out whether there is one at all, and then parsed again
-- for real. It is at most a handful of tokens and it happens once per
-- annotation.
--
-- The cost of that shape, worth knowing: a *malformed* context is not a
-- context, so @(Eq a, Ord) => …@ rewinds and is reported as a bad type rather
-- than as a bad constraint. The error is in the right place and says the wrong
-- thing, which is the trade for having no committed prefix to report from.
annotation :: Space.Parser E.Type (Maybe Src.Context, Src.Type, [Src.Comment])
annotation =
  do
    maybeContext <-
      oneOfWithFallback
        [ do
            _ <- lookAhead context
            Just <$> context
        ]
        Nothing
    ((tipe, commentsAfter), end) <- expression
    return ((maybeContext, tipe, commentsAfter), end)

context :: Parser E.Type Src.Context
context =
  do
    (entries, commentsBeforeArrow) <-
      oneOf
        E.TStart
        [ do
            word1 0x28 {-(-} E.TStart
            commentsAfterOpen <- Space.chompAndCheckIndent E.TSpace E.TIndentStart
            entries <- chompContextEntries commentsAfterOpen []
            commentsAfterClose <- Space.chompAndCheckIndent E.TSpace E.TIndentStart
            return (entries, commentsAfterClose),
          do
            entry <- chompConstraint []
            return ([entry], [])
        ]
    word2 0x3D 0x3E {-=>-} E.TStart
    commentsAfterArrow <- Space.chompAndCheckIndent E.TSpace E.TIndentStart
    return (Src.Context entries (SC.ContextComments commentsBeforeArrow commentsAfterArrow))

chompContextEntries :: [Src.Comment] -> [Src.ContextEntry] -> Parser E.Type [Src.ContextEntry]
chompContextEntries commentsBefore revEntries =
  do
    entry <- chompConstraint commentsBefore
    oneOf
      E.TStart
      [ do
          word1 0x2C {-,-} E.TStart
          commentsAfterComma <- Space.chompAndCheckIndent E.TSpace E.TIndentStart
          chompContextEntries commentsAfterComma (entry : revEntries),
        do
          word1 0x29 {-)-} E.TStart
          return (reverse (entry : revEntries))
      ]

-- | @Eq a@ — a class applied to a type variable, and only to a variable. An
-- argument that is not a variable is an instance head rather than a
-- constraint, and there is nowhere for it to go: D111 keys the constraint list
-- off the annotation's bound variables.
chompConstraint :: [Src.Comment] -> Parser E.Type Src.ContextEntry
chompConstraint commentsBefore =
  do
    start <- getPosition
    upper <- Var.foreignUpper E.TStart
    commentsAfterClass <- Space.chompAndCheckIndent E.TSpace E.TIndentStart
    var <- addLocation (Var.lower E.TStart)
    end <- getPosition
    commentsAfter <- Space.chomp E.TSpace
    let region = A.Region start end
    let constraint =
          case upper of
            Var.Unqualified name ->
              Src.Constraint region name var
            Var.Qualified home name ->
              Src.ConstraintQual region home name var
    return
      ( A.At region constraint,
        SC.ConstraintComments commentsBefore commentsAfterClass commentsAfter
      )

-- TYPE EXPRESSIONS

expression :: Space.Parser E.Type (Src.Type, [Src.Comment])
expression =
  do
    start <- getPosition
    term1@((tipe1, commentsBeforeArrow), end1) <-
      oneOf
        E.TStart
        [ app start,
          do
            eterm <- term
            end <- getPosition
            commentsAfter <- Space.chomp E.TSpace
            return ((eterm, commentsAfter), end)
        ]
    oneOfWithFallback
      [ do
          Space.checkIndent end1 E.TIndentStart -- should never trigger
          word2 0x2D 0x3E {-->-} E.TStart -- could just be another type instead
          commentsAfterArrow <- Space.chompAndCheckIndent E.TSpace E.TIndentStart
          ((tipe2, commentsAfter), end2) <- expression
          let comments = SC.TLambdaComments commentsBeforeArrow commentsAfterArrow
          let tipe = A.at start end2 (Src.TLambda tipe1 tipe2 comments)
          return ((tipe, commentsAfter), end2)
      ]
      term1

-- TYPE CONSTRUCTORS

app :: A.Position -> Space.Parser E.Type (Src.Type, [Src.Comment])
app start =
  do
    upper <- Var.foreignUpper E.TStart
    upperEnd <- getPosition
    commentsAfterUpper <- Space.chomp E.TSpace
    ((args, commentsAfterArgs), end) <- chompArgs [] commentsAfterUpper upperEnd

    let region = A.Region start upperEnd
    let tipe =
          case upper of
            Var.Unqualified name ->
              Src.TType region name args
            Var.Qualified home name ->
              Src.TTypeQual region home name args

    return ((A.at start end tipe, commentsAfterArgs), end)

chompArgs :: [([Src.Comment], Src.Type)] -> [Src.Comment] -> A.Position -> Space.Parser E.Type ([([Src.Comment], Src.Type)], [Src.Comment])
chompArgs args commentsBetween end =
  oneOfWithFallback
    [ do
        Space.checkIndent end E.TIndentStart
        arg <- term
        newEnd <- getPosition
        commentsAfter <- Space.chomp E.TSpace
        chompArgs ((commentsBetween, arg) : args) commentsAfter newEnd
    ]
    ((reverse args, commentsBetween), end)

-- RECORD

chompRecordEnd :: [Src.TRecordField] -> Parser E.TRecord [Src.TRecordField]
chompRecordEnd fields =
  oneOf
    E.TRecordEnd
    [ do
        word1 0x2C {-,-} E.TRecordEnd
        commentsAfterComma <- Space.chompAndCheckIndent E.TRecordSpace E.TRecordIndentField
        field <- chompField commentsAfterComma
        chompRecordEnd (field : fields),
      do
        word1 0x7D {-}-} E.TRecordEnd
        return (reverse fields)
    ]

chompField :: [Src.Comment] -> Parser E.TRecord Src.TRecordField
chompField commentsBefore =
  do
    name <- addLocation (Var.lower E.TRecordField)
    commentsAfterName <- Space.chompAndCheckIndent E.TRecordSpace E.TRecordIndentColon
    word1 0x3A {-:-} E.TRecordColon
    commentsAfterColon <- Space.chompAndCheckIndent E.TRecordSpace E.TRecordIndentType
    (tipe, commentsAfterTipe) <- fieldType
    let comments = SC.RecordFieldComments commentsBefore commentsAfterName commentsAfterColon commentsAfterTipe
    return (name, tipe, comments)

-- | A field's type, and the predicate after it when a @where@ follows,
-- @index : Int where index < Array.length items@ (geng-lang
-- @m4-refine-t1.md@ TO8, Dnene15). The predicate is read by 'chain', as a
-- named type's is; the comments after the type, before the @where@, are not
-- kept, as nothing reads a predicate's.
fieldType :: Parser E.TRecord (Src.Type, [Src.Comment])
fieldType =
  do
    start <- getPosition
    ((tipe, commentsAfterTipe), end) <- specialize E.TRecordType expression
    Space.checkIndent end E.TRecordIndentEnd
    oneOfWithFallback
      [ do
          Keyword.where_ E.TRecordEnd
          _ <- Space.chompAndCheckIndent E.TRecordSpace E.TRecordIndentType
          (predicate, predicateEnd, text) <- specialize inPredicate (withText chain)
          Space.checkIndent predicateEnd E.TRecordIndentEnd
          return (A.at start predicateEnd (Src.TWhere tipe (predicate, text)), [])
      ]
      (tipe, commentsAfterTipe)
  where
    inPredicate problem row col =
      E.TRecordType (E.TParenthesis problem row col) row col

-- VARIANT

variant :: Space.Parser E.CustomType (Maybe Src.DocComment, A.Located Name.Name, [([Src.Comment], Src.Type)], [Src.Comment])
variant =
  do
    -- a variant's own doc comment, before its name (geng-lang
    -- m4-refine-t1.md TO24)
    doc <-
      oneOfWithFallback
        [ do
            d <- Space.docComment E.CT_Variant E.CT_Space
            _ <- Space.chomp E.CT_Space
            return (Just d)
        ]
        Nothing
    name@(A.At (A.Region _ nameEnd) _) <- addLocation (Var.upper E.CT_Variant)
    commentsBefore <- Space.chomp E.CT_Space
    ((args, commentsAfter), end) <- specialize E.CT_VariantArg (chompArgs [] commentsBefore nameEnd)
    return ((doc, name, args, commentsAfter), end)
