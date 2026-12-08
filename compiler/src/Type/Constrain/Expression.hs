{-# OPTIONS_GHC -Wall #-}

module Type.Constrain.Expression
  ( constrain,
    constrainDef,
    constrainRecursiveDefs,
    constrainCtorRefinement,
    constrainFieldElement,
    constrainCtorElement,
  )
where

import AST.Canonical qualified as Can
import Canonicalize.Type qualified as CanType
import Core.Prim qualified as Prim
import Data.Index qualified as Index
import Data.Map.Strict qualified as Map
import Data.Name qualified as Name
import Gren.ModuleName qualified as ModuleName
import Reporting.Annotation qualified as A
import Reporting.Error.Type (Category (..), Context (..), Expected (..), MaybeName (..), PContext (..), PExpected (..), SubContext (..))
import Reporting.Error.Type qualified as E
import Type.Constrain.Pattern qualified as Pattern
import Type.Instantiate qualified as Instantiate
import Type.Type as Type hiding (Descriptor (..))

-- CONSTRAIN

-- As we step past type annotations, the free type variables are added to
-- the "rigid type variables" dict. Allowing sharing of rigid variables
-- between nested type annotations.
--
-- So if you have a top-level type annotation like (func : a -> b) the RTV
-- dictionary will hold variables for `a` and `b`
--
type RTV =
  Map.Map Name.Name Type

constrain :: RTV -> Can.Expr -> Expected Type -> IO Constraint
constrain rtv (Can.Expr nid region expression) expected =
  recordNodeType nid region expected <$> constrainHelp rtv nid region expression expected

-- | Attach the node's type to the constraint it generates.
--
-- The expected type is the node's type: `constrain` is given what the node is
-- being checked against and generates constraints forcing the two to be equal,
-- so once the solver is done they are the same type. Recording it here rather
-- than in each of the twenty-odd cases below means a new expression form
-- cannot be added without its type being recorded, which is the property that
-- lets the Core lowering demand a type for every node instead of tolerating a
-- `Maybe`.
recordNodeType :: Can.NodeId -> A.Region -> Expected Type -> Constraint -> Constraint
recordNodeType nid region expected constraint =
  CAnd [CNode nid region (expectedType expected), constraint]

-- | Attach an untyped definition's type to the constraints it generates.
--
-- The counterpart of 'recordNodeType' one level down, and the whole of
-- `docs/m1a-node-types.md` §N9's fix. Core's binders carry types and binders
-- come from patterns; a pattern's type is derivable from the type of the thing
-- it destructures, which every use site has — except an unannotated `let`
-- definition, whose argument patterns have no root to push from. The solver
-- builds that root here as `tipe` and used to put it only in the `CLet` header,
-- where nothing downstream could see it.
--
-- Recording it does not generalize it: 'CNode' is read at the end of the solve,
-- by which time the enclosing `CLet` has generalized whatever it generalizes,
-- so the arrows peel off to the same types the argument patterns were checked
-- against.
recordDefType :: Can.NodeId -> A.Region -> Type -> Constraint -> Constraint
recordDefType nid region tipe constraint =
  CAnd [CNode nid region tipe, constraint]

-- | A numeric literal directly under a @Negate@, with the sign folded into it.
--
-- @syntax.md@ S5: D63's range check is applied "to a literal after folding a
-- directly enclosing @Negate@", so @-2147483648 : Int@ compiles and is @Int@'s
-- minimum rather than its maximum plus one. Gren parses @-1@ as
-- @Negate (Int 1)@, so a literal on its own is always a magnitude and this is
-- the only place in the pipeline where the sign exists.
--
-- Constraining a negated /copy/ of the node is the whole implementation, and it
-- is safe for a reason worth stating: a @Can.Int@\'s value is read by exactly
-- two passes, and the other one — 'Core.Lower.Literal' — reads the real tree.
-- Nothing here can see a value except 'CLiteral'.
--
-- __S5's parenthesised half is not implementable here and has been dropped__
-- (@docs\/m1b-int.md@ §I20). It said @-(2147483648)@ should still be an error;
-- 'Canonicalize.Expression' discards @Src.Parens@, so by the time a type
-- exists — which is what decides /which/ range to check — the two spellings
-- are the same tree.
foldNegation :: Can.Expr -> Can.Expr
foldNegation expr =
  case expr of
    Can.Expr nid litRegion (Can.Int value) ->
      Can.Expr nid litRegion (Can.Int (negate value))
    _ ->
      expr

expectedType :: Expected Type -> Type
expectedType expected =
  case expected of
    NoExpectation tipe -> tipe
    FromContext _ _ tipe -> tipe
    FromAnnotation _ _ _ tipe -> tipe

constrainHelp :: RTV -> Can.NodeId -> A.Region -> Can.Expr_ -> Expected Type -> IO Constraint
constrainHelp rtv _nid region expression expected =
  case expression of
    Can.VarLocal name ->
      return (CLocal region name expected)
    Can.VarTopLevel _ name ->
      return (CLocal region name expected)
    Can.VarKernel _ _ ->
      return CTrue
    Can.VarPrim op annotation ->
      -- C13's check that a `@prim` declaration agrees with the compiler's own
      -- table, and it is the same constraint a use of any published signature
      -- gets. The declaration `core` wrote is the annotation on the definition
      -- this node is the body of, so a disagreement is reported where the two
      -- types differ rather than as "these two do not match".
      return $ CForeign region (Prim.primVarName op) annotation expected
    Can.VarExtern name _ _ annotation ->
      -- The declaration's own annotation, so this always holds against the
      -- definition it is the body of: an extern's type is what it says (F1).
      return $ CForeign region name annotation expected
    Can.VarForeign _ name annotation ->
      return $ CForeign region name annotation expected
    Can.VarMethod _ _ name annotation ->
      -- Checked exactly as any other published signature is. What the class
      -- parameter came out as is read off the node's recorded type in
      -- `Type.Resolve`, which is the one rule that also covers a use of a
      -- constrained function — where the solver copies a generalized variable
      -- and never names its parts (§G26).
      return $ CForeign region name annotation expected
    Can.VarCtor _ _ name _ annotation ->
      return $ CForeign region name annotation expected
    Can.VarDebug _ name annotation ->
      return $ CForeign region name annotation expected
    Can.VarOperator op _ _ annotation ->
      return $ CForeign region op annotation expected
    Can.Str _ ->
      return $ CEqual region String Type.string expected
    Can.Chr _ ->
      return $ CEqual region Char Type.char expected
    Can.Int value ->
      do
        var <- mkFlexNumber
        return $ exists [var] $ CAnd [CEqual region E.Number (VarN var) expected, CLiteral InExpression region value (VarN var)]
    Can.Float _ ->
      do
        var <- mkFlexFractional
        return $ exists [var] $ CEqual region Float (VarN var) expected
    Can.Array elements ->
      constrainList rtv region elements expected
    Can.Annotated inner (Can.Forall freeVars srcType) ->
      constrainAnnotated rtv region inner freeVars srcType expected
    Can.Negate expr ->
      do
        numberVar <- mkFlexNumber
        let numberType = VarN numberVar
        numberCon <- constrain rtv (foldNegation expr) (FromContext region Negate numberType)
        let negateCon = CEqual region E.Number numberType expected
        return $ exists [numberVar] $ CAnd [numberCon, negateCon]
    Can.Binop op _ annotation leftExpr rightExpr ->
      constrainBinop rtv region op annotation leftExpr rightExpr expected
    Can.Lambda args body ->
      constrainLambda rtv region args body expected
    Can.Call func args ->
      constrainCall rtv region func args expected
    Can.If branches finally ->
      constrainIf rtv region branches finally expected
    Can.Case expr branches ->
      constrainCase rtv region expr branches expected
    Can.Let def body ->
      constrainDef rtv def
        =<< constrain rtv body expected
    Can.LetRec defs body ->
      constrainRecursiveDefs rtv defs
        =<< constrain rtv body expected
    Can.LetDestruct pattern expr body ->
      constrainDestruct rtv region pattern expr
        =<< constrain rtv body expected
    Can.Accessor field ->
      do
        extVar <- mkFlexVar
        fieldVar <- mkFlexVar
        let extType = VarN extVar
        let fieldType = VarN fieldVar
        let recordType = RecordN (Map.singleton field fieldType) extType
        return $
          exists [fieldVar, extVar] $
            CEqual region (Accessor field) (FunN recordType fieldType) expected
    Can.Access expr (A.At accessRegion field) ->
      do
        extVar <- mkFlexVar
        fieldVar <- mkFlexVar
        let extType = VarN extVar
        let fieldType = VarN fieldVar
        let recordType = RecordN (Map.singleton field fieldType) extType

        -- The subject is checked against a variable of its own, made the
        -- record type first, as 'constrainUpdate' does, so the subject's node
        -- records the variable the subject's type is unified into: the whole
        -- record, one type for every access to it. Checked against the
        -- structure itself, the node had a copy of its own, @{ ext | f : a }@,
        -- and each access to an n-field record kept a row of the other n-1
        -- alive until the lowering (D747, geng-lang @m3-sweep.md@ §SW45). The first
        -- constraint cannot fail, a fresh variable against a structure, and
        -- the second fails where it did, with the same types.
        recordVar <- mkFlexVar
        let context = RecordAccess (Can.exprRegion expr) (getAccessName expr) accessRegion field
        recordCon <- constrain rtv expr (FromContext region context (VarN recordVar))

        return $
          exists [fieldVar, extVar, recordVar] $
            CAnd
              [ CEqual region Record (VarN recordVar) (NoExpectation recordType),
                recordCon,
                CEqual region (Access field) fieldType expected
              ]
    Can.Update expr fields ->
      constrainUpdate rtv region expr fields expected
    Can.Record fields ->
      constrainRecord rtv region fields expected

-- CONSTRAIN ANNOTATED

-- | @(e : T)@ (D358, @docs\/expr-annotation.md@ §EA3).
--
-- The annotation's variables are scoped as a @let@ signature's are
-- ('constrainDef''s 'Can.TypedDef' case): a name the enclosing signatures
-- bound is that rigid variable, so @(x : a)@ inside @f : a -> …@ is @f@\'s @a@,
-- and a name they did not bind is a rigid variable of the annotation's own.
--
-- With no variable of its own the annotation is two equalities: the expression
-- at the annotated type, and that type at the one expected here. With some,
-- the expression is checked against them rigidly in a 'CLet' of its own, which
-- is what makes @(1 : a)@ the error it is in a @let@, and the expected type is
-- then equated with a fresh instance of the annotation, as a use of a @let@
-- would be. There is no binding to put in the 'CLet'\'s header, so it has
-- none: the instance is made here directly rather than through a 'CLocal' to
-- a name nobody wrote.
constrainAnnotated :: RTV -> A.Region -> Can.Expr -> Can.FreeVars -> Can.Type -> Expected Type -> IO Constraint
constrainAnnotated rtv region inner freeVars srcType expected =
  do
    let newNames = Map.difference freeVars rtv
    newRigids <- Map.traverseWithKey nameToRigid newNames
    let newRtv = Map.union rtv (Map.map VarN newRigids)
    tipe <- Instantiate.fromSrcType newRtv srcType
    innerCon <- constrain newRtv inner (FromContext region E.Annotation tipe)
    if Map.null newRigids
      then return $ CAnd [innerCon, CEqual region E.Annotated tipe expected]
      else do
        newFlexes <- Map.traverseWithKey nameToFlex newNames
        instanceType <- Instantiate.fromSrcType (Map.union rtv (Map.map VarN newFlexes)) srcType
        return $
          CAnd
            [ CLet
                { _rigidVars = Map.elems newRigids,
                  _flexVars = [],
                  _header = Map.empty,
                  _headerCon = innerCon,
                  _bodyCon = CTrue
                },
              exists (Map.elems newFlexes) (CEqual region E.Annotated instanceType expected)
            ]

-- CONSTRAIN LAMBDA

constrainLambda :: RTV -> A.Region -> [Can.Pattern] -> Can.Expr -> Expected Type -> IO Constraint
constrainLambda rtv region args body expected =
  do
    (Args vars tipe resultType (Pattern.State headers pvars revCons)) <-
      constrainArgs args

    bodyCon <-
      constrain rtv body (NoExpectation resultType)

    return $
      exists vars $
        CAnd
          [ CLet
              { _rigidVars = [],
                _flexVars = pvars,
                _header = headers,
                _headerCon = CAnd (reverse revCons),
                _bodyCon = bodyCon
              },
            CEqual region Lambda tipe expected
          ]

-- CONSTRAIN CALL

constrainCall :: RTV -> A.Region -> Can.Expr -> [Can.Expr] -> Expected Type -> IO Constraint
constrainCall rtv region func@(Can.Expr _ funcRegion _) args expected =
  do
    let maybeName = getName func

    funcVar <- mkFlexVar
    resultVar <- mkFlexVar
    let funcType = VarN funcVar
    let resultType = VarN resultVar

    funcCon <- constrain rtv func (NoExpectation funcType)

    (argVars, argTypes, argCons) <-
      unzip3 <$> Index.indexedTraverse (constrainArg rtv region maybeName) args

    let arityType = foldr FunN resultType argTypes
    let category = CallResult maybeName

    return $
      exists (funcVar : resultVar : argVars) $
        CAnd
          [ funcCon,
            CEqual funcRegion category funcType (FromContext region (CallArity maybeName (length args)) arityType),
            CAnd argCons,
            CEqual region category resultType expected
          ]

constrainArg :: RTV -> A.Region -> MaybeName -> Index.ZeroBased -> Can.Expr -> IO (Variable, Type, Constraint)
constrainArg rtv region maybeName index arg =
  do
    argVar <- mkFlexVar
    let argType = VarN argVar
    argCon <- constrain rtv arg (FromContext region (CallArg maybeName index) argType)
    return (argVar, argType, argCon)

getName :: Can.Expr -> MaybeName
getName (Can.Expr _ _ expr) =
  case expr of
    Can.VarLocal name -> FuncName name
    Can.VarTopLevel _ name -> FuncName name
    Can.VarForeign _ name _ -> FuncName name
    Can.VarMethod _ _ name _ -> FuncName name
    Can.VarCtor _ _ name _ _ -> CtorName name
    Can.VarOperator op _ _ _ -> OpName op
    Can.VarKernel _ name -> FuncName name
    _ -> NoName

getAccessName :: Can.Expr -> Maybe Name.Name
getAccessName (Can.Expr _ _ expr) =
  case expr of
    Can.VarLocal name -> Just name
    Can.VarTopLevel _ name -> Just name
    Can.VarForeign _ name _ -> Just name
    _ -> Nothing

-- CONSTRAIN BINOP

constrainBinop :: RTV -> A.Region -> Name.Name -> Can.Annotation -> Can.Expr -> Can.Expr -> Expected Type -> IO Constraint
constrainBinop rtv region op annotation leftExpr rightExpr expected =
  do
    leftVar <- mkFlexVar
    rightVar <- mkFlexVar
    answerVar <- mkFlexVar
    let leftType = VarN leftVar
    let rightType = VarN rightVar
    let answerType = VarN answerVar
    let binopType = leftType ==> rightType ==> answerType

    let opCon = CForeign region op annotation (NoExpectation binopType)

    leftCon <- constrain rtv leftExpr (FromContext region (OpLeft op) leftType)
    rightCon <- constrain rtv rightExpr (FromContext region (OpRight op) rightType)

    return $
      exists [leftVar, rightVar, answerVar] $
        CAnd
          [ opCon,
            leftCon,
            rightCon,
            CEqual region (CallResult (OpName op)) answerType expected
          ]

-- CONSTRAIN LISTS

constrainList :: RTV -> A.Region -> [Can.Expr] -> Expected Type -> IO Constraint
constrainList rtv region entries expected =
  do
    entryVar <- mkFlexVar
    let entryType = VarN entryVar
    let listType = AppN ModuleName.array Name.array [entryType]

    entryCons <-
      Index.indexedTraverse (constrainListEntry rtv region entryType) entries

    return $
      exists [entryVar] $
        CAnd
          [ CAnd entryCons,
            CEqual region Array listType expected
          ]

constrainListEntry :: RTV -> A.Region -> Type -> Index.ZeroBased -> Can.Expr -> IO Constraint
constrainListEntry rtv region tipe index expr =
  constrain rtv expr (FromContext region (ArrayEntry index) tipe)

-- CONSTRAIN IF EXPRESSIONS

constrainIf :: RTV -> A.Region -> [(Can.Expr, Can.Expr)] -> Can.Expr -> Expected Type -> IO Constraint
constrainIf rtv region branches final expected =
  do
    let boolExpect = FromContext region IfCondition Type.bool
    let (conditions, exprs) = foldr (\(c, e) (cs, es) -> (c : cs, e : es)) ([], [final]) branches

    condCons <-
      traverse (\c -> constrain rtv c boolExpect) conditions

    case expected of
      FromAnnotation name arity _ tipe ->
        do
          branchCons <- Index.indexedForA exprs $ \index expr ->
            constrain rtv expr (FromAnnotation name arity (TypedIfBranch index) tipe)
          return $
            CAnd
              [ CAnd condCons,
                CAnd branchCons
              ]
      _ ->
        do
          branchVar <- mkFlexVar
          let branchType = VarN branchVar

          branchCons <- Index.indexedForA exprs $ \index expr ->
            constrain rtv expr (FromContext region (IfBranch index) branchType)

          return $
            exists [branchVar] $
              CAnd
                [ CAnd condCons,
                  CAnd branchCons,
                  CEqual region If branchType expected
                ]

-- CONSTRAIN CASE EXPRESSIONS

constrainCase :: RTV -> A.Region -> Can.Expr -> [Can.CaseBranch] -> Expected Type -> IO Constraint
constrainCase rtv region expr branches expected =
  do
    ptrnVar <- mkFlexVar
    let ptrnType = VarN ptrnVar
    exprCon <- constrain rtv expr (NoExpectation ptrnType)

    case expected of
      FromAnnotation name arity _ tipe ->
        do
          branchCons <- Index.indexedForA branches $ \index branch ->
            constrainCaseBranch
              rtv
              branch
              (PFromContext region (PCaseMatch index) ptrnType)
              (FromAnnotation name arity (TypedCaseBranch index) tipe)

          return $ exists [ptrnVar] $ CAnd (exprCon : branchCons)
      _ ->
        do
          branchVar <- mkFlexVar
          let branchType = VarN branchVar

          branchCons <- Index.indexedForA branches $ \index branch ->
            constrainCaseBranch
              rtv
              branch
              (PFromContext region (PCaseMatch index) ptrnType)
              (FromContext region (CaseBranch index) branchType)

          return $
            exists [ptrnVar, branchVar] $
              CAnd
                [ exprCon,
                  CAnd branchCons,
                  CEqual region Case branchType expected
                ]

constrainCaseBranch :: RTV -> Can.CaseBranch -> PExpected Type -> Expected Type -> IO Constraint
constrainCaseBranch rtv (Can.CaseBranch pattern expr) pExpect bExpect =
  do
    (Pattern.State headers pvars revCons) <-
      Pattern.add pattern pExpect Pattern.emptyState

    CLet [] pvars headers (CAnd (reverse revCons))
      <$> constrain rtv expr bExpect

-- CONSTRAIN RECORD

constrainRecord :: RTV -> A.Region -> Map.Map (A.Located Name.Name) Can.Expr -> Expected Type -> IO Constraint
constrainRecord rtv region fields expected =
  do
    dict <- traverse (constrainField rtv) fields

    let getType (_, t, _) = t
    let recordType = RecordN (Map.mapKeys A.toValue (Map.map getType dict)) (EmptyRecordN Born)
    let recordCon = CEqual region Record recordType expected

    let vars = Map.foldr (\(v, _, _) vs -> v : vs) [] dict
    let cons = Map.foldr (\(_, _, c) cs -> c : cs) [recordCon] dict

    return $ exists vars (CAnd cons)

constrainField :: RTV -> Can.Expr -> IO (Variable, Type, Constraint)
constrainField rtv expr =
  do
    var <- mkFlexVar
    let tipe = VarN var
    con <- constrain rtv expr (NoExpectation tipe)
    return (var, tipe, con)

-- CONSTRAIN RECORD UPDATE

constrainUpdate :: RTV -> A.Region -> Can.Expr -> Map.Map (A.Located Name.Name) Can.FieldUpdate -> Expected Type -> IO Constraint
constrainUpdate rtv region expr locatedFields expected =
  do
    extVar <- mkFlexVar
    let fields = Map.mapKeys A.toValue locatedFields
    fieldDict <- Map.traverseWithKey (constrainUpdateField rtv region) fields

    recordVar <- mkFlexVar
    let recordType = VarN recordVar
    let fieldsType = RecordN (Map.map (\(_, t, _) -> t) fieldDict) (VarN extVar)

    -- NOTE: fieldsType is separate so that Error propagates better
    let fieldsCon = CEqual region Record recordType (NoExpectation fieldsType)
    let recordCon = CEqual region Record recordType expected

    let vars = Map.foldr (\(v, _, _) vs -> v : vs) [recordVar, extVar] fieldDict
    let cons = Map.foldr (\(_, _, c) cs -> c : cs) [recordCon] fieldDict

    con <- constrain rtv expr (FromContext region (RecordUpdateKeys fields) recordType)

    return $ exists vars $ CAnd (fieldsCon : con : cons)

constrainUpdateField :: RTV -> A.Region -> Name.Name -> Can.FieldUpdate -> IO (Variable, Type, Constraint)
constrainUpdateField rtv region field (Can.FieldUpdate _ expr) =
  do
    var <- mkFlexVar
    let tipe = VarN var
    con <- constrain rtv expr (FromContext region (RecordUpdateValue field) tipe)
    return (var, tipe, con)

-- CONSTRAIN DESTRUCTURES

constrainDestruct :: RTV -> A.Region -> Can.Pattern -> Can.Expr -> Constraint -> IO Constraint
constrainDestruct rtv region pattern expr bodyCon =
  do
    patternVar <- mkFlexVar
    let patternType = VarN patternVar

    (Pattern.State headers pvars revCons) <-
      Pattern.add pattern (PNoExpectation patternType) Pattern.emptyState

    exprCon <-
      constrain rtv expr (FromContext region Destructure patternType)

    -- D157: a destructuring has no argument patterns, so it generalizes no
    -- class-constrained variable either (review-2026-11-21 T1): `{ a, b } =
    -- { a = 1, b = 2 }` used at `Int` and at `Float` lowered an `i32` into a
    -- `Float` add.
    return $ CRestrict $ CLet [] (patternVar : pvars) headers (CAnd (reverse (exprCon : revCons))) bodyCon

-- CONSTRAIN DEF

constrainDef :: RTV -> Can.Def -> Constraint -> IO Constraint
constrainDef rtv def bodyCon =
  case def of
    Can.Def nid (A.At region name) args expr ->
      do
        (Args vars tipe resultType (Pattern.State headers pvars revCons)) <-
          constrainArgs args

        exprCon <-
          constrain rtv expr (NoExpectation resultType)

        -- D157: a definition with no argument patterns and no annotation
        -- generalizes no class-constrained variable (`classes.md` §0.3).
        let restrict = if null args then CRestrict else id
        return $
          recordDefType nid region tipe $
            restrict $
              CLet
                { _rigidVars = [],
                  _flexVars = vars,
                  _header = Map.singleton name (A.At region tipe),
                  _headerCon =
                    CLet
                      { _rigidVars = [],
                        _flexVars = pvars,
                        _header = headers,
                        _headerCon = CAnd (reverse revCons),
                        _bodyCon = exprCon
                      },
                  _bodyCon = bodyCon
                }
    Can.TypedDef (A.At region name) freeVars typedArgs expr srcResultType refinements ->
      do
        let newNames = Map.difference freeVars rtv
        newRigids <- Map.traverseWithKey nameToRigid newNames
        let newRtv = Map.union rtv (Map.map VarN newRigids)

        (TypedArgs tipe resultType (Pattern.State headers pvars revCons)) <-
          constrainTypedArgs newRtv name typedArgs srcResultType

        let expected = FromAnnotation name (length typedArgs) TypedBody resultType
        exprCon <-
          constrain newRtv expr expected

        refinementCon <- constrainRefinements newRtv refinements

        return $
          CLet
            { _rigidVars = Map.elems newRigids,
              _flexVars = [],
              _header = Map.singleton name (A.At region tipe),
              _headerCon =
                CAnd
                  [ CLet
                      { _rigidVars = [],
                        _flexVars = pvars,
                        _header = headers,
                        _headerCon = CAnd (reverse revCons),
                        _bodyCon = exprCon
                      },
                    refinementCon
                  ],
              _bodyCon = bodyCon
            }

-- | Each predicate of a signature as a 'Bool' (geng-lang @m4-refine.md@
-- §RF17), with the signature's names bound to their declared types. Those
-- types share the definition's rigid variables, so @(a : Array x)@ is the
-- signature's @x@; and a predicate's operators were given 'Int' signatures
-- when it was canonicalized, so a predicate on 'Float's does not type. A
-- @let@'s predicate may read an argument of a signature around it (D823),
-- bound at its type there, whose variables are the enclosing definition's
-- rigid ones and so already in the 'RTV'.
constrainRefinements :: RTV -> [Can.Refinement] -> IO Constraint
constrainRefinements rtv refinements =
  if null refinements
    then return CTrue
    else do
      let own = [(name, tipe) | Can.Refinement _ _ name tipe _ _ _ _ <- refinements]
          enclosing = [(Can._enc_name e, Can._enc_type e) | r <- refinements, e <- Can._ref_enclosing r]
          -- Each name is bound under one no program can write, and each
          -- predicate renamed to read it, as a contract's is: in the solver's
          -- scope an outer binding of the same name is found first, so
          -- @(n : Int where Bitwise.complement n > 0)@ beside a top-level @n :
          -- UInt8@ was typed, and its instance chosen, at @UInt8@
          -- (review-2026-11-21 R2). Types are recorded by node.
          names = map (A.toValue . fst) (own ++ enclosing)
          renamed predicate = foldr (\n -> renameLocal n (signatureName n)) predicate names
          types = Map.fromList [(signatureName (A.toValue n), t) | (n, t) <- own ++ enclosing]
      header <-
        Map.fromList
          <$> traverse
            ( \(A.At region name, tipe) ->
                (,) (signatureName name) . A.At region <$> Instantiate.fromSrcType rtv tipe
            )
            (own ++ enclosing)
      predicateCons <-
        traverse
          ( \(Can.Refinement _ _ (A.At _ name) _ maybePredicate _ _ _) ->
              case maybePredicate of
                Nothing ->
                  return CTrue
                Just predicate ->
                  constrain rtv (atInt types (renamed predicate)) (FromContext (Can.exprRegion predicate) (Refinement name) Type.bool)
          )
          refinements
      return $
        CLet
          { _rigidVars = [],
            _flexVars = [],
            _header = header,
            _headerCon = CTrue,
            _bodyCon = CAnd predicateCons
          }

-- | A constructor's contract (geng-lang @m4-refine-t1.md@ TO13): its predicate
-- a 'Bool', its name bound at the constructor's argument type, whose variables
-- are flexible, as a signature's predicate is typed.
constrainCtorRefinement :: Can.Type -> Can.AliasRefinement -> IO Constraint
constrainCtorRefinement argType (Can.AliasRefinement name predicate0 _) =
  do
    let vars = Map.keys (CanType.addFreeVars Map.empty argType)
        region = Can.exprRegion predicate0
        -- The predicate's name is bound under one no program can write, since
        -- a value of the module's with the same name would be found first
        -- (an outer name wins in the solver's scope; nothing may shadow):
        -- @keys@ for @Keys@ beside a value @keys@ (geng-lang
        -- @m4-refine-t1.md@ TO17). Types are recorded by node, not by name.
        -- The name written follows the prefix, for an error to show
        -- ('Reporting.Error.Type.shownLocal', review-2026-11-21 R23).
        self = hidden "$refined$" name
        predicate = renameLocal name self predicate0
    flexes <- traverse (\v -> nameToFlex v []) vars
    let rtv = Map.fromList (zip vars (map VarN flexes))
    tipe <- Instantiate.fromSrcType rtv argType
    predicateCon <- constrain rtv (atInt (Map.singleton self argType) predicate) (FromContext region (Refinement name) Type.bool)
    return $
      CLet
        { _rigidVars = [],
          _flexVars = flexes,
          _header = Map.singleton self (A.At region tipe),
          _headerCon = CTrue,
          _bodyCon = predicateCon
        }

-- | An element a record alias's field names (geng-lang @m4-refine-wrap.md@
-- §WR32): its predicate a @Bool@, the record of the alias's body and the
-- element of its type, each bound under a name no program can write, as a
-- contract's is.
constrainFieldElement :: Can.Type -> Can.FieldElement -> IO Constraint
constrainFieldElement recordType (Can.FieldElement _ record name elementType predicate0 _) =
  do
    let region = Can.exprRegion predicate0
        self = hidden "$refined$" record
        element = hidden "$element$" name
        predicate = renameLocal name element (renameLocal record self predicate0)
        types = Map.fromList [(self, recordType), (element, elementType)]
    recordTipe <- Instantiate.fromSrcType Map.empty recordType
    elementTipe <- Instantiate.fromSrcType Map.empty elementType
    predicateCon <- constrain Map.empty (atInt types predicate) (FromContext region (Refinement name) Type.bool)
    return $
      CLet
        { _rigidVars = [],
          _flexVars = [],
          _header = Map.fromList [(self, A.At region recordTipe), (element, A.At region elementTipe)],
          _headerCon = CTrue,
          _bodyCon = predicateCon
        }

-- | An element a constructor's record's field names (geng-lang
-- @m4-refine-wrap.md@ §WR62): its predicate a @Bool@ of the element alone,
-- bound under a name no program can write, the type's variables flexible, as
-- a contract's are.
constrainCtorElement :: Can.Refinement -> IO Constraint
constrainCtorElement r =
  case Can._ref_predicate r of
    Nothing -> return CTrue
    Just predicate0 ->
      do
        let elementType = Can._ref_type r
            A.At _ name = Can._ref_name r
            vars = Map.keys (CanType.addFreeVars Map.empty elementType)
            region = Can.exprRegion predicate0
            element = Name.fromChars "$element"
            predicate = renameLocal name element predicate0
        flexes <- traverse (\v -> nameToFlex v []) vars
        let rtv = Map.fromList (zip vars (map VarN flexes))
        tipe <- Instantiate.fromSrcType rtv elementType
        predicateCon <- constrain rtv (atInt (Map.singleton element elementType) predicate) (FromContext region (Refinement name) Type.bool)
        return $
          CLet
            { _rigidVars = [],
              _flexVars = flexes,
              _header = Map.singleton element (A.At region tipe),
              _headerCon = CTrue,
              _bodyCon = predicateCon
            }

-- | A predicate with one local name read as another, each node keeping its
-- number.
-- | A signature's name as 'constrainRefinements' binds it: one no program
-- can write, so that no value in scope is found in its place.
signatureName :: Name.Name -> Name.Name
signatureName n =
  Name.fromChars ("$sig$" ++ Name.toChars n)

-- | A predicate's name bound under a prefix no program can write, the name
-- written after it for an error to show ('Reporting.Error.Type.shownLocal').
hidden :: String -> Name.Name -> Name.Name
hidden prefix name =
  Name.fromChars (prefix ++ Name.toChars name)

renameLocal :: Name.Name -> Name.Name -> Can.Expr -> Can.Expr
renameLocal from to (Can.Expr nid region expr) =
  let go = renameLocal from to
   in Can.Expr nid region $
        case expr of
          Can.VarLocal n | n == from -> Can.VarLocal to
          Can.Negate inner -> Can.Negate (go inner)
          Can.Call func args -> Can.Call (go func) (map go args)
          Can.Binop op target annotation left right -> Can.Binop op target annotation (go left) (go right)
          Can.Access inner f -> Can.Access (go inner) f
          other -> other

-- | A predicate with its operators' signatures for the type checker: @&&@
-- and @||@ on 'Bool's, and @==@ and @/=@ between two conditions on 'Bool's
-- (geng-lang @m4-refine-t1.md@ Dnene17). The arithmetic and the comparisons
-- keep their classes' own signatures, so a predicate is about whichever of
-- the eight integer types its names are, a bare literal takes the type of
-- what it is compared with, and two types compared do not unify, as in code
-- (geng-lang @m4-refine-wrap.md@ §WR15, Dgmk15). Until then D822 gave them
-- 'Int' signatures, since the checker reasoned about 'Int' alone. Only what
-- the checker sees changes; the canonical predicate keeps each operator's own
-- annotation for the elaborator, which gives @==@ the instance its operands'
-- type takes.
atInt :: Map.Map Name.Name Can.Type -> Can.Expr -> Can.Expr
atInt types (Can.Expr nid region expr) =
  Can.Expr nid region $
    case expr of
      Can.Binop op target _ left right
        | CanType.equatesConditions (CanType.boolPath types) op left right ->
            Can.Binop op target boolSignature (atInt types left) (atInt types right)
      Can.Binop op target annotation left right ->
        Can.Binop op target (maybe annotation id (intSignature op)) (atInt types left) (atInt types right)
      Can.Negate inner -> Can.Negate (atInt types inner)
      Can.Call func args -> Can.Call func (map (atInt types) args)
      _ -> expr

boolSignature :: Can.Annotation
boolSignature =
  let canBool = Can.TType ModuleName.basics Name.bool []
   in Can.Forall Map.empty (Can.TLambda canBool (Can.TLambda canBool canBool))

intSignature :: Name.Name -> Maybe Can.Annotation
intSignature op =
  let canBool = Can.TType ModuleName.basics Name.bool []
      sig left right answer = Just (Can.Forall Map.empty (Can.TLambda left (Can.TLambda right answer)))
   in case Name.toChars op of
        o
          | o `elem` ["&&", "||"] -> sig canBool canBool canBool
        _ -> Nothing

-- CONSTRAIN RECURSIVE DEFS

data Info = Info
  { _vars :: [Variable],
    _cons :: [Constraint],
    _headers :: Map.Map Name.Name (A.Located Type)
  }

emptyInfo :: Info
emptyInfo =
  Info [] [] Map.empty

constrainRecursiveDefs :: RTV -> [Can.Def] -> Constraint -> IO Constraint
constrainRecursiveDefs rtv defs bodyCon =
  recDefsHelp rtv defs bodyCon emptyInfo emptyInfo

-- | Every unannotated member's argument and result variables are introduced
-- in the group's own 'CLet', so that the group is generalized once, together
-- (D482, geng-lang @docs/pre-m3-tail.md@ §MT6).
--
-- Stock (and Elm, whose code this is) seeded each member's pattern state with
-- the variables of the members before it and kept only the last member's for
-- the group, so a member's variables were introduced in the /next/ member's
-- pattern 'CLet' and generalized when that one closed, before the rest of the
-- group and the body had used them. @pick : a -> a -> Int -> a@ with a local
-- pair over @x@ and @y@ was refused at @String@ (compiler#389, elm#1766), and
-- the node types Core records disagreed with the body: a parameter left
-- @number@ beside the @Int@ it is added to.
--
-- D157 holds of a group too (review-2026-11-21 T1): a member with no argument
-- patterns, @count = \x -> ... count (x - 1) ...@, is a value however it
-- recurses, so a group with one generalizes no class-constrained variable.
-- Before, the group's 'CLet' generalized it, every use checked against its own
-- copy, and 'Type.Resolve' closed the definition to the default, so Core had
-- @count : Int -> Int@ applied to a @Float@.
recDefsHelp :: RTV -> [Can.Def] -> Constraint -> Info -> Info -> IO Constraint
recDefsHelp rtv defs bodyCon rigidInfo flexInfo =
  recDefsWith (any argumentless defs) rtv defs bodyCon rigidInfo flexInfo
  where
    argumentless def =
      case def of
        Can.Def _ _ args _ -> null args
        Can.TypedDef {} -> False

recDefsWith :: Bool -> RTV -> [Can.Def] -> Constraint -> Info -> Info -> IO Constraint
recDefsWith restricted rtv defs bodyCon rigidInfo flexInfo =
  case defs of
    [] ->
      do
        let (Info rigidVars rigidCons rigidHeaders) = rigidInfo
        let (Info flexVars flexCons flexHeaders) = flexInfo
        let restrict = if restricted then CRestrict else id
        return $
          CLet rigidVars [] rigidHeaders CTrue $
            restrict $
              CLet [] flexVars flexHeaders (CLet [] [] flexHeaders CTrue (CAnd flexCons)) $
                CAnd [CAnd rigidCons, bodyCon]
    def : otherDefs ->
      case def of
        Can.Def nid (A.At region name) args expr ->
          do
            let (Info flexVars flexCons flexHeaders) = flexInfo

            (Args newFlexVars tipe resultType (Pattern.State headers pvars revCons)) <-
              argsHelp args Pattern.emptyState

            exprCon <-
              constrain rtv expr (NoExpectation resultType)

            let defCon =
                  CLet
                    { _rigidVars = [],
                      _flexVars = pvars,
                      _header = headers,
                      _headerCon = CAnd (reverse revCons),
                      _bodyCon = exprCon
                    }

            recDefsWith restricted rtv otherDefs bodyCon rigidInfo $
              Info
                { _vars = newFlexVars ++ flexVars,
                  _cons = recordDefType nid region tipe defCon : flexCons,
                  _headers = Map.insert name (A.At region tipe) flexHeaders
                }
        Can.TypedDef (A.At region name) freeVars typedArgs expr srcResultType refinements ->
          do
            let newNames = Map.difference freeVars rtv
            newRigids <- Map.traverseWithKey nameToRigid newNames
            let newRtv = Map.union rtv (Map.map VarN newRigids)

            (TypedArgs tipe resultType (Pattern.State headers pvars revCons)) <-
              constrainTypedArgs newRtv name typedArgs srcResultType

            exprCon <-
              constrain newRtv expr $
                FromAnnotation name (length typedArgs) TypedBody resultType

            refinementCon <- constrainRefinements newRtv refinements

            let defCon =
                  CAnd
                    [ CLet
                        { _rigidVars = [],
                          _flexVars = pvars,
                          _header = headers,
                          _headerCon = CAnd (reverse revCons),
                          _bodyCon = exprCon
                        },
                      refinementCon
                    ]

            let (Info rigidVars rigidCons rigidHeaders) = rigidInfo
            recDefsWith
              restricted
              rtv
              otherDefs
              bodyCon
              ( Info
                  { _vars = Map.foldr (:) rigidVars newRigids,
                    _cons = CLet (Map.elems newRigids) [] Map.empty defCon CTrue : rigidCons,
                    _headers = Map.insert name (A.At region tipe) rigidHeaders
                  }
              )
              flexInfo

-- CONSTRAIN ARGS

data Args = Args
  { _a_vars :: [Variable],
    _a_type :: Type,
    _a_result :: Type,
    _a_state :: Pattern.State
  }

constrainArgs :: [Can.Pattern] -> IO Args
constrainArgs args =
  argsHelp args Pattern.emptyState

argsHelp :: [Can.Pattern] -> Pattern.State -> IO Args
argsHelp args state =
  case args of
    [] ->
      do
        resultVar <- mkFlexVar
        let resultType = VarN resultVar
        return $ Args [resultVar] resultType resultType state
    pattern : otherArgs ->
      do
        argVar <- mkFlexVar
        let argType = VarN argVar

        (Args vars tipe result newState) <-
          argsHelp otherArgs
            =<< Pattern.add pattern (PNoExpectation argType) state

        return (Args (argVar : vars) (FunN argType tipe) result newState)

-- CONSTRAIN TYPED ARGS

data TypedArgs = TypedArgs
  { _t_type :: Type,
    _t_result :: Type,
    _t_state :: Pattern.State
  }

constrainTypedArgs :: Map.Map Name.Name Type -> Name.Name -> [(Can.Pattern, Can.Type)] -> Can.Type -> IO TypedArgs
constrainTypedArgs rtv name args srcResultType =
  typedArgsHelp rtv name Index.first args srcResultType Pattern.emptyState

typedArgsHelp :: Map.Map Name.Name Type -> Name.Name -> Index.ZeroBased -> [(Can.Pattern, Can.Type)] -> Can.Type -> Pattern.State -> IO TypedArgs
typedArgsHelp rtv name index args srcResultType state =
  case args of
    [] ->
      do
        resultType <- Instantiate.fromSrcType rtv srcResultType
        return $ TypedArgs resultType resultType state
    (pattern@(A.At region _), srcType) : otherArgs ->
      do
        argType <- Instantiate.fromSrcType rtv srcType
        let expected = PFromContext region (PTypedArg name index) argType

        (TypedArgs tipe resultType newState) <-
          typedArgsHelp rtv name (Index.next index) otherArgs srcResultType
            =<< Pattern.add pattern expected state

        return (TypedArgs (FunN argType tipe) resultType newState)
