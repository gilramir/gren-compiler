{-# LANGUAGE OverloadedStrings #-}

-- | Core's well-formedness (geng-lang @docs/review-2026-11-21.md@ §8.5):
-- what `Core.Lint.check` holds a pass's Core to, each shown to pass when it
-- holds and to be found when it does not.
module Core.LintSpec where

import Core.AST qualified as Core
import Core.Lint qualified as Lint
import Core.Prim qualified as Prim
import Data.Map qualified as Map
import Data.Name (Name)
import Gren.ModuleName qualified as ModuleName
import Gren.Package qualified as Pkg
import Test.Hspec

spec :: Spec
spec = do
  describe "well-formed Core" $ do
    it "has nothing to say of a function using its parameter" $
      lint [bind "f" (lam ["n"] (var "n"))] `shouldBe` []

    it "lets a let's binder be read in its body and a global be called" $
      lint
        [ bind "g" (lam ["n"] (var "n")),
          bind "f" (lam ["n"] (node (Core.ELet [bind "m" (var "n")] (call (globalE "g") [var "m"]))))
        ]
        `shouldBe` []

  describe "what it finds" $ do
    it "a variable no binder brings into scope" $
      lint [bind "f" (lam ["n"] (var "k"))] `shouldSatisfy` mentions "not in scope"

    it "a global the program binds nowhere" $
      lint [bind "f" (lam ["n"] (globalE "missing"))] `shouldSatisfy` mentions "bound nowhere"

    it "a binder shadowing one in scope" $
      lint [bind "f" (lam ["n"] (lam ["n"] (var "n")))] `shouldSatisfy` mentions "shadows"

    it "a top-level name bound twice" $
      lint [bind "f" one, bind "f" one] `shouldSatisfy` mentions "bound twice"

    it "a call past its function's parameters" $
      lint
        [ bind "g" (Core.Expr (Core.ELam [binder "a"] one) (Core.TFun [intT] intT) span0),
          bind "f" (lam ["n"] (call (Core.Expr (Core.EGlobal (Core.QualName home "g")) (Core.TFun [intT] intT) span0) [var "n", var "n"]))
        ]
        `shouldSatisfy` mentions "gives 2 argument(s) to a function of 1"

    it "lets a call short of its function's parameters be" $
      lint
        [ bind "g" (Core.Expr (Core.ELam [binder "a", binder "b"] one) (Core.TFun [intT, intT] intT) span0),
          bind "f" (lam ["n"] (call (Core.Expr (Core.EGlobal (Core.QualName home "g")) (Core.TFun [intT, intT] intT) span0) [var "n"]))
        ]
        `shouldBe` []

    -- review-2026-11-21 T10: T1's Core applied an Int -> Int to a Float
    it "an argument of a type its parameter's can never be" $
      lint
        [ bind "g" (Core.Expr (Core.ELam [binder "a"] one) (Core.TFun [intT] intT) span0),
          bind "f" (lam ["n"] (call (Core.Expr (Core.EGlobal (Core.QualName home "g")) (Core.TFun [intT] intT) span0) [Core.Expr (Core.ELit (Core.LFloat 1.5)) floatT span0]))
        ]
        `shouldSatisfy` mentions "argument 1 is Basics.Float where its parameter is Basics.Int"

    it "the same inside a type: an Array Float where an Array Int is asked for" $
      lint
        [ bind "f" (lam ["n"] (call (Core.Expr (Core.EGlobal (Core.QualName home "f")) (Core.TFun [arrayOf intT] intT) span0) [Core.Expr (Core.EVar "n") (arrayOf floatT) span0]))
        ]
        `shouldSatisfy` mentions "where its parameter is Array.Array Basics.Int"

    it "lets a type variable match anything, as the passes leave them renamed" $
      lint
        [ bind "g" (Core.Expr (Core.ELam [binder "a"] one) (Core.TFun [Core.TVar "a"] intT) span0),
          bind "f" (lam ["n"] (call (Core.Expr (Core.EGlobal (Core.QualName home "g")) (Core.TFun [Core.TVar "a"] intT) span0) [Core.Expr (Core.ELit (Core.LFloat 1.5)) floatT span0]))
        ]
        `shouldBe` []

    it "lets Mono's shapes match every type of their shape" $
      lint
        [ bind "g" (Core.Expr (Core.ELam [binder "a"] one) (Core.TFun [shapeT] intT) span0),
          bind "f" (lam ["n"] (call (Core.Expr (Core.EGlobal (Core.QualName home "g")) (Core.TFun [shapeT] intT) span0) [Core.Expr (Core.ELit (Core.LFloat 1.5)) floatT span0]))
        ]
        `shouldBe` []

    it "a jump to no join" $
      lint [bind "f" (lam ["n"] (node (Core.EJump "nowhere" [])))] `shouldSatisfy` mentions "no join"

  -- review-2026-11-21 §8.3 and P1, geng-lang m3-floatin.md §FI16: @edit@
  -- writes its second argument through dict_edit's node, @wrap@ writes its
  -- second by handing it to @edit@, @entry@ makes an owner and so writes
  -- nothing it is handed, and @get@ only reads
  describe "a read after a write in place" $ do
    it "lets a read come before the write" $
      lint (writers [bind "f" (lam ["o", "d"] (node (Core.ELet [bind "old" (get "d"), bind "d2" (wrap "o" "d")] (var "old"))))])
        `shouldBe` []

    it "finds a read moved past the write, P1's" $
      lint (writers [bind "f" (lam ["o", "d"] (node (Core.ELet [bind "d2" (wrap "o" "d"), bind "old" (get "d")] (var "old"))))])
        `shouldSatisfy` mentions "the local d is read after it was handed to a write in place"

    it "finds a read of another name the written value is bound to" $
      lint (writers [bind "f" (lam ["o", "d"] (node (Core.ELet [bind "e" (var "d"), bind "d2" (wrap "o" "e")] (get "d"))))])
        `shouldSatisfy` mentions "the local d is read after"

    it "lets one branch write and another read" $
      lint (writers [bind "f" (lam ["o", "d", "c"] (cases (var "c") [wrap "o" "d", get "d"]))])
        `shouldBe` []

    it "finds a read after a case one of whose branches wrote" $
      lint (writers [bind "f" (lam ["o", "d", "c"] (node (Core.ELet [bind "d2" (cases (var "c") [wrap "o" "d", var "d"])] (get "d"))))])
        `shouldSatisfy` mentions "the local d is read after"

    it "lets a join read what only the branch that does not write jumps with" $
      lint
        (writers [bind "f" (lam ["o", "d", "c"] (node (Core.EJoin [bind "j" (get "d")] (cases (var "c") [wrap "o" "d", node (Core.EJump "j" [])]))))])
        `shouldBe` []

    it "finds a join's read when a branch that wrote jumps to it" $
      lint
        (writers [bind "f" (lam ["o", "d", "c"] (node (Core.EJoin [bind "j" (get "d")] (cases (var "c") [node (Core.ELet [bind "d2" (wrap "o" "d")] (node (Core.EJump "j" []))), one]))))])
        `shouldSatisfy` mentions "the local d is read after"

    it "lets a loop's join rebind the name it wrote each time round" $
      lint
        ( writers
            [ bind "f" $
                lam ["o0", "d0"] $
                  node $
                    Core.EJoin
                      [bind "t" (lam ["o", "d"] (node (Core.ELet [bind "d2" (wrap "o" "d"), bind "n" (get "d2")] (node (Core.EJump "t" [var "o", var "d2"])))))]
                      (node (Core.EJump "t" [var "o0", var "d0"]))
            ]
        )
        `shouldBe` []

    it "lets a value handed to a loop's entry be read after" $
      lint (writers [bind "f" (lam ["d"] (node (Core.ELet [bind "r" (call (globalE "entry") [var "d"])] (get "d"))))])
        `shouldBe` []

    it "lets a value handed to a loop's entry the inliner opened be read after" $
      lint (writers [bind "f" (lam ["d"] (node (Core.ELet [bind "r" (call (globalE "wrap") [node (Core.EPrim (Prim.DictOp Prim.DictOwner) [one]), var "d"])] (get "d"))))])
        `shouldBe` []

lint :: [Core.Bind] -> [String]
lint defs = Lint.check (Map.singleton home (modul defs))

mentions :: String -> [String] -> Bool
mentions needle found =
  any (contains needle) found
  where
    contains n hay = n `elem` [take (length n) (drop i hay) | i <- [0 .. length hay]]

home :: ModuleName.Canonical
home = ModuleName.Canonical Pkg.application "Main"

span0 :: Core.Span
span0 = Core.Span (Core.FileId 0) 1 1 1 1

intT :: Core.Type
intT = Core.TCon (Core.QualName (ModuleName.Canonical Pkg.core "Basics") "Int") []

floatT :: Core.Type
floatT = Core.TCon (Core.QualName (ModuleName.Canonical Pkg.core "Basics") "Float") []

shapeT :: Core.Type
shapeT = Core.TCon (Core.QualName (ModuleName.Canonical Pkg.core "Basics") "$I4") []

arrayOf :: Core.Type -> Core.Type
arrayOf t = Core.TCon (Core.QualName (ModuleName.Canonical Pkg.core "Array") "Array") [t]

node :: Core.Expr_ -> Core.Expr
node v = Core.Expr v intT span0

binder :: Name -> Core.Binder
binder n = Core.Binder n intT span0

var :: Name -> Core.Expr
var n = node (Core.EVar n)

globalE :: Name -> Core.Expr
globalE n = node (Core.EGlobal (Core.QualName home n))

one :: Core.Expr
one = node (Core.ELit (Core.LInt 1))

lam :: [Name] -> Core.Expr -> Core.Expr
lam names body = node (Core.ELam (map binder names) body)

call :: Core.Expr -> [Core.Expr] -> Core.Expr
call fn args = node (Core.EApp fn args)

bind :: Name -> Core.Expr -> Core.Bind
bind n value = Core.Bind (binder n) value

modul :: [Core.Bind] -> Core.Module
modul defs =
  Core.Module
    { Core._moduleName = home,
      Core._moduleFiles = Map.singleton (Core.FileId 0) home,
      Core._moduleData = [],
      Core._moduleClasses = [],
      Core._moduleInstances = [],
      Core._moduleDefs = defs,
      Core._moduleDefsRec = [],
      Core._moduleMain = Nothing,
      Core._moduleExports = [],
      Core._moduleExterns = [],
      Core._moduleInline = [],
      Core._moduleMeasures = [],
      Core._moduleAliases = [],
      Core._moduleSignatures = [],
      Core._moduleTyped = [],
      Core._moduleMeant = [],
      Core._moduleCandidates = []
    }

-- | The writers and the reader of "a read after a write in place", before
-- the definitions under test.
writers :: [Core.Bind] -> [Core.Bind]
writers defs =
  [ bind "edit" (lam ["o", "n"] (node (Core.EPrim (Prim.DictOp Prim.DictEdit) [var "o", var "n", one, one, one]))),
    bind "wrap" (lam ["o", "d"] (call (globalE "edit") [var "o", var "d"])),
    bind "entry" (lam ["d"] (call (globalE "wrap") [node (Core.EPrim (Prim.DictOp Prim.DictOwner) [one]), var "d"])),
    bind "get" (lam ["d"] (var "d"))
  ]
    ++ defs

wrap :: Name -> Name -> Core.Expr
wrap o d = call (globalE "wrap") [var o, var d]

get :: Name -> Core.Expr
get d = call (globalE "get") [var d]

-- | A case on @c@ with the first alternative at 1 and the second the rest.
cases :: Core.Expr -> [Core.Expr] -> Core.Expr
cases scrut alts =
  node (Core.ECase scrut (zipWith Core.Alt (Core.PLit (Core.LInt 1) : repeat Core.PWild) alts) Nothing)
