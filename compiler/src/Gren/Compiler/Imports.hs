module Gren.Compiler.Imports
  ( defaults,
    defaultNames,
  )
where

import AST.Source qualified as Src
import AST.SourceComments qualified as SC
import Data.Name qualified as Name
import Gren.ModuleName qualified as ModuleName
import Reporting.Annotation qualified as A

-- DEFAULTS

defaults :: [Src.Import]
defaults =
  [ import_ ModuleName.basics Nothing Src.Open,
    import_ ModuleName.debug Nothing closed,
    -- `Inspect` exposes its class, and D121 makes that expose `inspect` with
    -- it, so every program has the method in scope without importing anything
    -- (§G43.1). The class could not go in `Basics`: `inspect : a -> String`
    -- names `String`, and `String` imports `Basics` (§G24.3).
    import_ ModuleName.inspect Nothing (typeClosed Name.inspectClass),
    import_ ModuleName.array Nothing (typeClosed Name.array),
    import_ ModuleName.maybe Nothing (typeOpen Name.maybe),
    import_ ModuleName.result Nothing (typeOpen Name.result),
    import_ ModuleName.string Nothing (typeClosed Name.string),
    import_ ModuleName.char Nothing (typeClosed Name.char)
  ]

-- | The modules every module imports without writing it. They alone keep
-- core's name when a project or a dependency has a module of one
-- (geng-lang gren-open-issues.md Dnene137).
defaultNames :: [Name.Name]
defaultNames =
  [name | Src.Import (A.At _ name) _ _ _ _ <- defaults]

import_ :: ModuleName.Canonical -> Maybe Name.Name -> Src.Exposing -> Src.Import
import_ (ModuleName.Canonical _ name) maybeAlias exposing =
  let maybeAliasWithComments = fmap (,(SC.ImportAliasComments [] [])) maybeAlias
   in Src.Import (A.At A.zero name) maybeAliasWithComments exposing Nothing (SC.ImportComments [] [])

-- EXPOSING

closed :: Src.Exposing
closed =
  Src.Explicit []

typeOpen :: Name.Name -> Src.Exposing
typeOpen name =
  Src.Explicit [Src.Upper (A.At A.zero name) (Src.Public A.zero)]

typeClosed :: Name.Name -> Src.Exposing
typeClosed name =
  Src.Explicit [Src.Upper (A.At A.zero name) Src.Private]
