{-# LANGUAGE BangPatterns #-}
{-# OPTIONS_GHC -Wall #-}

-- | Every record named as an alias made a record that names nothing
-- (geng-lang @m4-refine-t1.md@ TO31, Dnene67).
--
-- Lowering names a closed record where the type checker's type for it is a
-- record alias, for the refinement checker, which reads Core before any pass
-- runs. The passes compare types by identity and name their copies by them,
-- so a named and an unnamed record would be two types to them; 'aliases' is
-- run before the passes and before any backend reads a module, and what they
-- see is the Core they saw before the names were there.
module Core.Erase
  ( aliases,
    eraseType,
  )
where

import Core.AST qualified as Core
import Core.Pass.Specialize qualified as Specialize
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef)
import Data.IntMap.Strict qualified as IntMap
import System.IO.Unsafe (unsafePerformIO)

-- | A type with every named record in it unnamed; the type itself when it
-- holds none.
--
-- Each type is erased once a run (TO31): types are interned, and a module
-- names one record type at every node that holds it, so an update of an
-- n-field record erased afresh at each of its n nodes was n² (the
-- @scaling@ gate's @source/records@ at 250 fields).
eraseType :: Core.Type -> Core.Type
eraseType t
  | not (Core.typeHasAlias t) = t
  | otherwise =
      unsafePerformIO $
        do
          known <- readIORef erased
          case IntMap.lookup (Core.typeId t) known of
            Just e -> return e
            Nothing ->
              do
                let !e = erase1 t
                atomicModifyIORef' erased (\table -> (IntMap.insert (Core.typeId t) e table, ()))
                return e

erase1 :: Core.Type -> Core.Type
erase1 t =
  case t of
    Core.TVar _ -> t
    Core.TCon name args -> Core.TCon name (map eraseType args)
    Core.TFun args result -> Core.TFun (map eraseType args) (eraseType result)
    Core.TRecord fields row -> Core.TRecord [(field, eraseType ft) | (field, ft) <- fields] row
    Core.TForall vars constraints body -> Core.TForall vars [Core.CClass c (eraseType ct) | Core.CClass c ct <- constraints] (eraseType body)

-- | What each named type erased to, by its id in this run's table.
erased :: IORef (IntMap.IntMap Core.Type)
erased = unsafePerformIO (newIORef IntMap.empty)
{-# NOINLINE erased #-}

-- | A module with every type in it erased: its definitions, its data's
-- fields, its classes and instances, its externs, aliases, signatures,
-- contracts and invariants.
aliases :: Core.Module -> Core.Module
aliases m =
  m
    { Core._moduleData = map dataDecl (Core._moduleData m),
      Core._moduleClasses = map classDecl (Core._moduleClasses m),
      Core._moduleInstances = map instanceDecl (Core._moduleInstances m),
      Core._moduleDefs = map bind (Core._moduleDefs m),
      Core._moduleExterns = map extern (Core._moduleExterns m),
      Core._moduleAliases = map alias (Core._moduleAliases m),
      Core._moduleSignatures = map signature (Core._moduleSignatures m),
      Core._moduleTyped = map binder (Core._moduleTyped m)
    }
  where
    expr = Specialize.retype eraseType
    binder b = b {Core._binderType = eraseType (Core._binderType b)}
    bind (Core.Bind b v) = Core.Bind (binder b) (expr v)
    named n =
      n
        { Core._namedBinder = binder (Core._namedBinder n),
          Core._namedPredicate = fmap expr (Core._namedPredicate n)
        }
    dataDecl d = d {Core._dataCtors = map ctor (Core._dataCtors d)}
    ctor c =
      c
        { Core._ctorFields = map eraseType (Core._ctorFields c),
          Core._ctorRefinement = fmap named (Core._ctorRefinement c),
          Core._ctorElements = map named (Core._ctorElements c)
        }
    classDecl c = c {Core._classMethods = [(name, eraseType t) | (name, t) <- Core._classMethods c]}
    instanceDecl i =
      i
        { Core._instHead = eraseType (Core._instHead i),
          Core._instMethods = [(name, expr e) | (name, e) <- Core._instMethods i]
        }
    extern e = e {Core._externBinder = binder (Core._externBinder e)}
    alias a =
      a
        { Core._aliasType = eraseType (Core._aliasType a),
          Core._aliasInvariant = fmap named (Core._aliasInvariant a),
          Core._aliasElements = [fe {Core._feNamed = named (Core._feNamed fe)} | fe <- Core._aliasElements a]
        }
    signature s =
      s
        { Core._sigBinder = binder (Core._sigBinder s),
          Core._sigNamed = map named (Core._sigNamed s)
        }
