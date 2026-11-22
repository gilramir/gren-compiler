{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wall #-}

module Type.Instantiate
  ( FreeVars,
    fromSrcType,
  )
where

import AST.Canonical qualified as Can
import Data.Map.Strict ((!))
import Data.Map.Strict qualified as Map
import Data.Name qualified as Name
import Gren.ModuleName qualified as ModuleName
import Type.Type

-- FREE VARS

type FreeVars =
  Map.Map Name.Name Type

-- FROM SOURCE TYPE

fromSrcType :: Map.Map Name.Name Type -> Can.Type -> IO Type
fromSrcType freeVars sourceType =
  case sourceType of
    Can.TLambda arg result ->
      FunN
        <$> fromSrcType freeVars arg
        <*> fromSrcType freeVars result
    Can.TVar name ->
      return (freeVars ! name)
    Can.TType home name args ->
      AppN home name <$> traverse (fromSrcType freeVars) args
    Can.TAlias home name args aliasedType ->
      do
        targs <- traverse (traverse (fromSrcType freeVars)) args
        AliasN home name targs . nominalBody home name aliasedType
          <$> case aliasedType of
            Can.Filled _ realType ->
              fromSrcType freeVars realType
            Can.Holey _ realType ->
              fromSrcType (Map.fromList targs) realType
    Can.TRecord fields maybeExt ->
      RecordN
        <$> traverse (fromSrcFieldType freeVars) fields
        <*> case maybeExt of
          Nothing ->
            return (EmptyRecordN Written)
          Just ext ->
            return (freeVars ! ext)

fromSrcFieldType :: Map.Map Name.Name Type -> Can.FieldType -> IO Type
fromSrcFieldType freeVars (Can.FieldType _ tipe) =
  fromSrcType freeVars tipe


-- | A nominal alias's body, a closed record, ends its row in the alias
-- (geng-lang @m4-refine-t1.md@ Dnene68): a record is the alias's value when
-- its row ends there. An alias of another alias is that one's.
nominalBody :: ModuleName.Canonical -> Name.Name -> Can.AliasType -> Type -> Type
nominalBody home name aliasType real =
  case (aliasType, real) of
    (Can.Holey True _, RecordN fields (EmptyRecordN _)) -> RecordN fields (EmptyRecordN (Refined home name))
    (Can.Filled True _, RecordN fields (EmptyRecordN _)) -> RecordN fields (EmptyRecordN (Refined home name))
    _ -> real
