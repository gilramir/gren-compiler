-- | Which types hold an affine value: one declared @\@affine@ (geng-lang
-- @m4-own.md@ D921), an array transient or @Bytes.Owned@ among them, or one
-- that holds such a value in a field (review-2026-11-21 §8.3).
--
-- Two questions are asked of a type, and they differ at a type variable, a
-- function and an open record, which may stand for or carry anything:
--
-- +--------------------+-----------+-----------+----------------------------+
-- |                    | type var. | function  | open record's rest         |
-- +====================+===========+===========+============================+
-- | 'holds'            | no        | no        | no                         |
-- +--------------------+-----------+-----------+----------------------------+
-- | 'mayHold'          | yes       | yes       | yes                        |
-- +--------------------+-----------+-----------+----------------------------+
--
-- 'holds' is what the type says by itself, for a data type's field (whose
-- parameters a use of the type fills in) and for what a pass marks: an
-- in-place update is of a record that certainly holds an affine field
-- ("Core.Pass.InPlace"'s 'affineRec', whose memoized walk answers 'holds'
-- beside its own question). 'mayHold' is the conservative answer, for a pass
-- that must not move or share what an affine value might be inside
-- ("Core.Pass.FloatIn"'s refusal, D976). Asking 'holds' where 'mayHold' is
-- meant lets a generic value through; that is the mistake keeping the two
-- side by side is for.
module Core.Affine
  ( declared,
    holds,
    mayHold,
  )
where

import Core.AST qualified as Core
import Data.Set (Set)
import Data.Set qualified as Set

-- | The data types declared @\@affine@, and those one of whose constructors
-- has a field that 'holds' one, to a fixed point.
declared :: [Core.Module] -> Set Core.QualName
declared modules =
  let decls = concatMap Core._moduleData modules
      holdsIn known decl =
        Core._dataAffine decl
          || any (any (holds known) . Core._ctorFields) (Core._dataCtors decl)
      fixed known =
        let next = Set.fromList [Core._dataName d | d <- decls, holdsIn known d]
         in if next == known then known else fixed next
   in fixed Set.empty

-- | Whether the type, as written, holds a value of one of the @affine@ data
-- types: a type variable, a function and an open record's rest do not.
holds :: Set Core.QualName -> Core.Type -> Bool
holds affine t =
  case t of
    Core.TVar _ -> False
    Core.TFun _ _ -> False
    Core.TCon q args -> Set.member q affine || any (holds affine) args
    Core.TRecord fields _ -> any (holds affine . snd) fields
    Core.TForall _ _ body -> holds affine body

-- | Whether a value of the type can hold an affine one: a type variable, a
-- function (by what it captures) and an open record can.
mayHold :: Set Core.QualName -> Core.Type -> Bool
mayHold affine t =
  case t of
    Core.TVar _ -> True
    Core.TFun _ _ -> True
    Core.TCon q args -> Set.member q affine || any (mayHold affine) args
    Core.TRecord fields row -> row /= Nothing || any (mayHold affine . snd) fields
    Core.TForall _ _ body -> mayHold affine body
