/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.AssociativeNormalModalLogicPowersetUnionFrameIsAssociative

/-! # Tests for the associativity of the powerset-union frame -/

namespace CSLibExtTest.Logic.AssociativeNormalModalLogicPowersetUnionFrameIsAssociative

open AssociativeModalLogic AssociativeModalLogic.Wanted

-- The ternary relation of the frame relates `{0, 1}` to `{0}` and `{1}`.
example : Frame.rel powersetUnionFrame ({0, 1} : Set ℕ) {0} {1} :=
  (Set.singleton_union (a := 0) (s := {1})).symm

-- Splitting `{0, 1, 2}` first into `{0, 1}` and `{2}` and then `{0, 1}` into `{0}` and `{1}`
-- gives, by associativity, a split of `{0, 1, 2}` into `{0}` and a set that splits into `{1}`
-- and `{2}`.
example : ∃ z, Frame.rel powersetUnionFrame ({0, 1, 2} : Set ℕ) {0} z ∧
    Frame.rel powersetUnionFrame z {1} {2} :=
  (powersetUnionFrame_isAssociative {0, 1, 2} {0} {1} {2}).mp
    ⟨{0, 1}, by
      change ({0, 1, 2} : Set ℕ) = {0, 1} ∪ {2}
      ext n
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
      tauto,
      (Set.singleton_union (a := 0) (s := {1})).symm⟩

-- Every formula valid on all associative frames is in the frame's logic.
example (φ : Formula ℕ) (h : AK2.{0, 0} φ) : φ ∈ powersetUnionLogic :=
  h (Set ℕ) powersetUnionFrame powersetUnionFrame_isAssociative

-- Associativity makes the subsets of the frame a Boolean semigroup under the binary diamond.
example : BooleanSemigroup (Set (Set ℕ)) :=
  Frame.complexAlgebra powersetUnionFrame powersetUnionFrame_isAssociative

end CSLibExtTest.Logic.AssociativeNormalModalLogicPowersetUnionFrameIsAssociative
