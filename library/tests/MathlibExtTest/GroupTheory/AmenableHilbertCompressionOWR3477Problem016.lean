/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016
import Mathlib.Analysis.InnerProductSpace.Basic

open MathlibExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted

example : ∃ (G : Type) (_ : Group G) (S : Finset G), Subgroup.closure (S : Set G) = ⊤ ∧
    IsAmenable G ∧ ∃ α : ℝ, α < 1 / 2 ∧ ¬AttainsCompression G S α :=
  amenableCompressionBelowHalf_holds

-- The excluded exponent cannot be zero: the additive constant absorbs the whole lower bound.
example {G : Type} [Group G] (S : Finset G) : AttainsCompression G S 0 := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, fun _ => 0,
    1, 1, zero_lt_one, ?_, ?_⟩
  · intro g h
    simp [wordDist]
  · intro g h
    simp
