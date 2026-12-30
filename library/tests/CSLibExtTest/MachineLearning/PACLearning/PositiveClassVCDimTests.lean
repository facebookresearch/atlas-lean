/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.HalfspaceVCDim
import CSLibExt.MachineLearning.PACLearning.PositiveClassVCDim

/-! # Tests for VC dimension of positive sets and halfspaces -/

open Cslib.MachineLearning.PACLearning

namespace CSLibExtTest.MachineLearning.PACLearning

-- The zero function never predicts true, even on a nonempty domain.
example : positiveClass (⊥ : Submodule ℝ (ℕ → ℝ)) = {fun _ => false} := by
  ext c
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    rw [Submodule.mem_bot] at hf
    simp [hf]
  · rintro rfl
    exact ⟨0, by simp⟩

-- An unused real parameter does not contribute to the shattering bound.
example (s : Finset ℕ)
    (hs : SetShatters (positiveClass (0 : ℝ →ₗ[ℝ] (ℕ → ℝ)).range) ↑s) : s = ∅ := by
  have h := (positiveClass_range_card_le _ hs).1
  rw [LinearMap.range_zero, finrank_bot] at h
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)

-- The rank criterion detects an unbounded class despite the `ℕ`-valued supremum.
example {X : Type*} (F : Submodule ℝ (X → ℝ)) (h : ¬ FiniteDimensional ℝ F) :
    ¬ HasFiniteVCDim (positiveClass F) := by
  intro hfin
  obtain ⟨n, hn⟩ := hasFiniteVCDim_iff.mp hfin
  have hr := not_lt.mp (mt Module.rank_lt_aleph0_iff.mp h)
  obtain ⟨s, hs, hsh⟩ := (exists_shattered_positiveClass_iff F (n + 1)).2
    (Cardinal.natCast_le_aleph0.trans hr)
  exact Nat.not_succ_le_self n (hs.ge.trans (hn s hsh))

-- In dimension zero only the affine class can label the origin both ways.
example : vcDim (homogeneousHalfspaceClass 0) = 0 ∧ vcDim (halfspaceClass 0) = 1 :=
  ⟨(homogeneousHalfspaceClass_vcDim 0).2.1, halfspaceClass_vcDim 0⟩

#print axioms positiveClass
#print axioms exists_shattered_positiveClass_iff
#print axioms vcDim_positiveClass
#print axioms positiveClass_range
#print axioms positiveClass_range_card_le
#print axioms vcDim_positiveClass_range_of_surjective
#print axioms homogeneousHalfspaceClass_vcDim
#print axioms halfspaceClass_shatters
#print axioms halfspaceClass_vcDim

end CSLibExtTest.MachineLearning.PACLearning
