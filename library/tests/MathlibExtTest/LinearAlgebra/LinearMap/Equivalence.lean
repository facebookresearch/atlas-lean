/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.LinearMap.Equivalence

/-! # Tests for one-sided and two-sided equivalence of linear maps -/

open LinearMap

-- The two coordinate inclusions have the same kernel but different ranges.
example : ∃ B : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ), inl ℚ ℚ ℚ = B.toLinearMap ∘ₗ inr ℚ ℚ ℚ :=
  (ker_eq_iff_exists_linearEquiv_comp _ _).mp (by simp)

-- Both projections have full range, so a domain change suffices.
example : ∃ A : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ), fst ℚ ℚ ℚ = snd ℚ ℚ ℚ ∘ₗ A.toLinearMap :=
  (range_eq_iff_exists_comp_linearEquiv _ _).mp (by simp)

-- A codomain change cannot turn the second projection into the first.
example : ¬ ∃ B : ℚ ≃ₗ[ℚ] ℚ, fst ℚ ℚ ℚ = B.toLinearMap ∘ₗ snd ℚ ℚ ℚ := by
  rintro ⟨B, h⟩
  simpa using LinearMap.congr_fun h (1, 0)

-- Nullity distinguishes the zero map from the identity in dimension one.
example : ¬ ∃ (A B : ℚ ≃ₗ[ℚ] ℚ), (0 : ℚ →ₗ[ℚ] ℚ) = B.toLinearMap ∘ₗ id ∘ₗ A.toLinearMap := by
  rw [exists_linearEquiv_comp_comp_iff_finrank_ker_eq, ker_zero, ker_id, finrank_top,
    finrank_bot, Module.finrank_self]
  decide

-- The two-sided criterion also applies when the domain is zero-dimensional.
example (S T : (Fin 0 → ℚ) →ₗ[ℚ] ℚ) :
    ∃ (A : (Fin 0 → ℚ) ≃ₗ[ℚ] (Fin 0 → ℚ)) (B : ℚ ≃ₗ[ℚ] ℚ),
      S = B.toLinearMap ∘ₗ T ∘ₗ A.toLinearMap :=
  (exists_linearEquiv_comp_comp_iff_finrank_ker_eq S T).mpr (by rw [Subsingleton.elim S T])
