/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.NearestUnitary
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open InnerProductSpace ContinuousLinearMap Submodule
open scoped InnerProductSpace

noncomputable section

private abbrev E := EuclideanSpace ℂ (Fin 2)
private abbrev b := EuclideanSpace.basisFun (Fin 2) ℂ
private abbrev T : E →L[ℂ] E := (2 : ℂ) • rankOne ℂ (b 0) (b 0)
private abbrev s : Fin 2 → ℝ := ![2, 0]

-- For diag(2,0), both singular slots contribute distance 1, not a sum of squared errors.
-- Any orthonormal completion on the zero slot gives the same minimum.
private lemma completion (f : OrthonormalBasis (Fin 2) ℂ E) (hf : f 0 = b 0) :
    let U := b.equiv f (Equiv.refl _)
    ‖T - U.toLinearIsometry.toContinuousLinearMap‖ = 1 ∧
      ∀ W : E ≃ₗᵢ[ℂ] E, 1 ≤ ‖T - W.toLinearIsometry.toContinuousLinearMap‖ := by
  have hc (i : Fin 2) : T (b i) = (s i : ℂ) • f i := by
    fin_cases i
    · simp [T, s, hf, rankOne_apply]
    · change (2 : ℂ) • (⟪b 0, b 1⟫_ℂ • b 0) = (0 : ℂ) • f 1
      rw [b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]; simp
  obtain ⟨hx, hmin⟩ := OrthonormalBasis.opNorm_nearest_unitary_of_singular_bases T b f s
    (by intro i; fin_cases i <;> norm_num [s]) hc
  have hval (i : Fin 2) : |s i - 1| = 1 := by fin_cases i <;> norm_num [s]
  simp only [hval, Finset.sup'_const] at hx
  exact ⟨hx, hx ▸ hmin⟩

-- Two distinct unitary minimizers for the same nonzero singular operator: identity and reflection.
example : ∃ U V : E ≃ₗᵢ[ℂ] E, U ≠ V ∧ ‖T - U.toLinearIsometry.toContinuousLinearMap‖ = 1 ∧
    ‖T - V.toLinearIsometry.toContinuousLinearMap‖ = 1 ∧
      ∀ W : E ≃ₗᵢ[ℂ] E, 1 ≤ ‖T - W.toLinearIsometry.toContinuousLinearMap‖ := by
  let R := (ℂ ∙ b 0).reflection
  have h₀ : R (b 0) = b 0 := reflection_mem_subspace_eq_self (mem_span_singleton_self _)
  have h₁ : R (b 1) = -(b 1) := by
    change (ℂ ∙ b 0).reflection (b 1) = _
    rw [reflection_singleton_apply, b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
    simp
  obtain ⟨hid, lower⟩ := completion b rfl
  obtain ⟨href, _⟩ := completion (b.map R) (by simpa using h₀)
  refine ⟨b.equiv b (.refl _), b.equiv (b.map R) (.refl _), ?_, hid, href, lower⟩
  intro he
  have he₁ := DFunLike.congr_fun he (b 1)
  rw [b.equiv_apply_basis, b.equiv_apply_basis] at he₁
  change b 1 = R (b 1) at he₁
  rw [h₁] at he₁
  have entry := congrArg (fun x : E => x 1) he₁
  norm_num [b, EuclideanSpace.basisFun_apply] at entry
