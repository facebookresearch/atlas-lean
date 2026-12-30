/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CrouzeixConstant

/-!
# Tests for the Crouzeix constant
-/

open MathlibExt.Analysis.CrouzeixConstantWanted
open Polynomial (aeval)
open scoped ENNReal Matrix.Norms.L2Operator

-- The bound, in the form of its statement.
example : crouzeixConstant ≤ ENNReal.ofReal (1 + Real.sqrt 2) :=
  CrouzeixPalencia2017UpperBound_holds

-- There are finite admissible constants, so the infimum is not over the empty set.
example : {C : ℝ≥0∞ | IsCrouzeixBound C}.Nonempty := by
  by_contra! h
  have h1 := CrouzeixPalencia2017UpperBound_holds
  rw [CrouzeixPalencia2017UpperBound, crouzeixConstant, h, sInf_empty, top_le_iff] at h1
  exact ENNReal.ofReal_ne_top h1

-- Every `C > 1 + √2` bounds `‖p(A)‖` by the maximum of `|p|` on the numerical range, which is
-- attained.
example {C : ℝ} (hC : 1 + Real.sqrt 2 < C) {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (p : Polynomial ℂ) :
    ∃ z ∈ matrixNumericalRange A, (∀ w ∈ matrixNumericalRange A, ‖p.eval w‖ ≤ ‖p.eval z‖) ∧
      ‖aeval A p‖ ≤ C * ‖p.eval z‖ := by
  have hC0 : 0 < C := by linarith [Real.sqrt_nonneg 2]
  obtain ⟨C', ⟨-, h⟩, hC'⟩ := sInf_lt_iff.1
    (CrouzeixPalencia2017UpperBound_holds.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hC0).2 hC))
  obtain ⟨M, ⟨hmax, z, hz, hM⟩, hle⟩ := h n hn A p
  refine ⟨z, hz, fun w hw => hM ▸ hmax w hw, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hM, ENNReal.ofReal_mul hC0.le,
    ENNReal.ofReal_coe_nnreal]
  exact hle.trans (mul_le_mul_left hC'.le _)

-- The constant is not `0`: the polynomial `1` shows that every admissible constant is at least `1`.
example : 1 ≤ crouzeixConstant := by
  refine le_sInf fun C hC => ?_
  obtain ⟨M, ⟨-, z, -, hM⟩, h⟩ := hC.2 1 one_pos 0 1
  have hM' : M = 1 := by simpa using hM.symm
  simpa [hM'] using h

-- The numerical range is `{v† A v}`, not its complex conjugate: that of the scalar matrix `a` is
-- `{a}`, also for nonreal `a`.
example (a : ℂ) : matrixNumericalRange (a • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = {a} := by
  have key : ∀ x : EuclideanSpace ℂ (Fin 1), ‖x‖ = 1 → inner ℂ (ContinuousLinearMap.adjoint
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (a • (1 : Matrix (Fin 1) (Fin 1) ℂ))) x) x = a := by
    intro x hx
    rw [ContinuousLinearMap.adjoint_inner_left, map_smul, map_one]
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact key x hx
  · rintro rfl
    exact ⟨EuclideanSpace.single 0 1, by simp, key _ (by simp)⟩
