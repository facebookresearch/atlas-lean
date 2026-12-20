/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.JacobiDiagonalScaling
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MathlibExtTest.Analysis.Matrix.JacobiDiagonalScaling

private abbrev K : Matrix (Fin 2) (Fin 2) ℝ := !![4, 3; 3, 9]
private noncomputable abbrev C : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]

private lemma pos : K.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [K, conjTranspose_apply]
  · intro x hx
    have hp : 0 < (x 0 + 3 * x 1 / 4) ^ 2 + (x 1) ^ 2 := by
      by_contra! h
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + 3 * x 1 / 4), sq_nonneg (x 1)]
      rw [h1] at h
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
      exact hx (by ext i; fin_cases i <;> assumption)
    simp [K, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 + 3 * x 1 / 4), sq_nonneg (x 1)]

private lemma eigen_le_norm (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (c : ℝ)
    (hv : v ≠ 0) (hc : A *ᵥ v = c • v) : |c| ≤ ‖A‖ := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => hv (congrArg WithLp.ofLp h))
  have hv' : (EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ v) = c • x := by rw [hc]; rfl
  have hh := A.l2_opNorm_mulVec x
  change ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ v)‖ ≤ _ at hh
  rw [hv', norm_smul, Real.norm_eq_abs] at hh
  exact le_of_mul_le_mul_right hh hx

-- Jacobi scaling turns the non-diagonal matrix K into C. The two eigendirections of C show
-- that its condition number is at least 3, so every positive scaling of K costs at least √3.
example (d : Fin 2 → ℝ) (hd : ∀ i, 0 < d i) :
    let B := diagonal d * K * diagonal d
    Real.sqrt 3 ≤ ‖B‖ * ‖B⁻¹‖ := by
  intro B
  let J := diagonal (fun i => (Real.sqrt (K i i))⁻¹)
  have hC : J * K * J = C := by
    have h4 : Real.sqrt 4 = 2 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    have h9 : Real.sqrt 9 = 3 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [J, K, C, mul_diagonal, diagonal_mul, h4, h9]
  have hb := K.jacobi_condition_le_sq_diagonal_scaling pos d hd
  change ‖J * K * J‖ * ‖(J * K * J)⁻¹‖ ≤ (‖B‖ * ‖B⁻¹‖) ^ 2 at hb; rw [hC] at hb
  let u : Fin 2 → ℝ := ![1, 1]
  let v : Fin 2 → ℝ := ![1, -1]
  have hu : u ≠ 0 := by intro h; have h0 := congrFun h 0; norm_num [u] at h0
  have hv : v ≠ 0 := by intro h; have h0 := congrFun h 0; norm_num [v] at h0
  have h₁ := eigen_le_norm C u (3 / 2) hu (by ext i; fin_cases i <;>
    norm_num [C, u, mulVec, dotProduct, Fin.sum_univ_two])
  have hInv : C⁻¹ = !![4 / 3, -(2 / 3); -(2 / 3), 4 / 3] := by
    apply inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [C, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  have h₂ := eigen_le_norm C⁻¹ v 2 hv (by rw [hInv]; ext i; fin_cases i <;>
    norm_num [v, mulVec, dotProduct, Fin.sum_univ_two])
  apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
  exact (show (3 : ℝ) ≤ ‖C‖ * ‖C⁻¹‖ by
    calc 3 = |(3 / 2 : ℝ)| * |(2 : ℝ)| := by norm_num
         _ ≤ _ := mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _)).trans hb

-- Recover the optimal-condition-number statement without assuming a minimizing diagonal exists.
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    let κ (M : Matrix (Fin n) (Fin n) ℝ) := ‖M‖ * ‖M⁻¹‖
    let S := {r : ℝ | ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ κ (diagonal d * A * diagonal d) = r}
    let J := diagonal (fun i => (Real.sqrt (A i i))⁻¹)
    κ (J * A * J) ≤ (sInf S) ^ 2 := by
  intro κ S J
  have hne : S.Nonempty := ⟨_, fun _ => 1, fun _ => zero_lt_one, rfl⟩
  apply (Real.sqrt_le_iff.mp ?_).2
  apply le_csInf hne
  rintro _ ⟨d, hd, rfl⟩
  apply Real.sqrt_le_iff.mpr
  exact ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _),
    A.jacobi_condition_le_sq_diagonal_scaling hA d hd⟩

end MathlibExtTest.Analysis.Matrix.JacobiDiagonalScaling
