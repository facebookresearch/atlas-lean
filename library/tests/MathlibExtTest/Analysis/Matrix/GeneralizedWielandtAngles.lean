/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.GeneralizedWielandtAngles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Real
open scoped Matrix.Norms.L2Operator

namespace MathlibExtTest.Analysis.Matrix.GeneralizedWielandtAngles

private abbrev E := EuclideanSpace ℂ (Fin 2)
private noncomputable abbrev A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 2]
private noncomputable abbrev f := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) A
private abbrev x : E := WithLp.toLp 2 ![1, Complex.I]
private abbrev y : E := WithLp.toLp 2 ![1, -Complex.I]
private noncomputable def angleOf (v w : E) := arccos ((inner ℂ v w).re / (‖v‖ * ‖w‖))

private lemma xy_independent : LinearIndependent ℂ ![x, y] := by
  apply linearIndependent_fin2.mpr; constructor
  · change y ≠ 0; intro h; have hh := congrArg (fun z : E => z 0) h; norm_num [y] at hh
  · intro c; change c • y ≠ x; intro h
    have h0 := congrArg (fun z : E => z 0) h; have h1 := congrArg (fun z : E => z 1) h
    have hc : c = 1 := by simpa [x, y] using h0
    rw [hc] at h1; have h := congrArg Complex.im h1; norm_num [x, y] at h

private lemma invertible : IsUnit A := isUnit_diagonal.mpr <| Pi.isUnit_iff.mpr fun i =>
  isUnit_iff_ne_zero.mpr (by fin_cases i <;> norm_num)

private lemma condition : ‖A‖ * ‖A⁻¹‖ = 2 := by
  have hi : A⁻¹ = diagonal (![1, 1 / 2] : Fin 2 → ℂ) := by
    apply inv_eq_right_inv; rw [diagonal_mul_diagonal]; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply, Matrix.one_apply]
  rw [hi, l2_opNorm_diagonal, l2_opNorm_diagonal]
  have h (v : Fin 2 → ℂ) : ‖v‖ = max ‖v 0‖ ‖v 1‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr
      intro i; fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (norm_le_pi_norm v 0) (norm_le_pi_norm v 1)
  rw [h, h]; norm_num

-- The input vectors are orthogonal. The output cosine is -3/5, not the +3/5 of their
-- complex lines. Thus the output angle is obtuse, and the upper factor κ = 2 is attained.
example : Real.tan (angleOf (f x) (f y) / 2) =
    (‖A‖ * ‖A⁻¹‖) * Real.tan (angleOf x y / 2) ∧
    (‖A‖ * ‖A⁻¹‖)⁻¹ * Real.tan (angleOf x y / 2) ≤ Real.tan (angleOf (f x) (f y) / 2) := by
  have hmain := A.generalized_wielandt_vector_angles invertible x y xy_independent
  refine ⟨?_, hmain.1⟩
  have hxy : inner ℂ x y = 0 := by
    change ![1, -Complex.I] ⬝ᵥ star (![1, Complex.I] : Fin 2 → ℂ) = 0
    simp [dotProduct, Fin.sum_univ_two]
  have hθ : angleOf x y = π / 2 := by simp [angleOf, hxy]
  have hfx : f x = WithLp.toLp 2 ![1, 2 * Complex.I] := by
    ext i; fin_cases i <;> norm_num [f, A, x, mulVec, dotProduct, Fin.sum_univ_two]
  have hfy : f y = WithLp.toLp 2 ![1, -(2 * Complex.I)] := by
    ext i; fin_cases i <;> norm_num [f, A, y, mulVec, dotProduct, Fin.sum_univ_two]
  have hinner : (inner ℂ (f x) (f y)).re = -3 := by
    rw [hfx, hfy]
    change ((![1, -(2 * Complex.I)] ⬝ᵥ star (![1, 2 * Complex.I] : Fin 2 → ℂ)) : ℂ).re = _
    norm_num [dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
  have hx2 : ‖f x‖ ^ 2 = 5 := by rw [hfx, EuclideanSpace.norm_sq_eq]; norm_num [Fin.sum_univ_two]
  have hy2 : ‖f y‖ ^ 2 = 5 := by rw [hfy, EuclideanSpace.norm_sq_eq]; norm_num [Fin.sum_univ_two]
  have hn : ‖f x‖ * ‖f y‖ = 5 := by
    have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hx2.trans hy2.symm)
    rw [he, ← sq, hy2]
  let ψ := angleOf (f x) (f y)
  have hcos : cos ψ = -3 / 5 := by
    dsimp only [ψ, angleOf]; rw [hinner, hn, cos_arccos] <;> norm_num
  have ht := cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq ψ (by rw [hcos]; norm_num)
  rw [hcos] at ht
  have hnn : 0 ≤ tan (ψ / 2) := tan_nonneg_of_nonneg_of_le_pi_div_two
    (div_nonneg (arccos_nonneg _) (by norm_num))
    (div_le_div_of_nonneg_right (arccos_le_pi _) (by norm_num))
  have ht2 : tan (ψ / 2) = 2 := by
    field_simp [show (1 : ℝ) + tan (ψ / 2) ^ 2 ≠ 0 by positivity] at ht; nlinarith
  rw [condition, hθ, show π / 2 / 2 = π / 4 by ring, tan_pi_div_four, mul_one]; exact ht2

end MathlibExtTest.Analysis.Matrix.GeneralizedWielandtAngles
