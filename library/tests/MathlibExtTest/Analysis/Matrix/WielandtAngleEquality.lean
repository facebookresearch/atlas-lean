/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.WielandtAngleEquality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Real
open scoped Matrix.Norms.L2Operator

namespace MathlibExtTest.Analysis.Matrix.WielandtAngleEquality

private abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
private noncomputable abbrev halfTan {n : ℕ} (x y : E n) :=
  tan (arccos ((inner ℂ x y).re / (‖x‖ * ‖y‖)) / 2)

-- The extreme eigenspaces coincide for every nonzero multiple of a unitary. The two iff's
-- then certify *both* equalities for every independent unit pair, not just selected eigenvectors.
example {n : ℕ} [NeZero n] (U : unitaryGroup (Fin n) ℂ) (c : ℂˣ) (x y : E n)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : LinearIndependent ℂ ![x, y]) :
    let A := (c : ℂ) • U.val
    let f := toEuclideanCLM (𝕜 := ℂ) (n := Fin n) A
    let κ := ‖A‖ * ‖A⁻¹‖
    κ = 1 ∧ halfTan (f x) (f y) = κ * halfTan x y ∧
      halfTan (f x) (f y) = κ⁻¹ * halfTan x y := by
  intro A f κ
  have hI : A * ((↑c⁻¹ : ℂ) • star U.val) = 1 := by
    simp [A, smul_smul, mem_unitaryGroup_iff.mp U.2]
  have ha := (A.isUnit_iff_isUnit_det).mpr (isUnit_det_of_right_inverse hI)
  have hi : A⁻¹ = (↑c⁻¹ : ℂ) • star U.val := inv_eq_right_inv hI
  have hm : ‖A‖ = ‖(c : ℂ)‖ := by simp only [A, norm_smul, CStarRing.norm_coe_unitary, mul_one]
  have hn : ‖A⁻¹‖ = ‖(c : ℂ)‖⁻¹ := by
    rw [hi, norm_smul, norm_star, CStarRing.norm_coe_unitary, mul_one, Units.val_inv_eq_inv_val,
      norm_inv]
  have hB : Aᴴ * A = ((‖(c : ℂ)‖ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [show Aᴴ = star A from rfl, star_smul, Matrix.smul_mul, Matrix.mul_smul,
      mem_unitaryGroup_iff'.mp U.2, smul_smul, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rfl
  have hg (z : E n) : (toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Aᴴ * A)) z = ‖(c : ℂ)‖ ^ 2 • z := by
    rw [hB, map_smul, map_one, smul_apply, one_apply_eq_self]; rfl
  obtain ⟨up, down⟩ := A.generalized_wielandt_vector_angles_eq_iff ha x y hx hy hxy
  refine ⟨by dsimp only [κ]; rw [hm, hn, mul_inv_cancel₀ (norm_ne_zero_iff.mpr c.ne_zero)],
    up.mpr ?_, down.mpr ?_⟩ <;> simp only [hm, hn, inv_inv, hg, and_self]

private noncomputable abbrev b : ℝ := (Real.sqrt 2)⁻¹
private noncomputable abbrev u : E 2 := WithLp.toLp 2 ![(b : ℂ), (b : ℂ)]
private noncomputable abbrev v : E 2 := WithLp.toLp 2 ![(b : ℂ), -(b : ℂ)]
private noncomputable abbrev D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 2]

-- Here u+v lies on the first coordinate axis and u−v on the second. The upper equality
-- holds, but the lower one does not: reversing the eigenvalues would give the wrong answer.
example : let f := toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) D
    halfTan (f u) (f v) = 2 * halfTan u v ∧ halfTan (f u) (f v) ≠ (2 : ℝ)⁻¹ * halfTan u v := by
  intro f
  have hp : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, u, Complex.norm_real]
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, v, Complex.norm_real]
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hxy : LinearIndependent ℂ ![u, v] := by
    apply linearIndependent_fin2.mpr; constructor
    · change v ≠ 0; intro h; exact hbc (congrArg (fun z : E 2 => z 0) h)
    · intro a; change a • v ≠ u; intro h
      have h0 : a * (b : ℂ) = b := congrArg (fun z : E 2 => z 0) h
      have h1 : a * -(b : ℂ) = b := congrArg (fun z : E 2 => z 1) h
      rw [mul_neg, h0] at h1
      have him := congrArg Complex.re h1; simp at him; linarith
  have hnorm (w : Fin 2 → ℂ) : ‖diagonal w‖ = max ‖w 0‖ ‖w 1‖ := by
    rw [l2_opNorm_diagonal]; apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr
      intro i; fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (norm_le_pi_norm w 0) (norm_le_pi_norm w 1)
  have ha : IsUnit D := isUnit_diagonal.mpr <| Pi.isUnit_iff.mpr fun i =>
    isUnit_iff_ne_zero.mpr (by fin_cases i <;> norm_num)
  have hi : D⁻¹ = diagonal (![1, 1 / 2] : Fin 2 → ℂ) := by
    apply inv_eq_right_inv; rw [diagonal_mul_diagonal]; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply, Matrix.one_apply]
  have hm : ‖D‖ = 2 := by rw [hnorm]; norm_num
  have hn : ‖D⁻¹‖ = 1 := by rw [hi, hnorm]; norm_num
  have hB : Dᴴ * D = diagonal (![1,4] : Fin 2 → ℂ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]; apply congrArg diagonal
    funext i; fin_cases i <;> norm_num
  obtain ⟨up, down⟩ := D.generalized_wielandt_vector_angles_eq_iff ha u v hu hv hxy
  rw [hm, hn, mul_one, inv_one, one_pow, hB] at up down
  refine ⟨up.mpr ⟨?_, ?_⟩, fun he => ?_⟩
  · ext i; fin_cases i <;> simp [u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · have hw := (down.mp he).1
    have hw' := congrArg (fun z : E 2 => (z 1).re) hw
    simp [u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hw'; linarith

end MathlibExtTest.Analysis.Matrix.WielandtAngleEquality
