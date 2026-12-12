/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.WeightedRegularityRadius
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic

/-!
# Two componentwise distances to singularity

For `diag(2,3)` and off-diagonal weights `2,3`, the least singular scale is `1`, and both
weights must saturate. Reversing one row sign changes the normalized spectrum from `±1` to `±i`.
For the identity with only the upper off-diagonal weight, the distance is infinite: all
admissible perturbed matrices have determinant `1`, and every signed product is square-zero.
-/

open Matrix Matrix.WeightedRadius

private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

private def scales (A Δ : Mat₂) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ E : Mat₂, (∀ i j, |E i j| ≤ r * Δ i j) ∧ (A + E).det = 0}

private def center : Mat₂ := !![2, 0; 0, 3]

private def offDiagWeights : Mat₂ := !![0, 2; 3, 0]

private lemma fixed_entry {E Δ : Mat₂} {r : ℝ}
    (h : ∀ i j, |E i j| ≤ r * Δ i j) {i j : Fin 2} (hz : Δ i j = 0) : E i j = 0 := by
  simpa [hz] using h i j

private lemma abs_product {E : Mat₂} {r : ℝ} (h : ∀ i j, |E i j| ≤ r * offDiagWeights i j)
    (hs : (center + E).det = 0) : |E 0 1| * |E 1 0| = 6 := by
  have h₀ : E 0 0 = 0 := fixed_entry h rfl
  have h₁ : E 1 1 = 0 := fixed_entry h rfl
  have hd : (center + E).det = 6 - E 0 1 * E 1 0 := by
    norm_num [Matrix.det_fin_two, center, h₀, h₁]
  rw [hd] at hs
  have hp : E 0 1 * E 1 0 = 6 := by linarith
  rw [← abs_mul, hp]
  norm_num

private lemma scales_center : scales center offDiagWeights = Set.Ici 1 := by
  ext r
  constructor
  · rintro ⟨_, E, h, hs⟩
    have hx : |E 0 1| ≤ r * 2 := h 0 1
    have hy : |E 1 0| ≤ r * 3 := h 1 0
    have hp := abs_product h hs
    change 1 ≤ r
    by_contra! hr
    have hle : |E 1 0| ≤ 3 := by linarith
    nlinarith [mul_nonneg (abs_nonneg (E 0 1)) (sub_nonneg.mpr hle)]
  · intro hr
    change 1 ≤ r at hr
    refine ⟨zero_le_one.trans hr, offDiagWeights, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [offDiagWeights] <;> linarith
    · norm_num [center, offDiagWeights, Matrix.det_fin_two]

/-- Every singular perturbation at scale one saturates both off-diagonal weights. -/
example {E : Mat₂} (h : ∀ i j, |E i j| ≤ 1 * offDiagWeights i j) (hs : (center + E).det = 0) :
    |E 0 1| = 2 ∧ |E 1 0| = 3 := by
  have hx : |E 0 1| ≤ 2 := by simpa [offDiagWeights] using h 0 1
  have hy : |E 1 0| ≤ 3 := by simpa [offDiagWeights] using h 1 0
  have hp := abs_product h hs
  constructor
  · nlinarith [mul_nonneg (abs_nonneg (E 0 1)) (sub_nonneg.mpr hy)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg (E 1 0))]

/-- The formula recovers the maximum signed radius; its positive case attains the first loss. -/
example : maxSignedRadius center offDiagWeights = 1 ∧ IsLeast (scales center offDiagWeights) 1 := by
  have hA : center.det ≠ 0 := by norm_num [center, Matrix.det_fin_two]
  have hΔ (i j : Fin 2) : 0 ≤ offDiagWeights i j := by
    fin_cases i <;> fin_cases j <;> norm_num [offDiagWeights]
  have hPR := poljak_rohn center offDiagWeights hA hΔ
  have hf := hPR.1
  change sInf (ENNReal.ofReal '' scales center offDiagWeights) = _ at hf
  rw [scales_center] at hf
  have hm : IsLeast (ENNReal.ofReal '' Set.Ici (1 : ℝ)) (ENNReal.ofReal 1) := by
    refine ⟨Set.mem_image_of_mem _ le_rfl, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact ENNReal.ofReal_le_ofReal hr
  rw [hm.csInf_eq, ENNReal.ofReal_one] at hf
  have he : ENNReal.ofReal (maxSignedRadius center offDiagWeights) = 1 := by
    simpa using congrArg Inv.inv hf.symm
  have hp : 0 < maxSignedRadius center offDiagWeights := ENNReal.ofReal_pos.mp (he ▸ zero_lt_one)
  have hv : maxSignedRadius center offDiagWeights = 1 := by
    simpa [ENNReal.toReal_ofReal hp.le] using congrArg ENNReal.toReal he
  exact ⟨hv, by simpa only [scales, hv, inv_one] using hPR.2.2 hp⟩

private lemma normalized (y z : Fin 2 → ℝ) :
    center⁻¹ * (diagonal y * offDiagWeights * diagonal z) =
      !![0, y 0 * z 1; y 1 * z 0, 0] := by
  have hi : center⁻¹ = diagonal ![(1 / 2 : ℝ), 1 / 3] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_mul, center, Matrix.one_apply]
  rw [hi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal_mul, Matrix.mul_diagonal, offDiagWeights] <;> ring

private lemma mem_spectrum_offDiag {K : Type*} [Field K] (a b t : K) :
    t ∈ spectrum K !![0, a; b, 0] ↔ t ^ 2 = a * b := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.charpoly_fin_two,
    Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  simp [← sub_eq_add_neg, sub_eq_zero]

example : spectrum ℝ (center⁻¹ * offDiagWeights) = {1, -1} := by
  have hu := normalized (fun _ ↦ 1) (fun _ ↦ 1)
  simp at hu
  rw [hu]
  ext t
  simp [mem_spectrum_offDiag, sq_eq_one_iff]

private noncomputable def rowFlip : Mat₂ := center⁻¹ * (diagonal ![(1 : ℝ), -1] * offDiagWeights)

private lemma rowFlip_eq : rowFlip = !![0, 1; -1, 0] := by
  simpa [rowFlip] using normalized ![(1 : ℝ), -1] (fun _ ↦ 1)

/-- The flipped row contributes nothing to the real eigenvalue radius. -/
example : ENNReal.ofReal (realEigenRadius rowFlip) = 0 := by
  have hempty : spectrum ℝ rowFlip = ∅ := by
    rw [rowFlip_eq]
    ext t
    simp only [mem_spectrum_offDiag, Set.mem_empty_iff_false, iff_false]
    nlinarith [sq_nonneg t]
  simp [ofReal_realEigenRadius, spectralRadius_eq_of_unital, hempty]

example : spectrum ℂ (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = {Complex.I, -Complex.I} := by
  ext t
  rw [mem_spectrum_offDiag, one_mul, ← Complex.I_sq, sq_eq_sq_iff_eq_or_eq_neg]
  rfl

private def upperWeight : Mat₂ := !![0, 1; 0, 0]

example : upperWeight ≠ 0 := by
  intro h
  have he := congrArg (fun M : Mat₂ ↦ M 0 1) h
  norm_num [upperWeight] at he

private lemma scales_upper : scales 1 upperWeight = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro r ⟨_, E, h, hs⟩
  have h₀ : E 0 0 = 0 := fixed_entry h rfl
  have h₁ : E 1 0 = 0 := fixed_entry h rfl
  have h₂ : E 1 1 = 0 := fixed_entry h rfl
  have hu : 1 + E = !![1, E 0 1; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀, h₁, h₂]
  rw [hu, Matrix.det_fin_two_of] at hs
  simp at hs

/-- For the identity centre and this nonzero strictly upper weight, the reciprocal in the formula
is infinity. -/
example : (ENNReal.ofReal (maxSignedRadius 1 upperWeight))⁻¹ = ⊤ := by
  have hΔ (i j : Fin 2) : 0 ≤ upperWeight i j := by
    fin_cases i <;> fin_cases j <;> norm_num [upperWeight]
  have hf := (poljak_rohn 1 upperWeight (by simp) hΔ).1
  change sInf (ENNReal.ofReal '' scales 1 upperWeight) = _ at hf
  simpa [scales_upper] using hf.symm

private lemma signed_upper (y z : Fin 2 → ℝ) :
    diagonal y * upperWeight * diagonal z = !![0, y 0 * z 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_mul, Matrix.mul_diagonal, upperWeight]

example (y z : Fin 2 → ℝ) : (diagonal y * upperWeight * diagonal z) ^ 2 = 0 := by
  rw [signed_upper, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

example (y z : Fin 2 → ℝ) : spectrum ℝ (diagonal y * upperWeight * diagonal z) = {0} := by
  rw [signed_upper]
  ext t
  simp [mem_spectrum_offDiag]
