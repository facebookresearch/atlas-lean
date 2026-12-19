/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# A nonfree point outside the rhombus (Kourovka 4.41)

For the word `ab⁻¹a⁻¹ba⁻¹b⁻¹`, the matrix trace is `u³ − 2u² + u + 2`, where
`u = 2z`. We choose a nonreal root where this trace equals `−√3`. The twelfth power
of the word then maps to the identity, but its total exponent sum is `−24`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.41 (Yu. I.
Merzlyakov). UnsolvedMath record UM-00700249 (`KOU-4.41`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreePointsOutsideRhombusKourovka4Problem41Wanted

noncomputable section

/-- The matrix `[[1, 2], [0, 1]]` in `SL₂(ℂ)`. -/
def upperMatrix : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The matrix `[[1, 0], [z, 1]]` in `SL₂(ℂ)`. -/
def lowerMatrix (z : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 0; z, 1], by simp [Matrix.det_fin_two]⟩

/-- `z` is a free point: `[[1, 2], [0, 1]]` and `[[1, 0], [z, 1]]` generate a free group of rank
`2`, freely: the homomorphism from the free group on two generators sending them to the two
matrices is injective. -/
def IsFreePoint (z : ℂ) : Prop :=
  Function.Injective (FreeGroup.lift ![upperMatrix, lowerMatrix z])

/-- Kourovka 4.41 (Yu. I. Merzlyakov): every point `z` outside the closed rhombus with vertices
`±2`, `±i` (that is, with `|Re z| / 2 + |Im z| > 1`) is free. -/
def pointsOutsideRhombusFree : Prop :=
  ∀ z : ℂ, 1 < |z.re| / 2 + |z.im| → IsFreePoint z

private def block {G : Type*} [Group G] (a b : G) : G :=
  a * b⁻¹ * a⁻¹ * b * a⁻¹ * b⁻¹

private lemma block_trace (z : ℂ) :
    (block upperMatrix (lowerMatrix z)).1 0 0 + (block upperMatrix (lowerMatrix z)).1 1 1 =
      (2 * z) ^ 3 - 2 * (2 * z) ^ 2 + 2 * z + 2 := by
  let a' : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![1, -2; 0, 1], by simp [Matrix.det_fin_two]⟩
  have ha : upperMatrix⁻¹ = a' := inv_eq_of_mul_eq_one_right (by
    apply Subtype.ext
    change !![1, 2; 0, 1] * !![1, -2; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
  have hb : (lowerMatrix z)⁻¹ = lowerMatrix (-z) := inv_eq_of_mul_eq_one_right (by
    apply Subtype.ext
    change !![1, 0; z, 1] * !![1, 0; -z, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  unfold block
  rw [ha, hb]
  let m : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 0, 1] * !![1, 0; -z, 1] *
    !![1, -2; 0, 1] * !![1, 0; z, 1] * !![1, -2; 0, 1] * !![1, 0; -z, 1]
  change m 0 0 + m 1 1 = _
  simp [m]
  ring

-- If tr(X)² = 3 then tr(X²) = 1; Cayley–Hamilton gives (X²)³ = −I.
private lemma pow_twelve (x : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ht : (x.1 0 0 + x.1 1 1) ^ 2 = 3) : x ^ 12 = 1 := by
  let m := (x ^ 2).1
  have hdx : x.1 0 0 * x.1 1 1 - x.1 0 1 * x.1 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using x.det_coe
  have hm : m 0 0 + m 1 1 = 1 := by
    dsimp only [m]
    rw [pow_two]
    change (x.1 * x.1) 0 0 + (x.1 * x.1) 1 1 = 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination ht - 2 * hdx
  have hd : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using (x ^ 2).det_coe
  have ch : m ^ 2 - m + 1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination m 0 0 * hm - hd
    · linear_combination m 0 1 * hm
    · linear_combination m 1 0 * hm
    · linear_combination m 1 1 * hm - hd
  have hc : m ^ 3 = -1 := calc
    m ^ 3 = (m ^ 2 - m + 1) * (m + 1) - 1 := by noncomm_ring
    _ = -1 := by simp [ch]
  rw [show 12 = 2 * (3 * 2) by decide, pow_mul]
  apply Subtype.ext
  change m ^ (3 * 2) = 1
  rw [pow_mul, hc]
  simp

-- The real root −r splits off a quadratic whose upper-half-plane root is 2z.
private lemma outside_root : ∃ z : ℂ, 1 < |z.re| / 2 + |z.im| ∧
    ((2 * z) ^ 3 - 2 * (2 * z) ^ 2 + 2 * z + 2) ^ 2 = 3 := by
  have h₃ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hlo : 5 / 3 < Real.sqrt 3 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (Real.sqrt_nonneg 3)]
  let f (r : ℝ) := r * (r + 1) ^ 2
  have hmem : 2 + Real.sqrt 3 ∈ Set.Icc (f (19 / 20)) (f 1) := by
    constructor <;> dsimp [f] <;> nlinarith [sq_nonneg (Real.sqrt 3 - 2)]
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by norm_num : (19 / 20 : ℝ) ≤ 1)
    (show ContinuousOn f _ by fun_prop) hmem
  have hrlo := hr.1
  have hr₀ : 0 ≤ r := by linarith
  let s := Real.sqrt (4 * r + 3 * r ^ 2)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = 4 * r + 3 * r ^ 2 := Real.sq_sqrt (by positivity)
  have hslo : 51 / 20 < s := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hs₀, sq_nonneg (r - 19 / 20)]
  let z : ℂ := ⟨(2 + r) / 4, s / 4⟩
  refine ⟨z, ?_, ?_⟩
  · change 1 < |(2 + r) / 4| / 2 + |s / 4|
    linarith [le_abs_self ((2 + r) / 4), le_abs_self (s / 4)]
  · have hq : (2 * z) ^ 2 - ((r : ℂ) + 2) * (2 * z) + ((r : ℂ) + 1) ^ 2 = 0 := by
      apply Complex.ext <;> norm_num [z, pow_two, Complex.mul_re, Complex.mul_im] <;>
        nlinarith only [hs₂]
    have hrC : (r : ℂ) * ((r : ℂ) + 1) ^ 2 = 2 + (Real.sqrt 3 : ℂ) := by
      exact_mod_cast (show r * (r + 1) ^ 2 = 2 + Real.sqrt 3 from he)
    have ht : (2 * z) ^ 3 - 2 * (2 * z) ^ 2 + 2 * z + 2 = -(Real.sqrt 3 : ℂ) := by
      linear_combination (2 * z + (r : ℂ)) * hq - hrC
    rw [ht, neg_sq]
    exact_mod_cast h₃

/--
Resolved false: Ignatov and Shkuratskiĭ found points `z` outside the rhombus with vertices `±2`,
`±i` for which `[[1, 2], [0, 1]]` and `[[1, 0], [z, 1]]` do not generate a free group; the Kourovka
Archive answers 4.41 "No". Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in
Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved
Problems, Problem 4.41 (Yu. I. Merzlyakov); resolution: Yu. A. Ignatov, Free and nonfree subgroups
of PSL₂(C) generated by two parabolic elements, Math. USSR-Sb. 35 (1979), 49-55; A. I. Shkuratskiĭ,
Math. Notes 24 (1978), 720-721, Kourovka Archive of Solved Problems, Problem 4.41: No,
https://doi.org/10.1070/SM1979v035n01ABEH001449.
-/
theorem pointsOutsideRhombusFree_refuted : ¬ pointsOutsideRhombusFree := by
  intro hall
  obtain ⟨z, hz, hp⟩ := outside_root
  let w := block (FreeGroup.of (0 : Fin 2)) (FreeGroup.of 1) ^ 12
  have hrel : FreeGroup.lift ![upperMatrix, lowerMatrix z] w = 1 := by
    simpa [w, block] using pow_twelve (block upperMatrix (lowerMatrix z)) (by rwa [block_trace])
  have hw : w = 1 := hall z hz (hrel.trans (map_one _).symm)
  let e := FreeGroup.lift fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ)
  have h := congrArg e hw
  simp only [w, block, map_pow, map_mul, map_inv, map_one, e, FreeGroup.lift_apply_of] at h
  exact (by decide : Multiplicative.ofAdd (-24 : ℤ) ≠ 1) h

end

end MathlibExt.GroupTheory.FreePointsOutsideRhombusKourovka4Problem41Wanted
