/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KamanoLandenConnection
import MathlibExt.NumberTheory.KamanoLandenPolylogCoefficients

/-! # Tests for the classical and generalized Landen connection formulas -/

namespace MathlibExtTest.KamanoLandenConnection

open MetaMathlibExt PowerSeries

-- At weight zero the empty composition contributes the constant series, not zero.
example : subst (-(X * mk fun _ => (1 : ℝ))) (multiplePolylog []) = 1 := by
  have hu : (Finset.univ : Finset (Composition 0)) = {Composition.ones 0} := by
    symm
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [composition_card])
  have h := multiplePolylog_landen_connection (Composition.ones 0)
  have he : multiplePolylog [] = 1 := by
    ext m
    simp [multiplePolylog, multiplePolylogCoeffRev, coeff_one]
  simpa [hu, Finset.sum_filter, he, Composition.ones_blocks] using h

-- A single block can split; a required cut cannot disappear. The signs are opposite.
example : subst (-(X * mk fun _ => (1 : ℝ))) (multiplePolylog [2]) =
      -(multiplePolylog [2] + multiplePolylog [1, 1]) ∧
    subst (-(X * mk fun _ => (1 : ℝ))) (multiplePolylog [1, 1]) = multiplePolylog [1, 1] := by
  let a := Composition.single 2 (by decide)
  let b := Composition.ones 2
  have hab : a ≠ b := by decide
  have hu : (Finset.univ : Finset (Composition 2)) = {a, b} := by
    symm
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [composition_card, hab])
  have h₁ : a.boundaries ⊆ b.boundaries := by decide
  have h₂ : ¬ b.boundaries ⊆ a.boundaries := by decide
  have ha := multiplePolylog_landen_connection a
  have hb := multiplePolylog_landen_connection b
  simp [hu, Finset.sum_filter, Finset.sum_insert, hab, h₁, h₂] at ha hb
  simpa [a, b, Composition.ones_blocks, add_comm] using And.intro ha hb

private noncomputable def data : LandenData :=
  ⟨1, 4, 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1⟩

private noncomputable def substitution : ℝ⟦X⟧ := -(X * mk fun m => (data.c₀ - data.d₀) ^ m)

-- The two contributions in degree two come from the linear and quadratic terms of `f`.
private theorem coeff_two_subst {φ : ℝ⟦X⟧} (hφ : constantCoeff φ = 0) (f : ℝ⟦X⟧) :
    coeff 2 (subst φ f) = coeff 1 f * coeff 2 φ + coeff 2 f * (coeff 1 φ) ^ 2 := by
  have hs := HasSubst.of_constantCoeff_zero' hφ
  have hconst (p : ℝ⟦X⟧) : constantCoeff (subst φ p) = constantCoeff p :=
    (constantCoeff_subst_of_constantCoeff_zero (S := ℝ) hφ p).trans (by simp)
  have hlinear (p : ℝ⟦X⟧) : coeff 1 (subst φ p) = coeff 1 p * coeff 1 φ := by
    have h := congrArg constantCoeff (derivative_subst (f := p) hs)
    simpa [map_mul, hconst, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative] using h
  have h := congrArg (coeff 1) (derivative_subst (f := f) hs)
  change coeff 1 (derivative (subst φ f)) = coeff 1 (subst φ (derivative f) * derivative φ) at h
  rw [coeff_one_mul, hlinear, hconst] at h
  norm_num [← coeff_zero_eq_constantCoeff_apply, coeff_derivative] at h
  linear_combination (1 / 2 : ℝ) * h

-- By (6), the first two coefficients on the original data are 5 and 15/2. The substitution
-- has coefficients -1 and -3, giving 5 * (-3) + 15/2 = -15/2 in degree two.
example : coeff 2 (subst substitution (generalizedMultiplePolylog data 1 1 [1])) = -(15 / 2) := by
  rw [coeff_two_subst (by simp [substitution]), coeff_generalizedMultiplePolylog_one,
    coeff_generalizedMultiplePolylog_one]
  norm_num [substitution, data, coeff_succ_X_mul]

-- On transformed data the bottom row of g₀ is (-1, -4), so (6) gives (1 - 16)/2 = -15/2.
example : coeff 2 (generalizedMultiplePolylog data.tilde 1 1 [1]) = -(15 / 2) := by
  rw [coeff_generalizedMultiplePolylog_one_tilde]
  norm_num [data]

-- Client example: the theorem supplies the type of the weights on the transformed data.
example :=
  show subst substitution (generalizedMultiplePolylog data 1 1 [1]) = _ from by
    have hD : ∀ i, data.a i * data.d i - data.b i * data.c i ≠ 0 := by
      intro i
      change (1 : ℝ) * 1 - 0 * 0 ≠ 0
      norm_num
    simpa only [substitution, Composition.single_blocks] using
      generalizedMultiplePolylog_landen_connection data hD 1 1 (Composition.single 1 Nat.one_pos)

private noncomputable abbrev depthTwoData : LandenData :=
  ⟨2, 4, 1, fun _ => 1, fun i => if i.val = 0 then 1 else 0,
    fun i => if i.val = 0 then 1 else 0, fun i => if i.val = 0 then 0 else 1⟩

private def beta {n : ℕ} (i : Fin n) : ℝ := if i.val = 0 then 2 else 0
private def gamma {n : ℕ} (i : Fin n) : ℝ := if i.val = 1 then 3 else 0

private theorem upperLeft_ne (i : Fin depthTwoData.s) : depthTwoData.a i ≠ 0 := by
  norm_num [depthTwoData]

private theorem secondColumn_ne (i : Fin depthTwoData.s) :
    depthTwoData.b i = 0 → depthTwoData.d i ≠ 0 := by
  fin_cases i <;> norm_num [depthTwoData]

private theorem coeff_succ_integral {f : ℝ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff (n + 1) (integralDivX f) = coeff (n + 1) f / (↑n + 1) := by
  apply (eq_div_iff (by positivity)).2
  have h := congrArg (coeff (n + 1)) (integralDivX_spec f hf).2
  rwa [coeff_succ_X_mul, coeff_derivative] at h

private theorem coeffs_one_two (D : LandenData) (β γ : Fin D.s → ℝ)
    (hβ : constantCoeff (D.formSeries β) = 0) :
    coeff 1 (generalizedMultiplePolylog D β γ [1, 2]) = 0 ∧
      coeff 2 (generalizedMultiplePolylog D β γ [1, 2]) =
        coeff 1 (D.formSeries β) *
          (coeff 1 (generalizedMultiplePolylog D β γ [1]) * constantCoeff (D.formSeries γ)) /
            2 := by
  let f := generalizedMultiplePolylog D β γ [1]
  let B := D.formSeries β
  change constantCoeff B = 0 at hβ
  let G := D.formSeries γ
  have hf : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [f, coeff_generalizedMultiplePolylog_one]
  have hG : constantCoeff (G * f) = 0 := by simp [hf]
  let H := integralDivX (G * f)
  have hH : constantCoeff H = 0 := (integralDivX_spec _ hG).1
  have hBH : constantCoeff (B * H) = 0 := by simp [hH]
  have hAppend : generalizedMultiplePolylog D β γ [1, 1] = H :=
    generalizedMultiplePolylog_right D β γ [1] (by simp)
  have hRaise : generalizedMultiplePolylog D β γ [1, 2] =
      integralDivX (B * generalizedMultiplePolylog D β γ [1, 1]) :=
    generalizedMultiplePolylog_up D β γ [1] 0
  have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hRaise, hAppend, coeff_succ_integral hBH 0, coeff_succ_integral hBH 1,
    coeff_one_mul, coeff_mul, hanti]
  have hH1 : coeff 1 H = coeff 1 f * constantCoeff G := by
    rw [coeff_succ_integral hG 0, coeff_one_mul]
    simp [hf]
  norm_num [Finset.sum_insert, hH1, coeff_zero_eq_constantCoeff_apply, hH, hβ]
  rfl

-- The first matrix has form z + …; the second has form 1. The γ step gives
-- 3 * 5 = 15 in degree one, and the β step gives 2 * 15 / 2 = 15 in degree two.
-- The degree-one term is zero, so the substitution leaves the quadratic coefficient unchanged.
example : coeff 2 (subst substitution (generalizedMultiplePolylog depthTwoData beta gamma [1, 2])) =
    15 := by
  have hB := depthTwoData.formSeries_coeff_zero_one beta upperLeft_ne secondColumn_ne
  have hG0 := (depthTwoData.formSeries_coeff_zero_one gamma upperLeft_ne secondColumn_ne).1
  have hB0 := hB.1
  have hB1 := hB.2
  rw [Fin.sum_univ_two] at hB0 hB1 hG0
  norm_num [depthTwoData, beta, gamma] at hB0 hB1 hG0
  obtain ⟨h1, h2⟩ := coeffs_one_two depthTwoData beta gamma hB0
  rw [coeff_two_subst (by simp [substitution]), h1, h2, hB1, hG0,
    coeff_generalizedMultiplePolylog_one]
  norm_num [substitution, data, depthTwoData, coeff_succ_X_mul]

-- On transformed data the first matrix has bottom row (2, 3), giving 2 - 3 = -1
-- in degree one, and the second form still has constant term 1. This gives (-2) * (-15) / 2.
example : coeff 2 (generalizedMultiplePolylog depthTwoData.tilde beta gamma [1, 2]) = 15 := by
  have hB := depthTwoData.formSeries_tilde_coeff_zero_one beta upperLeft_ne secondColumn_ne
  have hG0 := (depthTwoData.formSeries_tilde_coeff_zero_one gamma upperLeft_ne secondColumn_ne).1
  have hB0 := hB.1
  have hB1 := hB.2
  rw [Fin.sum_univ_two] at hB0 hB1 hG0
  norm_num [depthTwoData, beta, gamma] at hB0 hB1 hG0
  rw [(coeffs_one_two depthTwoData.tilde beta gamma hB0).2, hB1, hG0,
    coeff_generalizedMultiplePolylog_one_tilde]
  norm_num [depthTwoData]

example :=
  show subst substitution (generalizedMultiplePolylog depthTwoData beta gamma [1, 2]) = _ from by
    have hD (i : Fin depthTwoData.s) :
        depthTwoData.a i * depthTwoData.d i - depthTwoData.b i * depthTwoData.c i ≠ 0 := by
      fin_cases i <;> norm_num [depthTwoData]
    let k : Composition 3 := ⟨[1, 2], by decide, rfl⟩
    simpa only [substitution, data, depthTwoData, k] using
      generalizedMultiplePolylog_landen_connection depthTwoData hD beta gamma k

end MathlibExtTest.KamanoLandenConnection
