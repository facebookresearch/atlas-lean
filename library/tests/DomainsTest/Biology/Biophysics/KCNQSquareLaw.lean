/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.KCNQSquareLaw

/-! # Checks for square-law activation of KCNQ channels by PIP2 -/

namespace DomainsTest.Biology.Biophysics.KCNQSquareLaw

open WantedExt.Biology.Biophysics.KCNQSquareLawWanted

open scoped Classical in
/-- Free PIP2 density for the depletion check: `Kd = 1`, `τ = 1`, `b₀ = 1 / 2`. -/
private noncomputable def cD : ℝ → ℝ := fun t =>
  if 0 ≤ t then ((1 / 2 : ℝ) * Real.exp (-t / 1)) / (1 - (1 / 2 : ℝ) * Real.exp (-t / 1)) else 0

/-- Current for the depletion check with `Imax = 1`. -/
private noncomputable def ID : ℝ → ℝ := fun t => (boundFraction 1 cD t) ^ 2

open scoped Classical in
/-- Free PIP2 density for the recovery check: `Kd = 1`, `τ = 1`. -/
private noncomputable def cR : ℝ → ℝ := fun t => if 0 ≤ t then Real.exp t - 1 else 0

/-- Current for the recovery check with `Imax = 2`. -/
private noncomputable def IR : ℝ → ℝ := fun t => 2 * (boundFraction 1 cR t) ^ 2

private theorem half_exp_le (t : ℝ) (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * Real.exp (-t / 1) ≤ 1 / 2 := by
  have hnonpos : (-t / 1 : ℝ) ≤ 0 := by
    rw [div_one]
    exact neg_nonpos.mpr ht
  have hexp : Real.exp (-t / 1) ≤ 1 := Real.exp_le_one_iff.mpr hnonpos
  have h := mul_le_mul_of_nonneg_left hexp (by norm_num : (0:ℝ) ≤ 1 / 2)
  rwa [mul_one] at h

private theorem hcD : ∀ t, 0 ≤ cD t := by
  intro t
  by_cases ht : 0 ≤ t
  · have hle := half_exp_le t ht
    have hpos : (0:ℝ) < 1 - (1 / 2 : ℝ) * Real.exp (-t / 1) := by linarith
    have hnn : 0 ≤ ((1 / 2 : ℝ) * Real.exp (-t / 1)) / (1 - (1 / 2 : ℝ) * Real.exp (-t / 1)) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hpos.le
    unfold cD
    rw [ite_eq_left ht]
    exact hnn
  · unfold cD
    rw [ite_eq_right ht]

private theorem hbD : ∀ t, 0 ≤ t → boundFraction 1 cD t = (1 / 2 : ℝ) * Real.exp (-t / 1) := by
  have key : ∀ b : ℝ, 1 - b ≠ 0 → 1 + b / (1 - b) ≠ 0 → (b / (1 - b)) / (1 + b / (1 - b)) = b := by
    intro b h1 h2
    field_simp
    ring
  intro t ht
  have hle := half_exp_le t ht
  have hpos : (0:ℝ) < 1 - (1 / 2 : ℝ) * Real.exp (-t / 1) := by linarith
  have h1b : (1:ℝ) - (1 / 2 : ℝ) * Real.exp (-t / 1) ≠ 0 := ne_of_gt hpos
  have hfrac : 0 ≤ ((1 / 2 : ℝ) * Real.exp (-t / 1)) / (1 - (1 / 2 : ℝ) * Real.exp (-t / 1)) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hpos.le
  unfold boundFraction
  unfold cD
  rw [ite_eq_left ht]
  exact key _ h1b (ne_of_gt (by linarith [hfrac]))

private theorem hsqD : ∀ t, ID t / 1 = (boundFraction 1 cD t) ^ 2 := by
  intro t
  unfold ID
  exact div_one _

private theorem hdep : ∀ t, 0 ≤ t → ID t / 1 = (1 / 2 : ℝ) ^ 2 * Real.exp (-2 * t / 1) :=
  (squareLaw_kinetics 1 one_pos cD ID 1 one_pos hcD hsqD).1 (1 / 2) 1 one_pos (by norm_num)
    (by norm_num) hbD

example : ID 0 / 1 = (1 / 2 : ℝ) ^ 2 := by
  have h := hdep 0 le_rfl
  simpa using h

example : ID 1 / 1 = (1 / 2 : ℝ) ^ 2 * Real.exp (-2) := by
  have h := hdep 1 zero_le_one
  simpa using h

private theorem hcR : ∀ t, 0 ≤ cR t := by
  intro t
  by_cases ht : 0 ≤ t
  · have h1 : (1:ℝ) ≤ Real.exp t := by
      have h := Real.exp_strictMono.monotone ht
      simpa using h
    unfold cR
    rw [ite_eq_left ht]
    linarith
  · unfold cR
    rw [ite_eq_right ht]

private theorem hrR : ∀ t, 0 ≤ t → boundFraction 1 cR t = 1 - Real.exp (-t / 1) := by
  intro t ht
  have hexp0 : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have h1 : (-t / 1 : ℝ) = -t := by rw [div_one]
  have hden : (1:ℝ) + (Real.exp t - 1) = Real.exp t := by ring
  unfold boundFraction
  unfold cR
  rw [ite_eq_left ht]
  rw [h1, Real.exp_neg, hden, sub_div, div_self hexp0, one_div]

private theorem hsqR : ∀ t, IR t / 2 = (boundFraction 1 cR t) ^ 2 := by
  intro t
  unfold IR
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

private theorem hrec :
    (∀ t, 0 ≤ t → IR t / 2 = (1 - Real.exp (-t / 1)) ^ 2) ∧
    HasDerivWithinAt (fun t => IR t / 2) 0 (Set.Ici 0) 0 ∧
    ∃ f' f'' : ℝ → ℝ,
      IsInflectionPoint (fun t => (1 - Real.exp (-t / 1)) ^ 2) f' f'' (1 * Real.log 2) :=
  (squareLaw_kinetics 1 one_pos cR IR 2 (by norm_num) hcR hsqR).2 1 one_pos hrR

example : IR 0 / 2 = 0 := by
  obtain ⟨hform, -, -⟩ := hrec
  have h := hform 0 le_rfl
  simpa using h

example : HasDerivWithinAt (fun t => IR t / 2) 0 (Set.Ici 0) 0 := by
  obtain ⟨-, hslope, -⟩ := hrec
  exact hslope

example : ∃ _f' f'' : ℝ → ℝ,
    f'' (1 * Real.log 2) = 0 ∧ f'' 0 ≠ 0 ∧ f'' (1 * Real.log 2 + 1) ≠ 0 := by
  obtain ⟨-, -, f', f'', hinf⟩ := hrec
  obtain ⟨-, -, hzero, hsign⟩ := hinf
  have h0 : (0:ℝ) < 1 * Real.log 2 := by
    rw [one_mul]
    exact Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hgt : (1:ℝ) * Real.log 2 < 1 * Real.log 2 + 1 := lt_add_one _
  rcases hsign with ⟨hleft, hright⟩ | ⟨hright_neg, hpos⟩
  · exact ⟨f', f'', hzero, ne_of_gt (hleft 0 h0), ne_of_lt (hright _ hgt)⟩
  · exact ⟨f', f'', hzero, ne_of_lt (hright_neg 0 h0), ne_of_gt (hpos _ hgt)⟩

end DomainsTest.Biology.Biophysics.KCNQSquareLaw
