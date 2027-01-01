/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SchulzBernoulliOptimum.Internal.NormalComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The error of the normal approximation right of `k / n < 1/3`

The target `err n k p ≤ cE * (1 - 2 * (p * (1 - p)))` holds for `k / n ≤ p < 1` whenever
`0 < k / n < 1/3` or `(n, k) = (3, 1)`.
-/

open Real Set ProbabilityTheory

@[expose] public section

namespace BerryEsseenWanted.SchulzBernoulliOptimum.Internal

/-! ### The error in a window right of `k / n`

The window consists of the points `p = k / n + t / n` with `0 ≤ t ≤ 3/4`. Its bracket is the factor
`(2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ)))` in
`err_window_low`, with `κ = k / n` and `h = 1 / n`. -/

private lemma mass_factor_low {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    exp (1 / (12 * n : ℝ) - 1 / (12 * k + 1) - 1 / (12 * (n - k) + 1)) ≤ 1 - 1 / (12 * k + 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) < n := Nat.cast_lt.mpr hkn
  have h₁ : 1 / (12 * n : ℝ) ≤ 1 / (12 * (n - k) + 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h₂ : exp (1 / (12 * n : ℝ) - 1 / (12 * k + 1) - 1 / (12 * (n - k) + 1)) ≤
      exp (-(1 / (12 * k + 1))) := exp_le_exp.mpr (by linarith)
  refine h₂.trans ?_
  rw [exp_neg]
  have h₃ := Real.add_one_le_exp (1 / (12 * k + 1 : ℝ))
  have h₄ : (0 : ℝ) < 1 / (12 * k + 1) + 1 := by positivity
  refine (inv_anti₀ h₄ h₃).trans_eq ?_
  field_simp
  ring

/-- For `0 < k < n`, `κ = k / n ≤ 1/3`, `h = 1/n ≤ 1/3`, `p = κ + t/n ≤ 4188/10000` and
`0 ≤ t ≤ 3/4`, the stated polynomial inequality implies the target when the bracket is
nonnegative. -/
private lemma err_window_low {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ t h p : ℝ}
    (hκ : κ = (k : ℝ) / n) (hh : h = 1 / n) (hκ3 : κ ≤ 1 / 3) (hp0 : p ≤ 4188 / 10000)
    (ht : 0 ≤ t) (ht1 : t ≤ 3 / 4) (hh1 : h ≤ 1 / 3) (hp : p = κ + t / n)
    (hbr : 0 ≤ (2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ))))
    (hpoly : 0 ≤ 2054 / 1000 * k * (4188 / 10000 - p) ^ 2 -
      ((1 - 2 * κ) * t / (2 * (1 - κ)) - 1 / 14) *
        ((2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ)))) -
      κ * (t / 3 - 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5 * h) + κ * t ^ 2 / (2 * (1 - κ)) -
      t ^ 3 / 3 / (2 * (1 - κ))) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (by linarith) hn
  have hh0 : 0 < h := by rw [hh]; positivity
  have hq : 0 < 1 - κ := by linarith
  have hkh : k * h = κ := by rw [hκ, hh]; ring
  have hdiv (x : ℝ) : x / n = x * h := by rw [hh]; ring
  have hp' : p = κ + t * h := by rw [hp, hdiv]
  have hth0 : 0 ≤ t * h := mul_nonneg ht hh0.le
  have hσ1 : 1 / 2 ≤ n * (p * (1 - p)) := by
    have h₁ : 1 ≤ n * p := by
      have : n * κ = k := by rw [hκ]; field_simp
      have h₂ : n * κ ≤ n * p := mul_le_mul_of_nonneg_left (by linarith) hn.le
      linarith only [hk1, this, h₂]
    have := mul_le_mul h₁ (show 1 / 2 ≤ 1 - p by linarith only [hp0]) (by norm_num)
      (by linarith only [h₁])
    linarith only [this]
  have h₁ := err_window hk hkn hκ (by linarith only [hκ3]) (c₀ := (2 - κ) / 3)
    (by linarith [anchor_left hk hkn hκ (by linarith only [hκ3])]) ht ht1 hp hσ1
  have h₂ := (window_mass_le hk hkn hκ (p := p)
    ⟨by linarith only [hκ0, hp', hth0], by linarith only [hp0]⟩).trans
    (mul_le_mul_of_nonneg_right (mass_factor_low hk hkn) (by
      have : 0 ≤ p * (1 - p) / (κ * (1 - κ)) := by
        have : 0 < p := by linarith only [hκ0, hp', hth0]
        have : 0 < 1 - p := by linarith only [hp0]
        positivity
      linarith only [this]))
  have hE0 : 0 ≤ √(2 * π) * √(n * (p * (1 - p))) * bmass n k κ :=
    mul_nonneg (mul_nonneg sqrt_two_pi_pos.le (sqrt_nonneg _))
      (bmass_nonneg ⟨by linarith only [hκ0], by linarith only [hκ3]⟩)
  generalize √(2 * π) * √(n * (p * (1 - p))) * bmass n k κ = E at h₁ h₂ hE0
  -- the bracket
  have hbreq : (2 - κ) / 3 - (t + t ^ 2 / n / (2 * (1 - κ)) - t ^ 3 / n / (6 * (κ * (1 - κ)))) =
      (2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ))) := by
    have e₁ : t ^ 3 / n / (6 * (κ * (1 - κ))) = t ^ 3 / (3 * k * (2 * (1 - κ))) := by
      rw [hdiv, ← hkh]
      have : (0 : ℝ) < k := by linarith only [hk1]
      have h3 : 1 - k * h ≠ 0 := by rw [hkh]; exact hq.ne'
      field_simp
      ring
    rw [e₁, hdiv]
    ring
  rw [hbreq] at h₁
  -- the factor
  have hEk : k * (E - 1) ≤ (1 - 2 * κ) * t / (2 * (1 - κ)) - 1 / 14 := by
    have c₁ : p * (1 - p) / (κ * (1 - κ)) = 1 + ((1 - 2 * κ) * (t * h) - (t * h) ^ 2) /
        (κ * (1 - κ)) := by
      rw [hp']; field_simp; ring
    rw [c₁] at h₂
    set w := ((1 - 2 * κ) * (t * h) - (t * h) ^ 2) / (κ * (1 - κ)) with hw
    have hw0 : 0 ≤ w := by
      apply div_nonneg _ (mul_pos hκ0 hq).le
      have : t * h ≤ 3 / 4 * (1 / 3) := mul_le_mul ht1 hh1 hh0.le (by norm_num)
      nlinarith only [hp0, hp', hth0]
    have hkw : k * w ≤ (1 - 2 * κ) * t / (1 - κ) := by
      have : k * w = ((1 - 2 * κ) * t - t ^ 2 * h) / (1 - κ) := by
        rw [hw, ← hkh]
        have : (0 : ℝ) < k := by linarith only [hk1]
        have h3 : 1 - k * h ≠ 0 := by rw [hkh]; exact hq.ne'
        field_simp
      rw [this]
      apply div_le_div_of_nonneg_right _ hq.le
      have : 0 ≤ t ^ 2 * h := by positivity
      linarith only [this]
    have hk2 : 1 / 14 ≤ k * (1 / (12 * k + 2) : ℝ) := by
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [hk1]
    have h₃ : k * E ≤ k * ((1 - 1 / (12 * k + 2)) * ((1 + (1 + w)) / 2)) :=
      mul_le_mul_of_nonneg_left h₂ (by linarith)
    have h₄ : 0 ≤ k * (1 / (12 * k + 2) : ℝ) * w := by positivity
    have e₁ : (1 - 2 * κ) * t / (2 * (1 - κ)) = (1 - 2 * κ) * t / (1 - κ) / 2 := by field_simp
    rw [e₁]
    linarith only [hkw, hk2, h₃, h₄]
  have hT := target_ge_parabola hp0
  refine h₁.trans (le_trans ?_ hT)
  have hk0 : (0 : ℝ) < k := by linarith only [hk1]
  have hkbr : k * ((2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ)))) =
      k * ((2 - κ) / 3 - t) - κ * t ^ 2 / (2 * (1 - κ)) + t ^ 3 / 3 / (2 * (1 - κ)) := by
    have e₁ : k * (t ^ 2 * h / (2 * (1 - κ))) = κ * t ^ 2 / (2 * (1 - κ)) := by rw [← hkh]; ring
    have e₂ : k * (t ^ 3 / (3 * k * (2 * (1 - κ)))) = t ^ 3 / 3 / (2 * (1 - κ)) := by field_simp
    rw [mul_add, mul_sub, e₁, e₂]
  generalize (2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ))) = br
    at hbr hpoly hkbr ⊢
  have h₃ := mul_le_mul_of_nonneg_right hEk hbr
  have e₂ : 2 / 3 * t ^ 3 / n = 2 / 3 * t ^ 3 * h := hdiv _
  have e₃ : 2 / 5 * t ^ 5 / n ^ 2 = 2 / 5 * t ^ 5 * h ^ 2 := by rw [hh]; field_simp
  rw [e₂, e₃]
  have e₄ : k * (2 / 3 * t ^ 3 * h) = 2 / 3 * t ^ 3 * κ := by rw [← hkh]; ring
  have e₅ : k * (2 / 5 * t ^ 5 * h ^ 2) = 2 / 5 * t ^ 5 * h * κ := by rw [← hkh]; ring
  have e₆ : k * ((2 - p) / 3) = k * ((2 - κ) / 3) - κ * t / 3 := by rw [hp', ← hkh]; ring
  refine le_of_mul_le_mul_left ?_ hk0
  rw [mul_add, mul_add, mul_add, mul_sub, e₄, e₅, e₆]
  linarith only [hpoly, hkbr, h₃]

/-- For `0 < κ ≤ 1/3`, `h ≥ 0` and `k ≥ 1`, the bracket is nonincreasing on `0 ≤ t ≤ 3/4`. -/
private lemma bracket_anti {κ h k t₁ t₂ : ℝ} (hκ0 : 0 < κ) (hκ3 : κ ≤ 1 / 3) (hh : 0 ≤ h)
    (hk1 : 1 ≤ k)
    (h₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ 3 / 4) :
    (2 - κ) / 3 - t₂ - t₂ ^ 2 * h / (2 * (1 - κ)) + t₂ ^ 3 / (3 * k * (2 * (1 - κ))) ≤
      (2 - κ) / 3 - t₁ - t₁ ^ 2 * h / (2 * (1 - κ)) + t₁ ^ 3 / (3 * k * (2 * (1 - κ))) := by
  have hq : 0 < 1 - κ := by linarith
  have h₃ : t₁ ^ 2 * h / (2 * (1 - κ)) ≤ t₂ ^ 2 * h / (2 * (1 - κ)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ h₁₂ 2) hh)
      (by linarith)
  have h₄ : t₂ ^ 3 / (3 * k * (2 * (1 - κ))) - t₁ ^ 3 / (3 * k * (2 * (1 - κ))) ≤ t₂ - t₁ := by
    rw [← sub_div, div_le_iff₀ (by positivity)]
    have e : t₂ ^ 3 - t₁ ^ 3 = (t₂ - t₁) * (t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h₁₂)
    have h₅ : 4 ≤ 3 * k * (2 * (1 - κ)) := by nlinarith
    nlinarith only [hκ3, hk1, h₁, h₁₂, h₂]
  linarith

/-! The lemmas `cert_*` establish polynomial nonnegativity under their stated parameter bounds. -/

private lemma cert_low_one_a_1 {κ t : ℝ} (h₀ : 0 ≤ 1 - 5 * κ - 4 / 3 * t)
    (h₁ : 0 ≤ 5 * κ - 4 / 3 * t) (h₂ : 0 ≤ 8 / 3 * t) :
    0 ≤ 2054 / 1000 * 1 * (4188 / 10000 - κ - t * κ) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t - 2 *
      (1 - κ) / 14) * ((2 - κ) / 3 - t) - (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
      κ ^ 2 * t ^ 3 / 4) / 1 - κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 -
      t ^ 3 / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - 5 * κ - 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 5 * κ - 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 8 / 3 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 26766939503 / 32812500000 * x ^ 5 + y * (16498150096 / 5126953125 * x ^ 4 + y *
        (19601622289 / 3906250000 * x ^ 3 + y * (22682671969 / 5859375000 * x ^ 2 + y *
        (243014946563 / 164062500000 * x + y * (3088513501 / 13671875000))))) + z *
        (156786416521 / 46875000000 * x ^ 4 + y * (235950682201 / 23437500000 * x ^ 3 + y *
        (122173630477 / 10937500000 * x ^ 2 + y * (890427106883 / 164062500000 * x + y *
        (321449934623 / 328125000000)))) + z * (292686337173 / 54687500000 * x ^ 3 + y *
        (2494942826177 / 218750000000 * x ^ 2 + y * (1728955491903 / 218750000000 * x + y *
        (391166311293 / 218750000000))) + z * (21803428933637 / 5250000000000 * x ^ 2 + y *
        (11592751283731 / 2100000000000 * x + y * (6201084189877 / 3500000000000)) + z *
        (65480566193039 / 42000000000000 * x + y * (20281605748823 / 21000000000000) + z *
        (6375150475679 / 28000000000000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_low_one_a_2 {κ t : ℝ} (h₀ : 0 ≤ 2 - 10 * κ) (h₁ : 0 ≤ 1 - 8 / 3 * t)
    (h₂ : 0 ≤ -2 + 10 * κ + 8 / 3 * t) :
    0 ≤ 2054 / 1000 * 1 * (4188 / 10000 - κ - t * κ) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t - 2 *
      (1 - κ) / 14) * ((2 - κ) / 3 - t) - (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
      κ ^ 2 * t ^ 3 / 4) / 1 - κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 -
      t ^ 3 / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 - 10 * κ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - 8 / 3 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -2 + 10 * κ + 8 / 3 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 6375150475679 / 28000000000000 * x ^ 5 + y * (20281605748823 / 21000000000000 * x ^ 4 +
        y * (6201084189877 / 3500000000000 * x ^ 3 + y * (391166311293 / 218750000000 * x ^ 2 + y *
        (321449934623 / 328125000000 * x + y * (3088513501 / 13671875000))))) + z *
        (631338414641 / 750000000000 * x ^ 4 + y * (20123057238633 / 7000000000000 * x ^ 3 + y *
        (14159600105439 / 3500000000000 * x ^ 2 + y * (462985848121 / 164062500000 * x + y *
        (313983093 / 390625000)))) + z * (16679633920883 / 14000000000000 * x ^ 3 + y *
        (21490206428253 / 7000000000000 * x ^ 2 + y * (10386203323247 / 3500000000000 * x + y *
        (47474740507 / 43750000000))) + z * (2774004519063 / 3500000000000 * x ^ 2 + y *
        (28722909417113 / 21000000000000 * x + y * (482661881537 / 700000000000)) + z *
        (20131158963113 / 84000000000000 * x + y * (144661869981 / 700000000000) + z *
        (3048218777 / 125000000000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_low_one_a_3 {κ t : ℝ} (h₀ : 0 ≤ 2 - 10 * κ) (h₁ : 0 ≤ 10 * κ - 8 / 3 * t)
    (h₂ : 0 ≤ -1 + 8 / 3 * t) :
    0 ≤ 2054 / 1000 * 1 * (4188 / 10000 - κ - t * κ) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t - 2 *
      (1 - κ) / 14) * ((2 - κ) / 3 - t) - (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
      κ ^ 2 * t ^ 3 / 4) / 1 - κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 -
      t ^ 3 / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 - 10 * κ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 10 * κ - 8 / 3 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -1 + 8 / 3 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 6375150475679 / 28000000000000 * x ^ 5 + y * (631338414641 / 750000000000 * x ^ 4 + y *
        (16679633920883 / 14000000000000 * x ^ 3 + y * (2774004519063 / 3500000000000 * x ^ 2 + y *
        (20131158963113 / 84000000000000 * x + y * (3048218777 / 125000000000))))) + z *
        (15073345471073 / 21000000000000 * x ^ 4 + y * (1890887229019 / 1000000000000 * x ^ 3 + y *
        (11797847800503 / 7000000000000 * x ^ 2 + y * (11539408509113 / 21000000000000 * x + y *
        (26038381531 / 700000000000)))) + z * (393951553161 / 500000000000 * x ^ 3 + y *
        (4467241477689 / 3500000000000 * x ^ 2 + y * (1794452869247 / 3500000000000 * x + y *
        (8167927737 / 700000000000))) + z * (318040631547 / 875000000000 * x ^ 2 + y *
        (1595262474497 / 5250000000000 * x + y * (15046286831 / 350000000000)) + z *
        (514664742593 / 5250000000000 * x + y * (1879966477 / 25000000000) + z *
        (13591286907 / 437500000000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_low_one_a {κ t : ℝ} (h₀ : 0 ≤ 1 - 5 * κ) (h₁ : 0 ≤ 5 * κ - 4 / 3 * t)
    (h₂ : 0 ≤ 4 / 3 * t) :
    0 ≤ 2054 / 1000 * 1 * (4188 / 10000 - κ - t * κ) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t - 2 *
      (1 - κ) / 14) * ((2 - κ) / 3 - t) - (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
      κ ^ 2 * t ^ 3 / 4) / 1 - κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 -
      t ^ 3 / 3 := by
  rcases le_total (4 / 3 * t) (1 - 5 * κ) with h | h
  · exact cert_low_one_a_1 (by linarith) (by linarith) (by linarith)
  · rcases le_total (-1 + 5 * κ + 4 / 3 * t) (5 * κ - 4 / 3 * t) with h | h
    · exact cert_low_one_a_2 (by linarith) (by linarith) (by linarith)
    · exact cert_low_one_a_3 (by linarith) (by linarith) (by linarith)

private lemma cert_low_one_b {κ t : ℝ} (h₀ : 0 ≤ 1 - 4 / 3 * t) (h₁ : 0 ≤ -(5 * κ) + 4 / 3 * t)
    (h₂ : 0 ≤ 5 * κ) :
    0 ≤ 2054 / 1000 * 1 * (4188 / 10000 - κ - t * κ) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t - 2 *
      (1 - κ) / 14) * ((2 - κ) / 3 - t) - (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
      κ ^ 2 * t ^ 3 / 4) / 1 - κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 -
      t ^ 3 / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -(5 * κ) + 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 5 * κ := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 26766939503 / 32812500000 * x ^ 5 + y * (22782564503 / 6562500000 * x ^ 4 + y *
        (5160973157 / 820312500 * x ^ 3 + y * (159379656649 / 26250000000 * x ^ 2 + y *
        (45357078239 / 15000000000 * x + y * (308593297673 / 525000000000))))) + z *
        (53541428509 / 20507812500 * x ^ 4 + y * (721453045519 / 82031250000 * x ^ 3 + y *
        (2602053017701 / 218750000000 * x ^ 2 + y * (9874927366429 / 1312500000000 * x + y *
        (331976495743 / 187500000000)))) + z * (76760559773 / 27343750000 * x ^ 3 + y *
        (213645766311 / 31250000000 * x ^ 2 + y * (95810163843 / 15625000000 * x + y *
        (838492893743 / 437500000000))) + z * (91903779379 / 93750000000 * x ^ 2 + y *
        (2195333809987 / 1312500000000 * x + y * (84725556379 / 93750000000)) + z *
        (106926135383 / 2625000000000 * x + y * (527610389633 / 2625000000000) + z *
        (13591286907 / 437500000000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_low_one {κ t : ℝ} (h₁ : 0 ≤ κ) (h₂ : κ ≤ 1 / 5) (h₃ : 0 ≤ t) (h₄ : t ≤ 3 / 4) :
    0 ≤ 2054 / 1000 * 1 * (4188 / 10000 - κ - t * κ) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t - 2 *
      (1 - κ) / 14) * ((2 - κ) / 3 - t) - (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
      κ ^ 2 * t ^ 3 / 4) / 1 - κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 -
      t ^ 3 / 3 := by
  rcases le_total t (15 / 4 * κ) with h | h
  · exact cert_low_one_a (by linarith) (by linarith) (by linarith)
  · exact cert_low_one_b (by linarith) (by linarith) (by linarith)

private lemma cert_low_two_a_1 {κ t : ℝ} (h₀ : 0 ≤ 1 - 7 / 2 * κ - 4 / 3 * t)
    (h₁ : 0 ≤ 7 / 2 * κ - 4 / 3 * t) (h₂ : 0 ≤ 8 / 3 * t) :
    0 ≤ 2054 / 1000 * 2 * (4188 / 10000 - κ - t * (κ / 2)) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t -
      2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
      κ ^ 2 * t ^ 3 / 4) / 2 - κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 -
      t ^ 3 / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - 7 / 2 * κ - 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 7 / 2 * κ - 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 8 / 3 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 25204439503 / 16406250000 * x ^ 5 + y * (604377513599 / 114843750000 * x ^ 4 + y *
        (927718000717 / 133984375000 * x ^ 3 + y * (1755596899109 / 401953125000 * x ^ 2 + y *
        (152992326581 / 114843750000 * x + y * (8695695507 / 53593750000))))) + z *
        (177100791713 / 28710937500 * x ^ 4 + y * (12853487801563 / 803906250000 * x ^ 3 + y *
        (789670826377 / 53593750000 * x ^ 2 + y * (4599081308477 / 803906250000 * x + y *
        (648684546421 / 803906250000)))) + z * (10330232156973 / 1071875000000 * x ^ 3 + y *
        (767464894159 / 43750000000 * x ^ 2 + y * (10649253080997 / 1071875000000 * x + y *
        (3773898474649 / 2143750000000))) + z * (750383654641907 / 102900000000000 * x ^ 2 + y *
        (84535983816631 / 10290000000000 * x + y * (72972178463551 / 34300000000000)) + z *
        (2198691985275749 / 823200000000000 * x + y * (1147908610266991 / 823200000000000) + z *
        (52355322140629 / 137200000000000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_low_two_a_2 {κ t : ℝ} (h₀ : 0 ≤ 2 - 7 * κ) (h₁ : 0 ≤ 1 - 8 / 3 * t)
    (h₂ : 0 ≤ -2 + 7 * κ + 8 / 3 * t) :
    0 ≤ 2054 / 1000 * 2 * (4188 / 10000 - κ - t * (κ / 2)) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t -
      2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
      κ ^ 2 * t ^ 3 / 4) / 2 - κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 -
      t ^ 3 / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 - 7 * κ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - 8 / 3 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -2 + 7 * κ + 8 / 3 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 52355322140629 / 137200000000000 * x ^ 5 + y * (1147908610266991 / 823200000000000 *
        x ^ 4 + y * (72972178463551 / 34300000000000 * x ^ 3 + y * (3773898474649 / 2143750000000 *
        x ^ 2 + y * (648684546421 / 803906250000 * x + y * (8695695507 / 53593750000))))) + z *
        (1045267976714491 / 823200000000000 * x ^ 4 + y * (246793947627329 / 68600000000000 *
        x ^ 3 + y * (139102049486277 / 34300000000000 * x ^ 2 + y * (7313009178361 / 3215625000000 *
        x + y * (209190469 / 382812500)))) + z * (107302773512727 / 68600000000000 * x ^ 3 + y *
        (434142482116983 / 137200000000000 * x ^ 2 + y * (79980104901901 / 34300000000000 * x + y *
        (58237985237 / 85750000000))) + z * (16781078324023 / 19600000000000 * x ^ 2 + y *
        (217482727971979 / 205800000000000 * x + y * (521145355167 / 1372000000000)) + z *
        (78561487699427 / 411600000000000 * x + y * (149894819899 / 1568000000000) + z *
        (587661604793 / 54880000000000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_low_two_a_3 {κ t : ℝ} (h₀ : 0 ≤ 2 - 7 * κ) (h₁ : 0 ≤ 7 * κ - 8 / 3 * t)
    (h₂ : 0 ≤ -1 + 8 / 3 * t) :
    0 ≤ 2054 / 1000 * 2 * (4188 / 10000 - κ - t * (κ / 2)) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t -
      2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
      κ ^ 2 * t ^ 3 / 4) / 2 - κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 -
      t ^ 3 / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 - 7 * κ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 7 * κ - 8 / 3 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -1 + 8 / 3 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 52355322140629 / 137200000000000 * x ^ 5 + y * (1045267976714491 / 823200000000000 *
        x ^ 4 + y * (107302773512727 / 68600000000000 * x ^ 3 + y *
        (16781078324023 / 19600000000000 * x ^ 2 + y * (78561487699427 / 411600000000000 * x + y *
        (587661604793 / 54880000000000))))) + z * (942627343161991 / 823200000000000 * x ^ 4 + y *
        (182417146423579 / 68600000000000 * x ^ 3 + y * (270662807491983 / 137200000000000 * x ^ 2 +
        y * (96763222825729 / 205800000000000 * x + y * (126059470293 / 10976000000000)))) + z *
        (10195944465419 / 8575000000000 * x ^ 3 + y * (8194601739111 / 4900000000000 * x ^ 2 + y *
        (2452544041097 / 4287500000000 * x + y * (8506174381 / 196000000000))) + z *
        (18614337797509 / 34300000000000 * x ^ 2 + y * (24670249439401 / 51450000000000 * x + y *
        (222596358917 / 1372000000000)) + z * (4768833064847 / 25725000000000 * x + y *
        (127260050073 / 686000000000) + z * (226002670573 / 3430000000000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_low_two_a {κ t : ℝ} (h₀ : 0 ≤ 1 - 7 / 2 * κ) (h₁ : 0 ≤ 7 / 2 * κ - 4 / 3 * t)
    (h₂ : 0 ≤ 4 / 3 * t) :
    0 ≤ 2054 / 1000 * 2 * (4188 / 10000 - κ - t * (κ / 2)) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t -
      2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
      κ ^ 2 * t ^ 3 / 4) / 2 - κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 -
      t ^ 3 / 3 := by
  rcases le_total (4 / 3 * t) (1 - 7 / 2 * κ) with h | h
  · exact cert_low_two_a_1 (by linarith) (by linarith) (by linarith)
  · rcases le_total (-1 + 7 / 2 * κ + 4 / 3 * t) (7 / 2 * κ - 4 / 3 * t) with h | h
    · exact cert_low_two_a_2 (by linarith) (by linarith) (by linarith)
    · exact cert_low_two_a_3 (by linarith) (by linarith) (by linarith)

private lemma cert_low_two_b {κ t : ℝ} (h₀ : 0 ≤ 1 - 4 / 3 * t) (h₁ : 0 ≤ -(7 / 2 * κ) + 4 / 3 * t)
    (h₂ : 0 ≤ 7 / 2 * κ) :
    0 ≤ 2054 / 1000 * 2 * (4188 / 10000 - κ - t * (κ / 2)) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t -
      2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
      κ ^ 2 * t ^ 3 / 4) / 2 - κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 -
      t ^ 3 / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -(7 / 2 * κ) + 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 7 / 2 * κ := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 25204439503 / 16406250000 * x ^ 5 + y * (23212252003 / 3281250000 * x ^ 4 + y *
        (44285832131 / 3281250000 * x ^ 3 + y * (696766673471 / 52500000000 * x ^ 2 + y *
        (1394968893817 / 210000000000 * x + y * (1396140768817 / 1050000000000))))) + z *
        (534650951099 / 114843750000 * x ^ 4 + y * (483086084849 / 28710937500 * x ^ 3 + y *
        (14491149698293 / 612500000000 * x ^ 2 + y * (28050642097211 / 1837500000000 * x + y *
        (27622721125961 / 7350000000000)))) + z * (1223431494559 / 267968750000 * x ^ 3 + y *
        (51130794415707 / 4287500000000 * x ^ 2 + y * (95795292075789 / 8575000000000 * x + y *
        (31940307945263 / 8575000000000))) + z * (17321274583363 / 12862500000000 * x ^ 2 + y *
        (33311571171101 / 12862500000000 * x + y * (5731441603193 / 3675000000000)) + z *
        (2125131966413 / 51450000000000 * x + y * (16936525041413 / 51450000000000) + z *
        (226002670573 / 3430000000000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_low_two {κ t : ℝ} (h₁ : 0 ≤ κ) (h₂ : κ ≤ 2 / 7) (h₃ : 0 ≤ t) (h₄ : t ≤ 3 / 4) :
    0 ≤ 2054 / 1000 * 2 * (4188 / 10000 - κ - t * (κ / 2)) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t -
      2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
      κ ^ 2 * t ^ 3 / 4) / 2 - κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 -
      t ^ 3 / 3 := by
  rcases le_total t (21 / 8 * κ) with h | h
  · exact cert_low_two_a (by linarith) (by linarith) (by linarith)
  · exact cert_low_two_b (by linarith) (by linarith) (by linarith)

private lemma cert_low_three_a_a {κ t : ℝ} (h₀ : 0 ≤ 1 - 10 / 3 * κ)
    (h₁ : 0 ≤ 10 / 3 * κ - 4 / 3 * t) (h₂ : 0 ≤ 4 / 3 * t) :
    0 ≤ 2054 / 1000 * 3 * (4188 / 10000 - κ - t * (κ / 3)) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t -
      2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - 2 * (1 - κ) * t ^ 2 / 50 - κ * (t / 3 - (2 / 3 -
      9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 - t ^ 3 / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - 10 / 3 * κ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 10 / 3 * κ - 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 4 / 3 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 74050818509 / 32812500000 * x ^ 5 + y * (351367394989 / 46875000000 * x ^ 4 + y *
        (775848336323 / 82031250000 * x ^ 3 + y * (924324179869 / 164062500000 * x ^ 2 + y *
        (261431408921 / 164062500000 * x + y * (8363460509 / 46875000000))))) + z *
        (2260353014923 / 328125000000 * x ^ 4 + y * (2620127194667 / 164062500000 * x ^ 3 + y *
        (1366613976113 / 109375000000 * x ^ 2 + y * (89098243187 / 23437500000 * x + y *
        (1820497867 / 4687500000)))) + z * (1157024272021 / 164062500000 * x ^ 3 + y *
        (130506042811 / 13671875000 * x ^ 2 + y * (701963834743 / 218750000000 * x + y *
        (7342963297 / 37500000000))) + z * (59629205767 / 23437500000 * x ^ 2 + y *
        (3316519603319 / 2625000000000 * x + y * (1639689763 / 150000000000)) + z *
        (689054280611 / 2625000000000 * x + y * (7186089397 / 75000000000) + z *
        (53057420519 / 750000000000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_low_three_a_b {κ t : ℝ} (h₀ : 0 ≤ 1 - 4 / 3 * t)
    (h₁ : 0 ≤ -(10 / 3 * κ) + 4 / 3 * t) (h₂ : 0 ≤ 10 / 3 * κ) :
    0 ≤ 2054 / 1000 * 3 * (4188 / 10000 - κ - t * (κ / 3)) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t -
      2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - 2 * (1 - κ) * t ^ 2 / 50 - κ * (t / 3 - (2 / 3 -
      9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 - t ^ 3 / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -(10 / 3 * κ) + 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 10 / 3 * κ := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 74050818509 / 32812500000 * x ^ 5 + y * (70066443509 / 6562500000 * x ^ 4 + y *
        (67853943509 / 3281250000 * x ^ 3 + y * (267807570911 / 13125000000 * x ^ 2 + y *
        (8362358173 / 820312500 * x + y * (134466871393 / 65625000000))))) + z *
        (2260353014923 / 328125000000 * x ^ 4 + y * (602089625603 / 23437500000 * x ^ 3 + y *
        (4021874900471 / 109375000000 * x ^ 2 + y * (62753964606911 / 2625000000000 * x + y *
        (15580180943759 / 2625000000000)))) + z * (1157024272021 / 164062500000 * x ^ 3 + y *
        (75171752939 / 3906250000 * x ^ 2 + y * (16034001261211 / 875000000000 * x + y *
        (32037962775047 / 5250000000000))) + z * (59629205767 / 23437500000 * x ^ 2 + y *
        (12796639610933 / 2625000000000 * x + y * (13995640676933 / 5250000000000)) + z *
        (689054280611 / 2625000000000 * x + y * (2732092021597 / 5250000000000) + z *
        (53057420519 / 750000000000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_low_three_a {κ t : ℝ} (h₁ : 0 ≤ κ) (h₂ : κ ≤ 3 / 10) (h₃ : 0 ≤ t)
    (h₄ : t ≤ 3 / 4) :
    0 ≤ 2054 / 1000 * 3 * (4188 / 10000 - κ - t * (κ / 3)) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) * t -
      2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - 2 * (1 - κ) * t ^ 2 / 50 - κ * (t / 3 - (2 / 3 -
      9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 - t ^ 3 / 3 := by
  rcases le_total t (5 / 2 * κ) with h | h
  · exact cert_low_three_a_a (by linarith) (by linarith) (by linarith)
  · exact cert_low_three_a_b (by linarith) (by linarith) (by linarith)

private lemma cert_low_three_b_a {κ t : ℝ} (h₀ : 0 ≤ 10 - 30 * κ) (h₁ : 0 ≤ -9 + 30 * κ - 4 / 3 * t)
    (h₂ : 0 ≤ 4 / 3 * t) :
    0 ≤ 2054 / 1000 * 3 * (4188 / 10000 - κ - t * (1 - 3 * κ)) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) *
      t - 2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - 2 * (1 - κ) * t ^ 2 / 50 - κ * (t / 3 - (2 / 3 -
      9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 - t ^ 3 / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 10 - 30 * κ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -9 + 30 * κ - 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 4 / 3 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 8363460509 / 46875000000 * x ^ 5 + y * (66787454453 / 82031250000 * x ^ 4 + y *
        (313320311183 / 210937500000 * x ^ 3 + y * (6946172033 / 5126953125 * x ^ 2 + y *
        (608480164409 / 984375000000 * x + y * (16673970527 / 147656250000))))) + z *
        (101863550687 / 328125000000 * x ^ 4 + y * (877504766531 / 738281250000 * x ^ 3 + y *
        (184612248987 / 109375000000 * x ^ 2 + y * (64780456571 / 61523437500 * x + y *
        (7181783027 / 29531250000)))) + z * (1532474260123 / 11812500000000 * x ^ 3 + y *
        (7398107641 / 15625000000 * x ^ 2 + y * (12843444737 / 23437500000 * x + y *
        (3005220527 / 14765625000))) + z * (577270830917 / 5250000000000 * x ^ 2 + y *
        (2801583941713 / 7875000000000 * x + y * (60623762807 / 236250000000)) + z *
        (1910243635897 / 7875000000000 * x + y * (36711116483 / 118125000000) + z *
        (21504348013 / 168750000000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_low_three_b_b {κ t : ℝ} (h₀ : 0 ≤ 1 - 4 / 3 * t)
    (h₁ : 0 ≤ 9 - 30 * κ + 4 / 3 * t) (h₂ : 0 ≤ -9 + 30 * κ) :
    0 ≤ 2054 / 1000 * 3 * (4188 / 10000 - κ - t * (1 - 3 * κ)) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) *
      t - 2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - 2 * (1 - κ) * t ^ 2 / 50 - κ * (t / 3 - (2 / 3 -
      9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 - t ^ 3 / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 9 - 30 * κ + 4 / 3 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -9 + 30 * κ := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 8363460509 / 46875000000 * x ^ 5 + y * (1820497867 / 4687500000 * x ^ 4 + y *
        (7342963297 / 37500000000 * x ^ 3 + y * (1639689763 / 150000000000 * x ^ 2 + y *
        (7186089397 / 75000000000 * x + y * (53057420519 / 750000000000))))) + z *
        (101863550687 / 328125000000 * x ^ 4 + y * (29311298053 / 93750000000 * x ^ 3 + y *
        (255689772109 / 1750000000000 * x ^ 2 + y * (711463474367 / 1312500000000 * x + y *
        (2090400461117 / 5250000000000)))) + z * (1532474260123 / 11812500000000 * x ^ 3 + y *
        (3868042016617 / 15750000000000 * x ^ 2 + y * (4087600459123 / 3937500000000 * x + y *
        (42440023375117 / 47250000000000))) + z * (577270830917 / 5250000000000 * x ^ 2 + y *
        (1095200515771 / 1312500000000 * x + y * (5314546857167 / 5250000000000)) + z *
        (1910243635897 / 7875000000000 * x + y * (4480517073397 / 7875000000000) + z *
        (21504348013 / 168750000000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_low_three_b {κ t : ℝ} (h₁ : 3 / 10 ≤ κ) (h₂ : κ ≤ 1 / 3) (h₃ : 0 ≤ t)
    (h₄ : t ≤ 3 / 4) :
    0 ≤ 2054 / 1000 * 3 * (4188 / 10000 - κ - t * (1 - 3 * κ)) ^ 2 * (2 * (1 - κ)) - ((1 - 2 * κ) *
      t - 2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - 2 * (1 - κ) * t ^ 2 / 50 - κ * (t / 3 - (2 / 3 -
      9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 - t ^ 3 / 3 := by
  rcases le_total t (45 / 2 * (κ - 3 / 10)) with h | h
  · exact cert_low_three_b_a (by linarith) (by linarith) (by linarith)
  · exact cert_low_three_b_b (by linarith) (by linarith) (by linarith)

/-- For `0 < κ ≤ 1/3`, `k > 0`, `k₀ ≤ k`, `h ≤ 1/5`, `0 ≤ t ≤ 3/4` and
`0 ≤ δ₀ ≤ 4188/10000 - (κ + t * h)`, the stated bound `c₃` on the bracket correction and the
lower-degree inequality imply the polynomial estimate in `err_window_low`. -/
private lemma window_poly {κ t h k δ₀ k₀ c₃ : ℝ} (hκ0 : 0 < κ) (hκ3 : κ ≤ 1 / 3) (hk0 : 0 < k)
    (hkk : k₀ ≤ k) (hh1 : h ≤ 1 / 5) (ht : 0 ≤ t) (ht1 : t ≤ 3 / 4) (hδ : 0 ≤ δ₀)
    (hδ1 : δ₀ ≤ 4188 / 10000 - (κ + t * h))
    (h₃ : ((1 - 2 * κ) * t - 2 * (1 - κ) / 14) *
      (t ^ 3 / (3 * k * (2 * (1 - κ))) - t ^ 2 * h / (2 * (1 - κ))) ≤ c₃)
    (hS : 0 ≤ 2054 / 1000 * k₀ * δ₀ ^ 2 * (2 * (1 - κ)) -
      ((1 - 2 * κ) * t - 2 * (1 - κ) / 14) * ((2 - κ) / 3 - t) - c₃ -
      κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) * (2 * (1 - κ)) + κ * t ^ 2 - t ^ 3 / 3) :
    0 ≤ 2054 / 1000 * k * (4188 / 10000 - (κ + t * h)) ^ 2 -
      ((1 - 2 * κ) * t / (2 * (1 - κ)) - 1 / 14) *
        ((2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ)))) -
      κ * (t / 3 - 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5 * h) + κ * t ^ 2 / (2 * (1 - κ)) -
      t ^ 3 / 3 / (2 * (1 - κ)) := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * (1 - κ) := ⟨_, rfl⟩
  have hD' : 0 < D := by linarith only [hD, hκ3]
  rw [← hD] at hS h₃ ⊢
  -- the quadratic term
  have h₁ : 2054 / 1000 * k₀ * δ₀ ^ 2 ≤ 2054 / 1000 * k * (4188 / 10000 - (κ + t * h)) ^ 2 :=
    mul_le_mul (by linarith only [hkk]) (pow_le_pow_left₀ hδ hδ1 2) (sq_nonneg _)
      (by linarith only [hk0])
  -- the fifth order term
  have h₂ : κ * (t / 3 - 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5 * h) ≤
      κ * (t / 3 - (2 / 3 - 9 / 200) * t ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ hκ0.le
    have h₄ := mul_le_mul_of_nonneg_left hh1 (show 0 ≤ 2 / 5 * t ^ 5 by positivity)
    have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht1 2) (pow_nonneg ht 3)
    linarith only [h₄, h₅]
  -- multiply by `D`
  have key : 0 ≤ D * (2054 / 1000 * k * (4188 / 10000 - (κ + t * h)) ^ 2 -
      ((1 - 2 * κ) * t / D - 1 / 14) *
        ((2 - κ) / 3 - t - t ^ 2 * h / D + t ^ 3 / (3 * k * D)) -
      κ * (t / 3 - 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5 * h) + κ * t ^ 2 / D - t ^ 3 / 3 / D) := by
    have e : D * (2054 / 1000 * k * (4188 / 10000 - (κ + t * h)) ^ 2 -
        ((1 - 2 * κ) * t / D - 1 / 14) *
          ((2 - κ) / 3 - t - t ^ 2 * h / D + t ^ 3 / (3 * k * D)) -
        κ * (t / 3 - 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5 * h) + κ * t ^ 2 / D - t ^ 3 / 3 / D) =
        D * (2054 / 1000 * k * (4188 / 10000 - (κ + t * h)) ^ 2) -
        ((1 - 2 * κ) * t - D / 14) * ((2 - κ) / 3 - t) -
        ((1 - 2 * κ) * t - D / 14) * (t ^ 3 / (3 * k * D) - t ^ 2 * h / D) -
        D * (κ * (t / 3 - 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5 * h)) + κ * t ^ 2 - t ^ 3 / 3 := by
      field_simp
      ring
    rw [e]
    have h₅ := mul_le_mul_of_nonneg_left h₁ hD'.le
    have h₆ := mul_le_mul_of_nonneg_left h₂ hD'.le
    linarith only [h₃, h₅, h₆, hS]
  exact nonneg_of_mul_nonneg_right key hD'

/-- A bound for the bracket correction when `0 < κ ≤ 1/3`, `k > 0`, `k * h = κ` and `t ≥ 0`. -/
private lemma window_correction {κ t h k : ℝ} (hκ0 : 0 < κ) (hκ3 : κ ≤ 1 / 3) (hk0 : 0 < k)
    (hkh : k * h = κ) (ht : 0 ≤ t) :
    ((1 - 2 * κ) * t - 2 * (1 - κ) / 14) *
      (t ^ 3 / (3 * k * (2 * (1 - κ))) - t ^ 2 * h / (2 * (1 - κ))) ≤
      (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) + κ ^ 2 * t ^ 3 / 4) / k := by
  have hq : 0 < 1 - κ := by linarith only [hκ3]
  have e : ((1 - 2 * κ) * t - 2 * (1 - κ) / 14) *
      (t ^ 3 / (3 * k * (2 * (1 - κ))) - t ^ 2 * h / (2 * (1 - κ))) =
      (t ^ 2 * (t / 3 - κ) * ((1 - κ) * t / 2 - 1 / 14) +
        t ^ 3 * (κ - t / 3) * (κ ^ 2 / (2 * (1 - κ)))) / k := by
    have hh : h = κ / k := by rw [← hkh]; field_simp
    rw [hh]
    field_simp
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ hk0.le
  have h₁ : κ ^ 2 / (2 * (1 - κ)) ≤ 3 / 4 * κ ^ 2 := by
    rw [div_le_iff₀ (by linarith only [hq])]
    have := mul_nonneg (sq_nonneg κ) (show 0 ≤ 1 / 3 - κ by linarith only [hκ3])
    linarith only [this]
  have h₂ : 0 ≤ κ ^ 2 / (2 * (1 - κ)) := by positivity
  have h₃ : t ^ 3 * (κ - t / 3) * (κ ^ 2 / (2 * (1 - κ))) ≤ t ^ 3 * (1 / 3) * (3 / 4 * κ ^ 2) := by
    have h₄ : t ^ 3 * (κ - t / 3) ≤ t ^ 3 * (1 / 3) :=
      mul_le_mul_of_nonneg_left (by linarith only [hκ3, ht]) (pow_nonneg ht 3)
    exact (mul_le_mul_of_nonneg_right h₄ h₂).trans
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
  linarith only [h₃]

/-- A bound for the bracket correction when `0 < κ ≤ 1/3`, `k ≥ 3`, `k * h = κ` and
`0 ≤ t ≤ 3/4`. -/
private lemma window_correction_ge_three {κ t h k : ℝ} (hκ0 : 0 < κ) (hκ3 : κ ≤ 1 / 3) (hk : 3 ≤ k)
    (hkh : k * h = κ) (ht : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    ((1 - 2 * κ) * t - 2 * (1 - κ) / 14) *
      (t ^ 3 / (3 * k * (2 * (1 - κ))) - t ^ 2 * h / (2 * (1 - κ))) ≤
      2 * (1 - κ) * t ^ 2 / 50 := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * (1 - κ) := ⟨_, rfl⟩
  have hD0 : 4 / 3 ≤ D := by linarith only [hD, hκ3]
  rw [← hD]
  have hD' : 0 < D := by linarith only [hD0]
  have hk0 : 0 < k := by linarith only [hk]
  have e : ((1 - 2 * κ) * t - D / 14) * (t ^ 3 / (3 * k * D) - t ^ 2 * h / D) =
      t ^ 2 / (k * D) * (((1 - 2 * κ) * t - D / 14) * (t / 3 - κ)) := by
    rw [← hkh]; field_simp
  have h₃ : ((1 - 2 * κ) * t - D / 14) * (t / 3 - κ) ≤ k * D * D / 50 := by
    have h₄ : 3 * D * D / 50 ≤ k * D * D / 50 := by
      have := mul_le_mul_of_nonneg_right hk (mul_pos hD' hD').le
      linarith only [this]
    refine le_trans ?_ h₄
    rcases le_total κ (t / 3) with h | h
    · have h₅ : t * (t / 3 - κ) ≤ 3 / 4 * (1 / 4) :=
        mul_le_mul ht1 (by linarith only [ht1, hκ0]) (by linarith only [h]) (by norm_num)
      have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 1 - 2 * κ by linarith only [hκ3])
      have h₇ : 0 ≤ D / 14 * (t / 3 - κ) :=
        mul_nonneg (by linarith only [hD']) (by linarith only [h])
      rw [hD] at h₇ ⊢
      linarith only [h₆, h₇, sq_nonneg κ, hκ3]
    · have h₅ : 0 ≤ (1 - 2 * κ) * t * (κ - t / 3) :=
        mul_nonneg (mul_nonneg (by linarith only [hκ3]) ht) (by linarith only [h])
      have h₆ : D / 14 * (κ - t / 3) ≤ D / 14 * (1 / 3) :=
        mul_le_mul_of_nonneg_left (by linarith only [hκ3, ht]) (by linarith only [hD'])
      have h₇ := mul_le_mul_of_nonneg_left hD0 hD'.le
      linarith only [h₅, h₆, h₇, hD']
  rw [e, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hk0 hD')]
  have := mul_le_mul_of_nonneg_left h₃ (sq_nonneg t)
  linarith only [this]

/-- For `k > 0`, `3 * k < n`, `n ≥ 5`, `κ = k / n`, `p = κ + t/n` and `0 ≤ t ≤ 3/4`, the target
holds whenever the bracket is nonnegative. -/
private lemma err_window_low_all {n k : ℕ} (hk : 0 < k) (hkn : 3 * k < n) (hn5 : 5 ≤ n) {κ t p : ℝ}
    (hκ : κ = (k : ℝ) / n) (ht : 0 ≤ t) (ht1 : t ≤ 3 / 4) (hp : p = κ + t / n)
    (hbr : 0 ≤ (2 - κ) / 3 - t - t ^ 2 * (1 / n) / (2 * (1 - κ)) +
      t ^ 3 / (3 * k * (2 * (1 - κ)))) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn5' : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  have hkn' : 3 * (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / n := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh5 : h ≤ 1 / 5 := by rw [hh]; exact one_div_le_one_div_of_le (by norm_num) hn5'
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (by linarith) hn
  have hkh : k * h = κ := by rw [hκ, hh]; ring
  have hκh : 3 * κ + h ≤ 1 := by
    have : (3 * k + 1 : ℝ) * h ≤ n * h := mul_le_mul_of_nonneg_right hkn' hh0.le
    have hnh : n * h = 1 := by rw [hh]; field_simp
    rw [hnh] at this
    linarith
  have hdiv (x : ℝ) : x / n = x * h := by rw [hh]; ring
  have hp' : p = κ + t * h := by rw [hp, hdiv]
  rw [← hh] at hbr
  have hth : t * h ≤ 3 / 4 * h := mul_le_mul_of_nonneg_right ht1 hh0.le
  have hq : 0 < 1 - κ := by linarith
  have hD : 0 < 2 * (1 - κ) := by linarith
  have hk0 : (0 : ℝ) < k := by linarith only [hk1]
  have hh3 : h ≤ 1 / 3 := by linarith only [hh5]
  have hκ3 : κ ≤ 1 / 3 := by linarith only [hκh, hh0]
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · -- `k = 1`
    have hκe : h = κ := by rw [← hkh]; push_cast; ring
    have hκ5 : κ ≤ 1 / 5 := by rw [← hκe]; exact hh5
    have hδ : p ≤ 7 / 20 := by
      rw [hκe] at hp' hth
      linarith only [hp', hth, hκ5]
    refine err_window_low hk (by omega) hκ hh hκ3 (by linarith only [hδ]) ht ht1 hh3 hp hbr ?_
    rw [hp']
    refine window_poly (k₀ := 1) (δ₀ := 4188 / 10000 - κ - t * κ) hκ0 hκ3 hk0 hk1 hh5 ht ht1
      (by rw [hκe] at hp'; linarith only [hp', hδ]) (by rw [hκe]; linarith only)
      (window_correction hκ0 hκ3 hk0 hkh ht) ?_
    push_cast
    exact cert_low_one hκ0.le hκ5 ht ht1
  · -- `k = 2`
    have hκe : h = κ / 2 := by rw [← hkh]; push_cast; ring
    have hκ7 : κ ≤ 2 / 7 := by rw [hκe] at hκh; linarith only [hκh]
    have hδ : p ≤ 2 / 5 := by
      rw [hκe] at hp' hth
      linarith only [hp', hth, hκ7]
    refine err_window_low hk (by omega) hκ hh hκ3 (by linarith only [hδ]) ht ht1 hh3 hp hbr ?_
    rw [hp']
    refine window_poly (k₀ := 2) (δ₀ := 4188 / 10000 - κ - t * (κ / 2)) hκ0 hκ3 hk0
      (by norm_num) hh5 ht ht1 (by rw [hκe] at hp'; linarith only [hp', hδ])
      (by rw [hκe]; linarith only) (window_correction hκ0 hκ3 hk0 hkh ht) ?_
    push_cast
    exact cert_low_two hκ0.le hκ7 ht ht1
  · -- `k ≥ 3`
    have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have h3h : h ≤ κ / 3 := by
      have := mul_le_mul_of_nonneg_right hk3' hh0.le
      linarith only [this, hkh]
    have hδ : p ≤ 2 / 5 := by linarith only [hp', hth, hκh, h3h, hκ0, hh0]
    refine err_window_low hk (by omega) hκ hh hκ3 (by linarith only [hδ]) ht ht1 hh3 hp hbr ?_
    rw [hp']
    have hcorr := window_correction_ge_three hκ0 hκ3 hk3' hkh ht ht1
    rcases le_total κ (3 / 10) with h' | h'
    · have hle := mul_le_mul_of_nonneg_left h3h ht
      have hle' := mul_le_mul_of_nonneg_right ht1 (show 0 ≤ κ / 3 by linarith only [hκ0])
      exact window_poly (k₀ := 3) (δ₀ := 4188 / 10000 - κ - t * (κ / 3)) hκ0 hκ3 hk0
        hk3' hh5 ht ht1 (by linarith only [hle', h']) (by linarith only [hle]) hcorr
        (cert_low_three_a hκ0.le h' ht ht1)
    · have hle := mul_le_mul_of_nonneg_left (show h ≤ 1 - 3 * κ by linarith only [hκh]) ht
      have hle' := mul_le_mul_of_nonneg_right ht1 (show 0 ≤ 1 - 3 * κ by linarith only [hκ3])
      exact window_poly (k₀ := 3) (δ₀ := 4188 / 10000 - κ - t * (1 - 3 * κ)) hκ0 hκ3 hk0
        hk3' hh5 ht ht1 (by linarith only [hle', h', hκ3]) (by linarith only [hle])
        hcorr (cert_low_three_b h' hκ3 ht ht1)

/-! ### The error beyond the window -/

/-- A lower bound for the gain in the Taylor estimate when `n > 0`, `5/4 ≤ w ≤ n/4`, `A ≥ 1/2`,
`z ≥ 0` and `z + A ≤ 1`. -/
private lemma window_gain {n w A z : ℝ} (hn : 0 < n) (hw : 5 / 4 ≤ w) (hw4 : w ≤ n / 4)
    (hA : 1 / 2 ≤ A)
    (hz : 0 ≤ z) (hzA : z + A ≤ 1) :
    4 / n * ((1 / 8 + 3 / 4 * z + 3 / 2 * z ^ 2) / 6 - (1 / 2 + z) ^ 5 / 50) ≤
      (A ^ 3 + 3 * A ^ 2 * z + 3 * A * z ^ 2) / (6 * w) - (z + A) ^ 5 / (40 * w ^ 2) := by
  have hw0 : 0 < w := by linarith
  -- monotonicity in `A`
  have h₁ : (1 / 8 + 3 / 4 * z + 3 / 2 * z ^ 2) / 6 - (1 / 2 + z) ^ 5 / 50 ≤
      (A ^ 3 + 3 * A ^ 2 * z + 3 * A * z ^ 2) / 6 - (z + A) ^ 5 / 50 := by
    obtain ⟨a, ha⟩ : ∃ a, a = A - 1 / 2 := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = z + A := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V, V = 1 / 2 + z := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by linarith
    have hV0 : 0 ≤ V := by linarith
    have hVW : V ≤ W := by linarith
    have hW1 : W ≤ 1 := by linarith
    have hW0 : 0 ≤ W := hV0.trans hVW
    have hV1 : V ≤ 1 := hVW.trans hW1
    have e₁ : (A ^ 3 + 3 * A ^ 2 * z + 3 * A * z ^ 2) / 6 - (z + A) ^ 5 / 50 -
        ((1 / 8 + 3 / 4 * z + 3 / 2 * z ^ 2) / 6 - (1 / 2 + z) ^ 5 / 50) =
        a * ((W ^ 2 + W * V + V ^ 2) / 6 -
          (W ^ 4 + W ^ 3 * V + W ^ 2 * V ^ 2 + W * V ^ 3 + V ^ 4) / 50) := by
      rw [ha, hW, hV]; ring
    have p₁ : W ^ 4 ≤ W ^ 2 := pow_le_pow_of_le_one hW0 hW1 (by norm_num)
    have p₂ : V ^ 4 ≤ V ^ 2 := pow_le_pow_of_le_one hV0 hV1 (by norm_num)
    have hWV : 0 ≤ W * V := mul_nonneg hW0 hV0
    have p₃ : W ^ 3 * V ≤ W * V := by
      have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hW0 hW1) hWV
      linarith
    have p₄ : W ^ 2 * V ^ 2 ≤ W * V := by
      have h₇ : W * V ≤ 1 * 1 := mul_le_mul hW1 hV1 hV0 zero_le_one
      have := mul_le_mul_of_nonneg_left h₇ hWV
      linarith only [this]
    have p₅ : W * V ^ 3 ≤ W * V := by
      have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hV0 hV1) hWV
      linarith
    have := mul_nonneg ha0 (show 0 ≤ (W ^ 2 + W * V + V ^ 2) / 6 -
      (W ^ 4 + W ^ 3 * V + W ^ 2 * V ^ 2 + W * V ^ 3 + V ^ 4) / 50 by
        linarith only [sq_nonneg W, sq_nonneg V, p₁, p₂, hWV, p₃, p₄, p₅])
    linarith
  have h₂ : 0 ≤ (1 / 8 + 3 / 4 * z + 3 / 2 * z ^ 2) / 6 - (1 / 2 + z) ^ 5 / 50 := by
    have hz1 : z ≤ 1 / 2 := by linarith
    have p₁ : (1 / 2 + z) ^ 5 ≤ (1 / 2 + z) ^ 3 :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (by norm_num)
    linarith only [mul_nonneg hz hz, mul_nonneg (mul_nonneg hz hz) (sub_nonneg.mpr hz1), hz, p₁]
  have h₃ : (z + A) ^ 5 / (40 * w ^ 2) ≤ (z + A) ^ 5 / (50 * w) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith only [hw]
  have h₄ : (A ^ 3 + 3 * A ^ 2 * z + 3 * A * z ^ 2) / (6 * w) - (z + A) ^ 5 / (50 * w) =
      1 / w * ((A ^ 3 + 3 * A ^ 2 * z + 3 * A * z ^ 2) / 6 - (z + A) ^ 5 / 50) := by
    field_simp
  have h₅ : 4 / n ≤ 1 / w := by
    rw [div_le_div_iff₀ hn hw0]; linarith only [hw4]
  have h₆ := mul_le_mul h₅ h₁ h₂ (by positivity)
  linarith only [h₃, h₄, h₆]

/-- For `n ≥ 8`, `1/5 ≤ κ = k / n < 1/3`, `1/2 ≤ t ≤ (2 - κ)/3` and `K = κ + t/n`, the target holds
for `K < p < 1` if the lower tail at `K` is at most one half and the nonnegative shift
`μ = (n + 1/3) * K - k - 2/3` satisfies `n * μ ≤ (2 - κ)/9 - 3/4 * (κ - 1/5)`. -/
private lemma err_right_low_mid {n k : ℕ} (hkn : 3 * k < n) (hn8 : 8 ≤ n) {κ t K μ : ℝ}
    (hκ : κ = (k : ℝ) / n) (hκ5 : 1 / 5 ≤ κ) (hK : K = κ + t / n) (ht : 1 / 2 ≤ t)
    (ht1 : t ≤ (2 - κ) / 3) (hKμ : (n + 1 / 3) * K = k + 2 / 3 + μ) (hμ : 0 ≤ μ)
    (hμ1 : n * μ ≤ (2 - κ) / 9 - 3 / 4 * (κ - 1 / 5))
    (hF : 1 - binomTail n (k + 1) K ≤ 1 / 2) {p : ℝ} (hp : p ∈ Ioo K 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn : (0 : ℝ) < n := by linarith
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hkn' : 3 * (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hk2 : (2 : ℝ) ≤ k := by
    have h₁ : 1 / 5 * (8 : ℝ) ≤ k := by rw [hk']; nlinarith only [hκ5, hn8']
    have h₂ : 1 < k := by
      have : (1 : ℝ) < k := by linarith
      exact_mod_cast this
    exact_mod_cast h₂
  have hκ3 : κ ≤ 1 / 3 := by nlinarith only [hk', hkn']
  have hnt : n * (t / n) = t := by field_simp
  have hnK : n * K = k + t := by rw [hK, mul_add, hnt, hk']
  have hμ2 : μ ≤ 1 / 40 := by nlinarith only [hκ5, hμ1, hn8']
  have hK1 : K ≤ 37 / 100 := by
    by_contra hcon
    have := mul_lt_mul_of_pos_left (not_le.mp hcon) hn
    rw [hnK] at this
    have h₁ : 3 * (n * κ) + 1 ≤ n := by rw [← hk']; exact hkn'
    linarith
  have hK0 : 0 < K := by rw [hK]; have : 0 < t / n := by positivity
                         linarith only [hκ5, hK, ht1, hKμ, hμ, hnK]
  rcases le_total (1 / 2) p with h | h
  · exact err_right_ge_half (by omega) (by omega) hK0 hK1 hKμ hμ (by linarith) hF ⟨h, hp.2⟩
  have hp0 : 0 < p := hK0.trans hp.1
  have hv : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp.2)
  have hv4 : p * (1 - p) ≤ 1 / 4 := by linarith only [sq_nonneg (p - 1 / 2)]
  have h₁ := err_right_le (by omega : k < n) ⟨hK0, by linarith⟩ hKμ hμ hF hp
  rw [max_eq_left (by linarith), zero_div, add_zero] at h₁
  have hw : 5 / 4 ≤ n * (p * (1 - p)) := by
    have h₂ : 5 / 2 ≤ n * p := by
      have := mul_le_mul_of_nonneg_left hp.1.le hn.le
      rw [hnK] at this
      linarith only [ht, hk2, this]
    have := mul_le_mul h₂ (show 1 / 2 ≤ 1 - p by linarith only [h]) (by norm_num)
      (by linarith only [h₂])
    linarith only [this]
  have hw4 : n * (p * (1 - p)) ≤ n / 4 := by
    have := mul_le_mul_of_nonneg_left hv4 hn.le
    linarith only [this]
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = ((n : ℝ) + 1 / 3) * (p - K) := ⟨_, rfl⟩
  have hζ0 : 0 ≤ ζ := by rw [hζ]; exact mul_nonneg (by linarith) (by linarith only [hp.1])
  obtain ⟨A, hA⟩ : ∃ A, A = (2 - p) / 3 + μ := ⟨_, rfl⟩
  rw [← hζ, ← hA] at h₁
  have hA2 : 1 / 2 ≤ A := by linarith only [hμ, h, hA]
  have hκp : κ ≤ p := by
    have : 0 < t / n := by positivity
    linarith only [hp.1, ht1, hKμ, hμ, hnK]
  have hA3 : A ≤ 5 / 8 := by linarith only [hκ5, hμ2, hA, hκp]
  have bound (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1 / 4) (hzζ : z ≤ ζ) :
      err n k p ≤ A + z / (6 * n) -
        4 / n * ((1 / 8 + 3 / 4 * z + 3 / 2 * z ^ 2) / 6 - (1 / 2 + z) ^ 5 / 50) := by
    have h₂ := window_le_poly (n := n) (by omega) hv hv4
      (by linarith only [hμ, h, hA] : 1 / 3 ≤ A) hz hzζ
    have h₃ := window_gain hn hw hw4 hA2 hz (by linarith only [hμ2, hp0, hA, hz1])
    linarith only [h₁, h₂, h₃]
  have hT := target_ge p
  rcases le_total (1 / 4) ζ with h' | h'
  · -- far from `K`
    have h₂ := bound (1 / 4) (by norm_num) le_rfl h'
    have h₃ : 1 / 4 / (6 * n) - 4 / n * ((1 / 8 + 3 / 4 * (1 / 4) + 3 / 2 * (1 / 4) ^ 2) / 6 -
        (1 / 2 + 1 / 4) ^ 5 / 50) ≤ -(1 / 5 / (n : ℝ)) := by
      have e : 1 / 4 / (6 * n) - 4 / n * ((1 / 8 + 3 / 4 * (1 / 4) + 3 / 2 * (1 / 4) ^ 2) / 6 -
        (1 / 2 + 1 / 4) ^ 5 / 50) + 1 / 5 / (n : ℝ) = (1 / 24 - 4 * ((1 / 8 + 3 / 4 * (1 / 4) +
          3 / 2 * (1 / 4) ^ 2) / 6 - (1 / 2 + 1 / 4) ^ 5 / 50) + 1 / 5) / n := by
        field_simp
        ring
      have : (1 / 24 - 4 * ((1 / 8 + 3 / 4 * (1 / 4) +
          3 / 2 * (1 / 4) ^ 2) / 6 - (1 / 2 + 1 / 4) ^ 5 / 50) + 1 / 5) / (n : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) hn.le
      linarith only [e, this]
    have h₄ : μ ≤ 1 / 5 / n := by
      rw [le_div_iff₀ hn]
      linarith only [hκ5, hμ1]
    linarith only [hA, hT, h₂, h₃, h₄]
  · -- close to `K`
    have h₂ := bound ζ hζ0 h' le_rfl
    have hpeq : n * p ≤ k + t + ζ := by
      have : n * (p - K) ≤ ζ := by
        rw [hζ]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith only [hp.1])
      linarith only [hnK, this]
    have hp4 : p ≤ 4188 / 10000 := by
      by_contra hcon
      have := mul_lt_mul_of_pos_left (not_le.mp hcon) hn
      linarith only [hKμ, hn8', hkn', hμ2, hp0, hζ, h', this]
    have hT' := target_ge_parabola hp4
    -- the polynomial in `ζ`
    have h₃ : 101 / 1250 + 3 / 10 * ζ ≤ 4 * ((1 / 8 + 3 / 4 * ζ + 3 / 2 * ζ ^ 2) / 6 -
        (1 / 2 + ζ) ^ 5 / 50) - ζ / 6 := by
      have p₂ : ζ ^ 3 ≤ ζ ^ 2 * (1 / 4) := by
        have := mul_le_mul_of_nonneg_left h' (sq_nonneg ζ)
        linarith only [this]
      have p₃ : ζ ^ 4 ≤ ζ ^ 2 * (1 / 16) := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hζ0 h' 2) (sq_nonneg ζ)
        linarith only [this]
      have p₄ : ζ ^ 5 ≤ ζ ^ 2 * (1 / 64) := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hζ0 h' 3) (sq_nonneg ζ)
        linarith only [this]
      linarith only [sq_nonneg ζ, hζ0, p₂, p₃, p₄]
    -- the parabola
    have h₄ : 2054 / 1000 * (2 * (73 / 1000) * (4188 / 10000 * n - (k + t + ζ)) -
        (73 / 1000) ^ 2 * n) ≤ n * (2054 / 1000 * (4188 / 10000 - p) ^ 2) := by
      have := mul_nonneg hn.le (sq_nonneg (4188 / 10000 - p - 73 / 1000))
      linarith only [hpeq, this]
    have h₅ : n * μ ≤ 101 / 1250 + 3 / 10 * ζ + 2054 / 1000 *
        (2 * (73 / 1000) * (4188 / 10000 * n - (k + t + ζ)) - (73 / 1000) ^ 2 * n) := by
      have hκlow : 1 / 3 - (n - 3 * k) / 24 ≤ κ := by
        have h₆ : κ = 1 / 3 - (n - 3 * k) / (3 * n) := by rw [hk']; field_simp; ring
        have h₇ : (n - 3 * k) / (3 * n) ≤ (n - 3 * k) / (24 : ℝ) :=
          div_le_div_of_nonneg_left (by linarith only [hkn']) (by norm_num)
            (by linarith only [hn8'])
        linarith only [h₆, h₇]
      linarith only [ht1, hμ1, hn8', hkn', hζ0, hκlow]
    have h₆ : n * err n k p ≤ n * (cE * (1 - 2 * (p * (1 - p)))) := by
      have h₇ := mul_le_mul_of_nonneg_left h₂ hn.le
      have h₈ := mul_le_mul_of_nonneg_left hT' hn.le
      have e : n * (A + ζ / (6 * n) - 4 / n * ((1 / 8 + 3 / 4 * ζ + 3 / 2 * ζ ^ 2) / 6 -
          (1 / 2 + ζ) ^ 5 / 50)) = n * A + ζ / 6 - 4 * ((1 / 8 + 3 / 4 * ζ + 3 / 2 * ζ ^ 2) / 6 -
          (1 / 2 + ζ) ^ 5 / 50) := by
        field_simp
      rw [e, hA] at h₇
      linarith only [h₃, h₄, h₅, h₇, h₈]
    exact le_of_mul_le_mul_left h₆ hn

/-- If `κ ≤ 1/3`, `t₂ ≥ 0` and the bracket at `t₂` is nonpositive, the bracket has a zero in
`(0, t₂]`. -/
private lemma bracket_zero {κ h k t₂ : ℝ} (hκ3 : κ ≤ 1 / 3) (ht₂ : 0 ≤ t₂)
    (h₂ : (2 - κ) / 3 - t₂ - t₂ ^ 2 * h / (2 * (1 - κ)) + t₂ ^ 3 / (3 * k * (2 * (1 - κ))) ≤ 0) :
    ∃ t ∈ Ioc 0 t₂,
      (2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ))) = 0 := by
  have hq : 0 < 1 - κ := by linarith
  have hc : ContinuousOn (fun t : ℝ ↦ (2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) +
      t ^ 3 / (3 * k * (2 * (1 - κ)))) (Icc 0 t₂) := by fun_prop
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' ht₂ hc (show (0 : ℝ) ∈ _ from ⟨h₂, by
    norm_num; linarith⟩)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, h0⟩
  rintro rfl
  norm_num at h0
  linarith

/-- For `n ≥ 8` and `0 < κ = k / n < 1/3`, a bracket zero `0 < t ≤ 3/4` and the stated conditional
target bound beyond `K = κ + t/n` imply the target throughout `κ ≤ p < 1`. -/
private lemma err_right_of_zero {n k : ℕ} (hk : 0 < k) (hkn : 3 * k < n) (hn8 : 8 ≤ n) {κ t p : ℝ}
    (hκ : κ = (k : ℝ) / n) (ht : 0 < t) (ht1 : t ≤ 3 / 4)
    (h0 : (2 - κ) / 3 - t - t ^ 2 * (1 / n) / (2 * (1 - κ)) +
      t ^ 3 / (3 * k * (2 * (1 - κ))) = 0)
    (hright : ∀ K μ : ℝ, K = κ + t / n → μ = t * (1 + 1 / n / 3) - (2 - κ) / 3 →
      (n + 1 / 3) * K = k + 2 / 3 + μ → 0 ≤ μ → 1 - binomTail n (k + 1) K ≤ 1 / 2 →
      ∀ p ∈ Ioo K 1, err n k p ≤ cE * (1 - 2 * (p * (1 - p))))
    (hp : p ∈ Ico κ 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn : (0 : ℝ) < n := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : 3 * (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (by linarith) hn
  have hκ3 : κ ≤ 1 / 3 := by nlinarith only [hkn', hk']
  have hq : 0 < 1 - κ := by linarith
  have hnp : n * (p - κ) / n = p - κ := by field_simp
  rcases le_total (n * (p - κ)) t with h | h
  · refine err_window_low_all hk hkn (by omega) hκ (t := n * (p - κ))
      (mul_nonneg hn.le (sub_nonneg.mpr hp.1)) (h.trans ht1) (by rw [hnp]; ring) ?_
    rw [← h0]
    exact bracket_anti hκ0 hκ3 (by positivity) hk1 (mul_nonneg hn.le (sub_nonneg.mpr hp.1)) h ht1
  · have hK : κ + t / n ≤ p := by
      have := div_le_div_of_nonneg_right h hn.le
      rw [hnp] at this
      linarith
    rcases hK.eq_or_lt with h' | h'
    · exact err_window_low_all hk hkn (by omega) hκ ht.le ht1 h'.symm h0.ge
    · have e₁ : t ^ 3 / n / (6 * (κ * (1 - κ))) = t ^ 3 / (3 * k * (2 * (1 - κ))) := by
        rw [hk']; field_simp; ring
      have hF : 1 - binomTail n (k + 1) (κ + t / n) ≤ 1 / 2 := by
        refine window_end hk (by omega) hκ (by linarith) (c₀ := (2 - κ) / 3)
          (by linarith only [anchor_left hk (by omega : k < n) hκ (by linarith)]) ht.le ht1 ?_
        rw [e₁]
        have e₂ : t ^ 2 / n / (2 * (1 - κ)) = t ^ 2 * (1 / n) / (2 * (1 - κ)) := by ring
        rw [e₂]
        linarith
      have hμ0 : 0 ≤ t * (1 + 1 / n / 3) - (2 - κ) / 3 := by
        have e₂ : t * (1 + 1 / n / 3) - (2 - κ) / 3 =
            t / (3 * k * (2 * (1 - κ))) * ((t - 3 / 2 * κ) ^ 2 + κ * (2 - 17 / 4 * κ)) := by
          have e₃ : (2 - κ) / 3 = t + t ^ 2 * (1 / n) / (2 * (1 - κ)) -
              t ^ 3 / (3 * k * (2 * (1 - κ))) := by linarith only [h0]
          rw [e₃, hk']
          field_simp
          ring
        rw [e₂]
        have : 0 ≤ κ * (2 - 17 / 4 * κ) := mul_nonneg hκ0.le (by linarith)
        positivity
      refine hright _ _ rfl rfl ?_ hμ0 hF p ⟨h', hp.2⟩
      rw [hk']
      field_simp
      ring

/-- The target holds for `n ≥ 8`, `0 < κ = k / n < 1/5` and `κ ≤ p < 1`. -/
private lemma err_right_low_a {n k : ℕ} (hk : 0 < k) (hkn : 3 * k < n) (hn8 : 8 ≤ n)
    (h5 : 5 * k < n) {κ p : ℝ}
    (hκ : κ = (k : ℝ) / n) (hp : p ∈ Ico κ 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn : (0 : ℝ) < n := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : 3 * (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (by linarith) hn
  have hκ3 : κ ≤ 1 / 3 := by nlinarith
  have hq : 0 < 1 - κ := by linarith
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / n := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh8 : h ≤ 1 / 8 := by rw [hh]; exact one_div_le_one_div_of_le (by norm_num) hn8'
  have hkh : k * h = κ := by rw [hκ, hh]; ring
  have hD : 0 < 2 * (1 - κ) := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hnh : n * h = 1 := by rw [hh]; field_simp
  -- `κ < 1/5`
  have hκ5 : κ < 1 / 5 := by
    have : 5 * (k : ℝ) < n := by exact_mod_cast h5
    rw [hκ, div_lt_div_iff₀ hn (by norm_num)]
    linarith
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ℝ, t₂ = (2 - κ) / 3 + (1 - 5 * κ) / (15 * k) := ⟨_, rfl⟩
  have he0 : 0 ≤ (1 - 5 * κ) / (15 * k) := div_nonneg (by linarith) (by linarith)
  have he1 : (1 - 5 * κ) / (15 * k) ≤ (1 - 5 * κ) / 15 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hbr : (2 - κ) / 3 - t₂ - t₂ ^ 2 * h / (2 * (1 - κ)) +
      t₂ ^ 3 / (3 * k * (2 * (1 - κ))) ≤ 0 := by
    have e₁ : (2 - κ) / 3 - t₂ - t₂ ^ 2 * h / (2 * (1 - κ)) + t₂ ^ 3 / (3 * k * (2 * (1 - κ))) =
        (1 - 5 * κ) / (3 * k * (2 * (1 - κ))) *
          (t₂ ^ 2 * (2 / 3 + 1 / (15 * k)) - 2 / 5 * (1 - κ)) := by
      have e₂ : t₂ - 3 * κ = (1 - 5 * κ) * (2 / 3 + 1 / (15 * k)) := by rw [ht₂]; ring
      have e₃ : t₂ ^ 2 * h / (2 * (1 - κ)) = t₂ ^ 2 * (3 * κ) / (3 * k * (2 * (1 - κ))) := by
        rw [← hkh]
        have : 1 - k * h ≠ 0 := by rw [hkh]; exact hq.ne'
        field_simp
      have e₄ : (2 - κ) / 3 - t₂ =
          -((1 - 5 * κ) * (2 / 5 * (1 - κ)) / (3 * k * (2 * (1 - κ)))) := by
        rw [ht₂]; field_simp; ring
      rw [e₃, e₄, div_mul_eq_mul_div, ← sub_eq_zero]
      have e₅ : t₂ ^ 3 = t₂ ^ 2 * (3 * κ) + t₂ ^ 2 * (t₂ - 3 * κ) := by ring
      rw [e₅, e₂]
      ring
    rw [e₁]
    apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by positivity))
    have h₁ : t₂ ≤ 11 / 15 - 2 / 3 * κ := by rw [ht₂]; linarith
    have h₂ : 0 ≤ t₂ := by rw [ht₂]; linarith only [hκ3, he0]
    have h₃ : 1 / (15 * k : ℝ) ≤ 1 / 15 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h₄ := mul_le_mul (pow_le_pow_left₀ h₂ h₁ 2)
      (show 2 / 3 + 1 / (15 * k : ℝ) ≤ 11 / 15 by linarith only [h₃]) (by positivity) (sq_nonneg _)
    nlinarith only [hκ0, ht₂, he0, he1, h₃]
  obtain ⟨t, ht, h0⟩ := bracket_zero hκ3 (by linarith) hbr
  have ht₂3 : t₂ ≤ 3 / 4 := by rw [ht₂]; linarith
  refine err_right_of_zero hk hkn hn8 hκ ht.1 (ht.2.trans ht₂3) (by rw [← hh]; exact h0) ?_ hp
  intro K μ hK hμ hKμ hμ0 hF p hp
  rw [← hh] at hμ
  have hKle : K ≤ κ + t₂ * h := by
    have e : t / n = t * h := by rw [hh]; ring
    rw [hK, e]
    have := mul_le_mul_of_nonneg_right ht.2 hh0.le
    linarith only [this]
  have hμle : μ ≤ t₂ * (1 + h / 3) - (2 - κ) / 3 := by
    rw [hμ]
    have := mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ 1 + h / 3 by linarith only [hh0])
    linarith only [this]
  have hK0 : 0 < K := by rw [hK]; have := div_pos ht.1 hn; linarith only [hκ0, this]
  -- the two cases
  have main (a b : ℝ) (hKa : K ≤ a) (hμb : μ ≤ b) (ha : a ≤ 27 / 100) (hb : b ≤ 7 / 100)
      (hab : b ≤ 8 / 5 * (4188 / 10000 - a) ^ 2 - 39 / 1000 * (4188 / 10000 - a) - 1 / 1000) :
      err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
    refine err_right_quad (by omega) (by omega) hK0 (hKa.trans ha) hKμ hμ0 (hμb.trans hb) hF ?_ hp
    have : 0 ≤ (a - K) * (8 / 5 * (4188 / 10000 - K + (4188 / 10000 - a)) - 39 / 1000) :=
      mul_nonneg (by linarith only [hKa]) (by linarith only [hKa, ha])
    linarith only [hμb, hab, this]
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · have hκe : h = κ := by rw [← hkh]; push_cast; ring
    rw [hκe] at hKle hμle hh8
    have ht₂' : t₂ = 11 / 15 - 2 / 3 * κ := by rw [ht₂]; push_cast; ring
    rw [ht₂'] at hKle hμle
    refine main (26 / 15 * κ) (1 / 15 - 4 / 45 * κ) (by linarith only [sq_nonneg κ, hKle])
      (by linarith only [sq_nonneg κ, hμle]) (by linarith only [hh8]) (by linarith only [hκ0]) ?_
    linarith only [sq_nonneg (1 / 8 - κ), hh8]
  · have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hhκ : h ≤ κ / 2 := by
      have := mul_le_mul_of_nonneg_right hk2' hh0.le
      linarith only [hkh, this]
    have ht₂' : t₂ ≤ 7 / 10 - κ / 2 := by
      have : (1 - 5 * κ) / (15 * k) ≤ (1 - 5 * κ) / 30 :=
        div_le_div_of_nonneg_left (by linarith only [hκ5]) (by norm_num) (by linarith only [hk2'])
      rw [ht₂]
      linarith only [this]
    have h₁ : t₂ * h ≤ (7 / 10 - κ / 2) * (κ / 2) :=
      mul_le_mul ht₂' hhκ hh0.le (by linarith only [hκ3])
    refine main (27 / 20 * κ) (1 / 30 - κ / 20) (by linarith only [sq_nonneg κ, hKle, h₁])
      (by linarith only [sq_nonneg κ, hμle, ht₂', h₁]) (by linarith only [hκ5])
      (by linarith only [hκ0]) ?_
    linarith only [sq_nonneg (1 / 5 - κ), hκ5]

/-- For `1/5 ≤ κ ≤ 1/3`, `k > 0`, `0 < h ≤ 1/8` and `k * h = κ`, the bracket is nonpositive at
`t₂ = (2 - κ)/3 - 3/4 * (κ - 1/5) * h`. -/
private lemma bracket_nonpos {κ h k t₂ : ℝ} (hκ5 : 1 / 5 ≤ κ) (hκ3 : κ ≤ 1 / 3) (hk0 : 0 < k)
    (hh0 : 0 < h) (hh8 : h ≤ 1 / 8) (hkh : k * h = κ)
    (ht₂ : t₂ = (2 - κ) / 3 - 3 / 4 * (κ - 1 / 5) * h) :
    (2 - κ) / 3 - t₂ - t₂ ^ 2 * h / (2 * (1 - κ)) + t₂ ^ 3 / (3 * k * (2 * (1 - κ))) ≤ 0 := by
  have hq : 0 < 1 - κ := by linarith
  have hc1 : 3 / 4 * (κ - 1 / 5) * h ≤ 1 / 10 * h := mul_le_mul_of_nonneg_right (by linarith) hh0.le
  have e₁ : (2 - κ) / 3 - t₂ - t₂ ^ 2 * h / (2 * (1 - κ)) + t₂ ^ 3 / (3 * k * (2 * (1 - κ))) =
      (κ - 1 / 5) / (3 * k * (2 * (1 - κ))) *
        (9 / 2 * (κ * (1 - κ)) - t₂ ^ 2 * (10 / 3 + 3 / 4 * h)) := by
    have e₂ : 3 * κ - t₂ = (κ - 1 / 5) * (10 / 3 + 3 / 4 * h) := by rw [ht₂]; ring
    have e₃ : t₂ ^ 2 * h / (2 * (1 - κ)) = t₂ ^ 2 * (3 * κ) / (3 * k * (2 * (1 - κ))) := by
      rw [← hkh]
      have : 1 - k * h ≠ 0 := by rw [hkh]; exact hq.ne'
      field_simp
    have e₄ : (2 - κ) / 3 - t₂ = (κ - 1 / 5) * (9 / 2 * (κ * (1 - κ))) /
        (3 * k * (2 * (1 - κ))) := by
      rw [ht₂]
      have : 3 / 4 * (κ - 1 / 5) * h = 3 / 4 * (κ - 1 / 5) * (κ / k) := by
        rw [← hkh]; field_simp
      rw [this]
      field_simp
      ring
    rw [e₃, e₄, div_mul_eq_mul_div, ← sub_eq_zero]
    have e₅ : t₂ ^ 3 = t₂ ^ 2 * (3 * κ) - t₂ ^ 2 * (3 * κ - t₂) := by ring
    rw [e₅, e₂]
    ring
  rw [e₁]
  apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by positivity))
  have h₁ : (2 - κ) / 3 - 1 / 10 * h ≤ t₂ := by rw [ht₂]; linarith only [hc1]
  have h₂ := pow_le_pow_left₀ (show 0 ≤ (2 - κ) / 3 - 1 / 10 * h by linarith) h₁ 2
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 10 / 3 + 3 / 4 * h by linarith only [hh0])
  nlinarith only [mul_nonneg hh0.le (sub_nonneg.mpr hh8), mul_nonneg hh0.le (sub_nonneg.mpr hκ3),
    hκ3, hh8, ht₂]

/-- For `κ ≥ 1/5`, `h > 0` and `t ≤ (2 - κ)/3 - 3/4 * (κ - 1/5) * h`, an upper bound for the shift
`t * (1 + h/3) - (2 - κ)/3`. -/
private lemma shift_le {κ h t t₂ : ℝ} (hκ5 : 1 / 5 ≤ κ) (hh0 : 0 < h) (ht : t ≤ t₂)
    (ht₂ : t₂ = (2 - κ) / 3 - 3 / 4 * (κ - 1 / 5) * h) :
    t * (1 + h / 3) - (2 - κ) / 3 ≤ h * ((2 - κ) / 9 - 3 / 4 * (κ - 1 / 5)) := by
  have hc0 : 0 ≤ (κ - 1 / 5) * h ^ 2 := mul_nonneg (by linarith) (sq_nonneg h)
  have h₁ := mul_le_mul_of_nonneg_right ht (show 0 ≤ 1 + h / 3 by linarith)
  rw [ht₂] at h₁
  linarith

/-- For `κ ≤ 1/3`, `k > 0` and `0 < h ≤ 1/8`, every bracket zero `0 < t ≤ 3/5` satisfies
`1/2 ≤ t`. -/
private lemma half_le_zero {κ h k t : ℝ} (hκ3 : κ ≤ 1 / 3) (hk0 : 0 < k)
    (hh0 : 0 < h) (hh8 : h ≤ 1 / 8) (ht : 0 < t) (ht1 : t ≤ 3 / 5)
    (h0 : (2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ))) = 0) :
    1 / 2 ≤ t := by
  have hq : 0 < 1 - κ := by linarith
  have h₁ : t ^ 2 * h / (2 * (1 - κ)) ≤ 9 / 25 * (1 / 8) / (4 / 3) := by
    apply div_le_div₀ (by norm_num) _ (by norm_num) (by linarith)
    exact mul_le_mul (by nlinarith) hh8 hh0.le (by norm_num)
  have h₂ : 0 ≤ t ^ 3 / (3 * k * (2 * (1 - κ))) := by positivity
  linarith

/-- The target holds for `n ≥ 8`, `1/5 ≤ κ = k / n < 1/3` and `κ ≤ p < 1`. -/
private lemma err_right_low_b {n k : ℕ} (hk : 0 < k) (hkn : 3 * k < n) (hn8 : 8 ≤ n)
    (h5 : n ≤ 5 * k) {κ p : ℝ}
    (hκ : κ = (k : ℝ) / n) (hp : p ∈ Ico κ 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn : (0 : ℝ) < n := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : 3 * (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (by linarith) hn
  have hκ3 : κ ≤ 1 / 3 := by nlinarith
  have hq : 0 < 1 - κ := by linarith
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / n := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh8 : h ≤ 1 / 8 := by rw [hh]; exact one_div_le_one_div_of_le (by norm_num) hn8'
  have hkh : k * h = κ := by rw [hκ, hh]; ring
  have hD : 0 < 2 * (1 - κ) := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hnh : n * h = 1 := by rw [hh]; field_simp
  -- `1/5 ≤ κ`
  have hκ5 : 1 / 5 ≤ κ := by
    have : (n : ℝ) ≤ 5 * k := by exact_mod_cast h5
    rw [hκ, div_le_div_iff₀ (by norm_num) hn]
    linarith
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ℝ, t₂ = (2 - κ) / 3 - 3 / 4 * (κ - 1 / 5) * h := ⟨_, rfl⟩
  have hc0 : 0 ≤ 3 / 4 * (κ - 1 / 5) * h := by
    have : 0 ≤ κ - 1 / 5 := by linarith
    positivity
  have hc1 : 3 / 4 * (κ - 1 / 5) * h ≤ 1 / 10 * h := mul_le_mul_of_nonneg_right (by linarith) hh0.le
  have hbr := bracket_nonpos hκ5 hκ3 hk0 hh0 hh8 hkh ht₂
  have ht₂0 : 0 ≤ t₂ := by rw [ht₂]; linarith only [hκ3, hh8, hc1]
  obtain ⟨t, ht, h0⟩ := bracket_zero hκ3 ht₂0 hbr
  have ht₂3 : t₂ ≤ (2 - κ) / 3 := by rw [ht₂]; linarith only [hc0]
  refine err_right_of_zero hk hkn hn8 hκ ht.1 (by linarith only [ht.2, hκ0, ht₂, hc0])
    (by rw [← hh]; exact h0) ?_ hp
  intro K μ hK hμ hKμ hμ0 hF p hp
  rw [← hh] at hμ
  refine err_right_low_mid hkn hn8 hκ hκ5 hK
    (half_le_zero hκ3 hk0 hh0 hh8 ht.1 (by linarith only [ht.2, hκ5, ht₂, hc0]) h0)
    (ht.2.trans ht₂3) hKμ hμ0 ?_ hF hp
  have h₁ := shift_le hκ5 hh0 ht.2 ht₂
  rw [← hμ] at h₁
  calc n * μ ≤ n * (h * ((2 - κ) / 9 - 3 / 4 * (κ - 1 / 5))) :=
        mul_le_mul_of_nonneg_left h₁ hn.le
    _ = n * h * ((2 - κ) / 9 - 3 / 4 * (κ - 1 / 5)) := by ring
    _ = _ := by rw [hnh, one_mul]

/-! ### Small numbers of trials -/

private lemma cert_pair_three_a {p : ℝ} (h₀ : 1 / 3 ≤ p) (h₁ : p ≤ 1 / 2) :
    0 ≤ 1027 / 1000 * (1 - 2 * (p * (1 - p))) - (25067 / 10000 * ((3 * (p * (1 - p)) +
      (21 / 25) ^ 2) / (2 * (21 / 25))) * (((1 - p) ^ 2 * (1 + 2 * p)) - 1 / 2) + (3 * p - 1 -
      2 / 3 * (3 * p - 1) ^ 3 / 3 + 2 / 5 * (3 * p - 1) ^ 5 / 3 ^ 2)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / 2 - p := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = p - 1 / 3 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc 0 ≤ 18864131 / 31250 * x ^ 5 + y * (82221597 / 62500 * x ^ 4 + y * (96759639 / 125000 *
        x ^ 3 + y * (23307021 / 62500 * x ^ 2 + y * (155688021 / 250000 * x + y *
        (38772 / 125))))) := by positivity
    _ = _ := by rw [hx, hy]; ring

private lemma cert_pair_three_b {p : ℝ} (h₀ : 1 / 3 ≤ p) (h₁ : p ≤ 1 / 2) :
    0 ≤ 1027 / 1000 * (1 - 2 * (p * (1 - p))) - (3 * p - 1 - 2 / 3 * (3 * p - 1) ^ 3 / 3 + 2 / 5 *
      (3 * p - 1) ^ 5 / 3 ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / 2 - p := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = p - 1 / 3 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc 0 ≤ 110916 / 25 * x ^ 5 + y * (2175984 / 125 * x ^ 4 + y * (3213594 / 125 * x ^ 3 + y *
        (2157678 / 125 * x ^ 2 + y * (121122 / 25 * x + y * (38772 / 125))))) := by positivity
    _ = _ := by rw [hx, hy]; ring

private lemma cert_pair_four_a {p : ℝ} (h₀ : 1 / 4 ≤ p) (h₁ : p ≤ 97 / 250) :
    0 ≤ 1027 / 1000 * (1 - 2 * (p * (1 - p))) - (25067 / 10000 * ((4 * (p * (1 - p)) +
      (19 / 20) ^ 2) / (2 * (19 / 20))) * (((1 - p) ^ 3 * (1 + 3 * p)) - 1 / 2) + (4 * p - 1 -
      2 / 3 * (4 * p - 1) ^ 3 / 4 + 2 / 5 * (4 * p - 1) ^ 5 / 4 ^ 2)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 97 / 250 - p := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = p - 1 / 4 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc 0 ≤ 290656119384765625 / 16403560788312 * x ^ 6 + y * (182678845498046875 / 2733926798052 *
        x ^ 5 + y * (527542259817734375 / 5467853596104 * x ^ 4 + y *
        (143047599109159375 / 2050445098539 * x ^ 3 + y * (21976108607105095 / 683481699513 *
        x ^ 2 + y * (9034320999435208 / 683481699513 * x + y *
        (879818229976419922 / 256305637317375)))))) := by positivity
    _ = _ := by rw [hx, hy]; ring

private lemma cert_pair_four_b {p : ℝ} (h₀ : 1 / 4 ≤ p) (h₁ : p ≤ 97 / 250) :
    0 ≤ 1027 / 1000 * (1 - 2 * (p * (1 - p))) - (4 * p - 1 - 2 / 3 * (4 * p - 1) ^ 3 / 4 + 2 / 5 *
      (4 * p - 1) ^ 5 / 4 ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 97 / 250 - p := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = p - 1 / 4 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc 0 ≤ 20058593750000 / 1564031349 * x ^ 5 + y * (78614031250000 / 1564031349 * x ^ 4 + y *
        (115092574250000 / 1564031349 * x ^ 3 + y * (75055496750000 / 1564031349 * x ^ 2 + y *
        (18996427000000 / 1564031349 * x + y * (2190138987328 / 7820156745))))) := by positivity
    _ = _ := by rw [hx, hy]; ring

/-- For `n ≥ 3`, `s₀ > 0`, `1/n ≤ p ≤ 1/2`, `n * p - 1 ≤ 3/4` and `n * p * (1 - p) ≥ 1/2`, the two
stated inequalities imply the target at `k = 1`. -/
private lemma err_window_pair {n : ℕ} (hn : 3 ≤ n) {p s₀ : ℝ} (hs₀ : 0 < s₀)
    (hp : p ∈ Icc (1 / (n : ℝ)) (1 / 2))
    (hθ : n * p - 1 ≤ 3 / 4) (hσ1 : 1 / 2 ≤ n * (p * (1 - p)))
    (h₁ : 0 ≤ 1027 / 1000 * (1 - 2 * (p * (1 - p))) - (25067 / 10000 *
      ((n * (p * (1 - p)) + s₀ ^ 2) / (2 * s₀)) * (1 - binomTail n 2 p - 1 / 2) +
        (n * p - 1 - 2 / 3 * (n * p - 1) ^ 3 / n + 2 / 5 * (n * p - 1) ^ 5 / n ^ 2)))
    (h₂ : 0 ≤ 1027 / 1000 * (1 - 2 * (p * (1 - p))) -
      (n * p - 1 - 2 / 3 * (n * p - 1) ^ 3 / n + 2 / 5 * (n * p - 1) ^ 5 / n ^ 2)) :
    err n 1 p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hθ0 : 0 ≤ n * p - 1 := by
    have := mul_le_mul_of_nonneg_left hp.1 hn0.le
    rw [mul_one_div_cancel hn0.ne'] at this
    linarith
  have hσ : 0 < √(n * (p * (1 - p))) := sqrt_pos.mpr (by linarith)
  have hσ2 : √(n * (p * (1 - p))) ^ 2 = n * (p * (1 - p)) := sq_sqrt (by linarith)
  have hσ4 : n * (p * (1 - p)) ≤ n / 4 := by
    linarith only [mul_nonneg hn0.le (sq_nonneg (p - 1 / 2))]
  have hnorm := window_normal hn0 hσ1 hσ4 hθ0 hθ
  rw [Psi_zero] at hnorm
  have hx : (((1 : ℕ) : ℝ) - n * p) / √(n * (p * (1 - p))) =
      -((n * p - 1) / √(n * (p * (1 - p)))) := by
    rw [← neg_div]; congr 1; push_cast; ring
  have herr : err n 1 p = √(n * (p * (1 - p))) * √(2 * π) * (1 - binomTail n 2 p - 1 / 2) +
      √(n * (p * (1 - p))) * (Psi ((n * p - 1) / √(n * (p * (1 - p)))) - √(2 * π) / 2) := by
    rw [err, hx, Psi_neg]; ring
  have hT : 1027 / 1000 * (1 - 2 * (p * (1 - p))) ≤ cE * (1 - 2 * (p * (1 - p))) :=
    mul_le_mul_of_nonneg_right cE_lower (by linarith only [sq_nonneg (p - 1 / 2)])
  rw [herr]
  rcases le_total 0 (1 - binomTail n 2 p - 1 / 2) with h | h
  · have h₃ : √(n * (p * (1 - p))) * √(2 * π) ≤
        (n * (p * (1 - p)) + s₀ ^ 2) / (2 * s₀) * (25067 / 10000) := by
      apply mul_le_mul _ sqrt_two_pi_le sqrt_two_pi_pos.le (by positivity)
      rw [le_div_iff₀ (by positivity)]
      linarith only [sq_nonneg (√(n * (p * (1 - p))) - s₀), hσ2]
    have := mul_le_mul_of_nonneg_right h₃ h
    linarith only [h₁, hnorm, hT, this]
  · have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hσ.le sqrt_two_pi_pos.le) h
    linarith only [h₂, hnorm, hT, this]

/-- For `n ≤ 7` and `k / n ≤ p < 1`, the target holds if `0 < k / n < 1/3` or `(n, k) = (3, 1)`. -/
private lemma err_right_pairs {n k : ℕ} (hk : 0 < k) (hkn : 2 * k < n) (hn7 : n ≤ 7)
    (h : 3 * k < n ∨ n = 3) {κ p : ℝ} (hκ : κ = (k : ℝ) / n) (hp : p ∈ Ico κ 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  -- window up to `K` and comparison beyond it
  have split (K μ : ℝ) (hK : K ∈ Ioo (0 : ℝ) 1) (hKμ : (n + 1 / 3) * K = k + 2 / 3 + μ)
      (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1 / (16 * n)) (hμ2 : μ ≤ 1 / 48)
      (hF : 1 - binomTail n (k + 1) K ≤ 1 / 2)
      (hw : ∀ p ∈ Icc κ K, err n k p ≤ cE * (1 - 2 * (p * (1 - p)))) :
      err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
    rcases le_or_gt p K with h' | h'
    · exact hw p ⟨hp.1, h'⟩
    · exact err_right_small (by omega) hK hKμ hμ hμ1 hμ2 hF ⟨h', hp.2⟩
  -- the window estimate up to a point `K` where the bracket is still nonnegative
  have low (K : ℝ) (hn5 : 5 ≤ n) (h3 : 3 * k < n) (hKκ : κ ≤ K) (hK1 : n * (K - κ) ≤ 3 / 4)
      (hb : 0 ≤ (2 - κ) / 3 - n * (K - κ) - (n * (K - κ)) ^ 2 * (1 / n) / (2 * (1 - κ)) +
        (n * (K - κ)) ^ 3 / (3 * k * (2 * (1 - κ)))) :
      ∀ p ∈ Icc κ K, err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
    intro p hp
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
    have hκ3 : κ ≤ 1 / 3 := by
      rw [hκ, div_le_div_iff₀ hn (by norm_num)]
      have : 3 * (k : ℝ) ≤ n := by exact_mod_cast h3.le
      linarith
    have h₁ : n * (p - κ) ≤ n * (K - κ) := mul_le_mul_of_nonneg_left (by linarith [hp.2]) hn.le
    have h₂ : 0 ≤ n * (p - κ) := mul_nonneg hn.le (by linarith [hp.1])
    refine err_window_low_all hk h3 hn5 hκ (t := n * (p - κ)) h₂ (h₁.trans hK1)
      (by field_simp; ring) (hb.trans ?_)
    exact bracket_anti hκ0 hκ3 (by positivity) (by exact_mod_cast hk) h₂ h₁ hK1
  have hk3 : k ≤ 3 := by omega
  have hn3 : 3 ≤ n := by omega
  interval_cases n <;> interval_cases k <;> try omega
  · -- `(3, 1)`
    refine split (1 / 2) 0 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose]) ?_
    intro p hp
    have hp1 : 1 / 3 ≤ p := by have := hp.1; rw [hκ] at this; norm_num at this; linarith
    have hF : 1 - binomTail 3 2 p = (1 - p) ^ 2 * (1 + 2 * p) := by
      simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose]; ring
    refine err_window_pair (n := 3) (s₀ := 21 / 25) (by norm_num) (by norm_num)
      ⟨by norm_num; linarith, hp.2⟩ (by norm_num; linarith [hp.2]) ?_ ?_ ?_
    · norm_num
      nlinarith [hp.2, mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hp.2)]
    · rw [hF]
      push_cast
      exact cert_pair_three_a hp1 hp.2
    · push_cast
      exact cert_pair_three_b hp1 hp.2
  · -- `(4, 1)`
    refine split (97 / 250) (11 / 750) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose]) ?_
    intro p hp
    have hp1 : 1 / 4 ≤ p := by have := hp.1; rw [hκ] at this; norm_num at this; linarith
    have hF : 1 - binomTail 4 2 p = (1 - p) ^ 3 * (1 + 3 * p) := by
      simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose]; ring
    refine err_window_pair (n := 4) (s₀ := 19 / 20) (by norm_num) (by norm_num)
      ⟨by norm_num; linarith, by linarith [hp.2]⟩ (by norm_num; linarith [hp.2]) ?_ ?_ ?_
    · norm_num
      nlinarith [hp.2, mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hp.2)]
    · rw [hF]
      push_cast
      exact cert_pair_four_a hp1 hp.2
    · push_cast
      exact cert_pair_four_b hp1 hp.2
  · -- `(5, 1)`
    have hκ' : κ = 1 / 5 := by rw [hκ]; norm_num
    refine split (157 / 500) (3 / 375) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose])
      (low _ (by norm_num) (by norm_num) ?_ ?_ ?_) <;> rw [hκ'] <;> norm_num
  · -- `(6, 1)`
    have hκ' : κ = 1 / 6 := by rw [hκ]; norm_num
    refine split (529 / 2000) (17 / 2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose])
      (low _ (by norm_num) (by norm_num) ?_ ?_ ?_) <;> rw [hκ'] <;> norm_num
  · -- `(7, 1)`
    have hκ' : κ = 1 / 7 := by rw [hκ]; norm_num
    rcases le_or_gt p (23 / 100) with h' | h'
    · refine low (23 / 100) (by norm_num) (by norm_num) ?_ ?_ ?_ p ⟨hp.1, h'⟩ <;>
        rw [hκ'] <;> norm_num
    · exact err_right_quad (K := 23 / 100) (μ := 1 / 50) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose]) (by norm_num) ⟨h', hp.2⟩
  · -- `(7, 2)`
    have hκ' : κ = 2 / 7 := by rw [hκ]; norm_num
    refine split (729 / 2000) (19 / 3000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose])
      (low _ (by norm_num) (by norm_num) ?_ ?_ ?_) <;> rw [hκ'] <;> norm_num

/-- For `0 < k` and `2 * k < n`, the target holds for `k / n ≤ p < 1` if `3 * k < n` or `n = 3` (in
which case `k = 1`). -/
lemma err_right_low {n k : ℕ} (hk : 0 < k) (hkn : 2 * k < n) (h : 3 * k < n ∨ n = 3) {κ p : ℝ}
    (hκ : κ = (k : ℝ) / n) (hp : p ∈ Ico κ 1) : err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  rcases le_or_gt 8 n with h8 | h8
  · have h3 : 3 * k < n := by omega
    rcases lt_or_ge (5 * k) n with h5 | h5
    · exact err_right_low_a hk h3 h8 h5 hκ hp
    · exact err_right_low_b hk h3 h8 h5 hκ hp
  · exact err_right_pairs hk hkn (by omega) h hκ hp

end BerryEsseenWanted.SchulzBernoulliOptimum.Internal
