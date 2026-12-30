/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.Kernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper bounds for the smoothing kernel

On the lower half of the frequency interval, the quadratic loss
in the cotangent term compensates for the contribution of the
other component to the squared modulus. On the upper half, reflection
exhibits the factor `1 - s` which controls the last frequencies.
-/

public section

namespace BerryEsseen.VanBeek

open Real

private theorem pi_sq : π ^ 2 ≤ 10 := by nlinarith [pi_pos, pi_lt_d2]

private theorem cubic_bound {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    s ^ 2 * (1 - s) * (6 - 13 * s) ≤ 18 / 100 := by
  have h : s ^ 2 * (6 - 13 * s) ≤ 32 / 169 := by
    nlinarith [mul_nonneg (sq_nonneg (13 * s - 4)) (show 0 ≤ 13 * s + 2 by positivity)]
  rw [mul_right_comm]
  rcases le_total s (1 / 10) with h₁ | h₁
  · calc
      s ^ 2 * (6 - 13 * s) * (1 - s) ≤ ((1 / 10) ^ 2 * 6) * 1 := by
        have : 0 ≤ 1 - s := by linarith
        have : 0 ≤ 6 - 13 * s := by linarith
        gcongr <;> linarith
      _ ≤ _ := by norm_num
  calc
    s ^ 2 * (6 - 13 * s) * (1 - s) ≤ 32 / 169 * (9 / 10) := by
      exact mul_le_mul h (by linarith) (by linarith) (by norm_num)
    _ ≤ _ := by norm_num

private theorem lower_half_sq {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    (1 - (1 - s) * (π * s) ^ 2 / 3) ^ 2 + (π * s * (1 - s)) ^ 2 ≤ (105 / 100) ^ 2 := by
  have hs₁ : 0 ≤ 1 - s := by linarith
  have hp : π ^ 2 * (s * (1 - s)) ≤ 10 * (1 / 4) :=
    mul_le_mul pi_sq (by nlinarith [sq_nonneg (s - 1 / 2)]) (by positivity) (by norm_num)
  calc
    _ = 1 + π ^ 2 * s ^ 2 * (1 - s) *
        (1 / 3 - s + s * (π ^ 2 * (s * (1 - s))) / 9) := by ring
    _ ≤ 1 + π ^ 2 * s ^ 2 * (1 - s) * ((6 - 13 * s) / 18) := by
      gcongr
      linarith [mul_le_mul_of_nonneg_left hp hs]
    _ = 1 + π ^ 2 * (s ^ 2 * (1 - s) * (6 - 13 * s)) / 18 := by ring
    _ ≤ 1 + π ^ 2 * (18 / 100) / 18 := by
      gcongr
      exact cubic_bound hs hs'
    _ ≤ _ := by linarith [pi_sq]

/-- For normalized frequencies `0 < s ≤ 1/2`, the kernel is at most
`105/100`. -/
theorem kernel_first {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) : kernel s ≤ 105 / 100 := by
  obtain ⟨hc, _, ht⟩ := cot_bounds (by positivity : 0 < π * s) (by nlinarith [pi_pos])
  have h1 : 0 ≤ 1 - s := by linarith
  apply le_of_sq_le_sq _ (by norm_num)
  rw [kernel_sq]
  refine le_trans ?_ (lower_half_sq hs.le hs')
  apply add_le_add_left
  rw [show π * s * (1 - s) * cot (π * s) = (1 - s) * (π * s * cot (π * s)) by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left ht h1]) _

/-- For `1/2 ≤ s < 1`, the kernel is bounded by
`3.142 s (1 - s) (1 + 1.25 (1 - s)²)`. -/
theorem kernel_second {s : ℝ} (hs : 1 / 2 ≤ s) (hs' : s < 1) :
    kernel s ≤ (3142 / 1000) * s * (1 - s) * (1 + 5 / 4 * (1 - s) ^ 2) := by
  let w := 1 - s
  let a := π * s * w
  have hw : 0 < w := sub_pos.mpr hs'
  have hw' : w ≤ 1 / 2 := by unfold w; linarith
  have hs₀ : 0 < s := by linarith
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨_, hl, hu⟩ := cot_bounds (by positivity : 0 < π * w) (by nlinarith [pi_pos])
  have hcot : cot (π * s) = -cot (π * w) := by
    rw [show π * w = π - π * s by unfold w; ring, cot_eq_cos_div_sin, cot_eq_cos_div_sin,
      cos_pi_sub, sin_pi_sub, neg_div, neg_neg]
  have h₁ : 0 ≤ s * (1 - π * w * cot (π * w)) :=
    mul_nonneg hs₀.le (by linarith [sq_nonneg (π * w)])
  have h₂ : s * (1 - π * w * cot (π * w)) ≤ a * (π * w) / 2 := by
    unfold a
    linarith [mul_le_mul_of_nonneg_left hl hs₀.le]
  calc
    kernel s ≤ a * (1 + 5 / 4 * w ^ 2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [kernel_sq, hcot,
        show s + π * s * (1 - s) * -cot (π * w) = s * (1 - π * w * cot (π * w)) by
          unfold w; ring]
      refine (add_le_add_left (pow_le_pow_left₀ h₁ h₂ 2) (a ^ 2)).trans ?_
      rw [mul_pow a (1 + _)]
      have h : 1 + π ^ 2 * w ^ 2 / 4 ≤ (1 + 5 / 4 * w ^ 2) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right pi_sq (sq_nonneg w), sq_nonneg (w ^ 2)]
      linarith [mul_le_mul_of_nonneg_left h (sq_nonneg a)]
    _ ≤ _ := by
      change π * s * w * _ ≤ (3142 / 1000) * s * w * (1 + 5 / 4 * w ^ 2)
      gcongr
      linarith [pi_lt_d4]

/-- The kernel is bounded by two on the entire open frequency interval. -/
theorem kernel_le_two {s : ℝ} (hs : 0 < s) (hs' : s < 1) : kernel s ≤ 2 := by
  rcases le_total s (1 / 2) with h | h
  · exact (kernel_first hs h).trans (by norm_num)
  refine (kernel_second h hs').trans ?_
  rw [mul_assoc (3142 / 1000 : ℝ) s]
  have hw : 0 < 1 - s := by linarith
  calc
    _ ≤ (3142 / 1000 : ℝ) * (1 / 4) * (1 + 5 / 4 * (1 / 2) ^ 2) := by
      gcongr
      · nlinarith [sq_nonneg (s - 1 / 2)]
      linarith
    _ ≤ _ := by norm_num

/-- On `3/4 ≤ s < 1` the kernel is at most `4 (1 - s)`. -/
theorem kernel_last {s : ℝ} (hs : 3 / 4 ≤ s) (hs' : s < 1) : kernel s ≤ 4 * (1 - s) := by
  refine (kernel_second (by linarith) hs').trans ?_
  have hw : 0 < 1 - s := by linarith
  calc
    _ ≤ (3142 / 1000) * 1 * (1 - s) * (1 + 5 / 4 * (1 / 4) ^ 2) := by
      have hs₀ : 0 ≤ s := by linarith
      gcongr
      linarith
    _ ≤ _ := by linarith

end BerryEsseen.VanBeek
