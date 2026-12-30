/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.Grid
public import MathlibExt.Probability.BerryEsseen.VanBeek.KernelBounds
import MathlibExt.Probability.BerryEsseen.VanBeek.GaussianGrid
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grid bound for small third moment ratios

For `0 < δ ≤ 1/10`, use the Taylor estimate up to the first quarter
of the frequency interval. Between the first and third quarters the
decay exponent is at least `1/(8δ²)`. Beyond the third quarter the
kernel is small enough to cancel the vanishing factor in the exponent.
The last step uses `Real.mul_exp_neg_le_exp_neg_one`. The two
latter ranges give the same pointwise bound.
-/

public section

namespace BerryEsseen.VanBeek

open Real

variable {δ s : ℝ}

private theorem first_quarter (hd : 0 < δ) (hu : δ ≤ 1 / 10)
    (hs : 0 < s) (hs' : s ≤ 1 / 4) :
    envelope δ s ≤ 26 / 100 * (5 / (2 * δ)) * moment (5 / (2 * δ) * s) := by
  let t := 5 / (2 * δ) * s
  have hf : 99 / 100 ≤ fraction δ :=
    le_trans (by nlinarith) (le_max_right _ (1 - δ ^ 2))
  have ha : 37 / 100 ≤ fraction δ * (1 - s) / 2 := by
    linarith [mul_le_mul hf (by linarith : 3 / 4 ≤ 1 - s) (by norm_num) (by linarith)]
  have he : exp (-(fraction δ * (exponent δ s * (1 - s)))) ≤ exp (-(37 / 100) * t ^ 2) := by
    have ht : exponent δ s = t ^ 2 / 2 := by unfold t exponent; ring
    rw [exp_le_exp, ht]
    linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg t)]
  have ht : 0 ≤ 5 / (2 * δ) * t ^ 2 * exp (-(37 / 100) * t ^ 2) := by positivity
  rw [envelope]
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (kernel_nonneg _)).trans ?_
  rw [taylorBound]
  calc
    _ ≤ 105 / 100 * ((125 / 8) * s ^ 2 * (1 / 6 + 5 * (1 / 4) / 16) *
        exp (-(37 / 100) * t ^ 2) / δ ^ 3) := by
      have hk := kernel_first hs (by linarith)
      gcongr
    _ = (105 / 100 * (1 / 6 + 5 * (1 / 4) / 16)) *
        (5 / (2 * δ) * t ^ 2 * exp (-(37 / 100) * t ^ 2)) := by
      unfold t
      ring
    _ ≤ _ := by
      change _ ≤ 26 / 100 * (5 / (2 * δ)) * moment t
      unfold moment
      linarith

private theorem use_modulus (hd : 0 < δ) (hs : 0 < s) :
    envelope δ s ≤ kernel s *
      (2 * exp (-(exponent δ s * (1 - s))) / (s * δ)) := by
  have hp : 0 ≤ exponent δ s := by unfold exponent; positivity
  have he : exp (-(exponent δ s)) ≤ exp (-(exponent δ s * (1 - s))) :=
    exp_le_exp.mpr (by nlinarith)
  rw [envelope]
  apply mul_le_mul_of_nonneg_left _ (kernel_nonneg _)
  exact (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

private theorem fourth_term (hd : 0 < δ) {x : ℝ} (hx : 1 / (8 * δ ^ 2) ≤ x) :
    exp (-x) ≤ 24 * (8 * δ ^ 2) ^ 4 := by
  have h := Real.pow_div_factorial_le_exp (1 / (8 * δ ^ 2)) (by positivity) 4
  rw [show (↑(Nat.factorial 4) : ℝ) = 24 by norm_num [Nat.factorial]] at h
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h' := h.trans (exp_le_exp.mpr hx)
  field_simp at h'
  linarith

private theorem central (hd : 0 < δ) (hu : δ ≤ 1 / 10)
    (hs : 1 / 4 ≤ s) (hs' : s ≤ 3 / 4) : envelope δ s ≤ 3 / 10 := by
  have hs₀ : 0 < s := by linarith
  have hy : 1 / (8 * δ ^ 2) ≤ exponent δ s * (1 - s) := by
    unfold exponent
    field_simp
    have h : 0 ≤ s * (3 / 4 - s) + 3 / 16 := by
      have : 0 ≤ 3 / 4 - s := by linarith
      positivity
    linarith [mul_nonneg (sub_nonneg.mpr hs) h]
  have he := fourth_term hd hy
  refine (use_modulus hd hs₀).trans ?_
  calc
    _ ≤ 2 * (2 * (24 * (8 * δ ^ 2) ^ 4) / (1 / 4 * δ)) := by
      have hk := kernel_le_two hs₀ (by linarith)
      gcongr
    _ ≤ _ := by
      field_simp
      linarith [pow_le_pow_left₀ hd.le hu 7]

private theorem final_quarter (hd : 0 < δ) (hu : δ ≤ 1 / 10)
    (hs : 3 / 4 ≤ s) (hs' : s < 1) : envelope δ s ≤ 3 / 10 := by
  have hs₀ : 0 < s := by linarith
  have hw : 0 < 1 - s := by linarith
  have hy : 7 / 4 * (1 - s) / δ ^ 2 ≤ exponent δ s * (1 - s) := by
    rw [exponent, mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ hw.le
    field_simp
    nlinarith
  have he : exp (-(exponent δ s * (1 - s))) ≤ 2 / 5 / (7 / 4 * (1 - s) / δ ^ 2) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine (mul_le_mul_of_nonneg_right hy (exp_pos _).le).trans ?_
    refine (Real.mul_exp_neg_le_exp_neg_one _).trans ?_
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  refine (use_modulus hd hs₀).trans ?_
  calc
    _ ≤ 4 * (1 - s) * (2 * (2 / 5 / (7 / 4 * (1 - s) / δ ^ 2)) / (3 / 4 * δ)) := by
      have hk := kernel_last hs hs'
      gcongr
    _ ≤ _ := by field_simp; linarith

private theorem pointwise (hd : 0 < δ) (hu : δ ≤ 1 / 10)
    (hs : 0 < s) (hs' : s < 1) :
    envelope δ s ≤ 3 / 10 + 26 / 100 * (5 / (2 * δ)) * moment (5 / (2 * δ) * s) := by
  rcases le_total s (1 / 4) with h | h
  · exact (first_quarter hd hu hs h).trans (le_add_of_nonneg_left (by norm_num))
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (moment_nonneg _))
  rcases le_total s (3 / 4) with h' | h'
  · exact central hd hu h h'
  exact final_quarter hd hu h' hs'

/-- The grid bound holds at every positive ratio at most `1/10`,
by summing the pointwise estimate and using `grid_moment`. -/
theorem grid_small (hd : 0 < δ) (hu : δ ≤ 1 / 10) : GridBound δ := by
  let T := 5 / (2 * δ)
  have ht : 0 < T := by unfold T; positivity
  refine ⟨26 / 100 * (2 * T ^ 3), fun N hn => ?_⟩
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  refine (Finset.sum_le_sum (g := fun k : ℕ =>
    3 / 10 + 26 / 100 * T * moment (T * (k / (N : ℝ)))) ?_).trans ?_
  · intro k hk
    obtain ⟨hk, hk'⟩ := Finset.mem_Ico.mp hk
    have hk₀ : 0 < k := hk
    exact pointwise hd hu (by positivity) ((div_lt_one hn').mpr (by exact_mod_cast hk'))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hn,
    Nat.cast_one, ← Finset.mul_sum]
  linarith [grid_moment ht hn]

end BerryEsseen.VanBeek
