/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.BaseEstimate

/-!
# Numerical bounds for descent through the marked layers

At every level `k`, the threshold lies between `16` and `32`, and multiplying it by
`4 ^ exponent k` gives at most `threshold (k + 1)`. A level-`k` thin mark of weight less than
`32` has more than `2 ^ (2 * k + 10) * (8 + baseBudget (k - 1))` indices.

## References

* [M. Talagrand, *Maharam's problem* (§5, Theorem 5.1, (5.1)–(5.7))][talagrand2006maharam]
-/

@[expose] public section

open scoped NNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- The uniform lower threshold used at layer `k`. -/
noncomputable def threshold (k : ℕ) : ℝ≥0 := (2 : ℝ≥0) ^ (5 - ((k : ℝ) + 4)⁻¹ : ℝ)

/-- All the thresholds are at most the terminal base bound. -/
theorem threshold_le (k : ℕ) : threshold k ≤ 32 := calc
  _ ≤ (2 : ℝ≥0) ^ (5 : ℝ) := NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by
    have h : 0 ≤ ((k : ℝ) + 4)⁻¹ := by positivity
    linarith)
  _ = _ := by norm_num

/-- The thresholds stay above sixteen. -/
theorem le_threshold (k : ℕ) : 16 ≤ threshold k := calc
  (16 : ℝ≥0) = 2 ^ (4 : ℝ) := by norm_num
  _ ≤ _ := NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by
    have h : ((k : ℝ) + 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith)

/-- Repricing by a quarter of the indices fits inside the next threshold. -/
theorem threshold_step (k : ℕ) : threshold k * (4 : ℝ≥0) ^ exponent k ≤ threshold (k + 1) := by
  unfold threshold exponent
  rw [show (4 : ℝ≥0) = 2 ^ (2 : ℝ) by norm_num, ← NNReal.rpow_mul, ← NNReal.rpow_add (by norm_num)]
  apply NNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  rw [show (k : ℝ) + 1 + 4 = k + 5 by ring]
  have h4 : 0 < (k : ℝ) + 4 := by positivity
  have h5 : 0 < (k : ℝ) + 5 := by positivity
  field_simp
  nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

/-- The base coordinate budgets grow with the level. -/
theorem baseBudget_mono : Monotone baseBudget := by
  intro i j hij
  unfold baseBudget
  gcongr
  exact Nat.one_le_two_pow

/-- At the thin layer `r`, fewer than this many indices would incur price at least `32`. -/
theorem cheap_thin_card {r : ℕ} {ν : Event → ENNReal} {x : Mark Event}
    (hx : x ∈ thinFamily r ν) (hw : x.weight < 32) :
    2 ^ (2 * r + 10) * (8 + baseBudget (r - 1)) < x.indices.card := by
  obtain ⟨hne, _, _, heq, _⟩ := hx
  by_contra! hc
  let a : ℝ≥0 := 2 ^ (r + 5)
  let d := (r + 5) ^ 3
  have hnat : ((2 ^ (r + 5)) ^ d) * x.indices.card ≤ thinBudget r := by
    unfold thinBudget
    rw [pow_add _ (2 * r + 10), show (r + 5) ^ 4 = (r + 5) * d by dsimp [d]; ring, pow_mul]
    calc _ ≤ (2 ^ (r + 5)) ^ d * (2 ^ (2 * r + 10) * (8 + baseBudget (r - 1))) :=
           Nat.mul_le_mul_left _ hc
         _ = _ := by ring
  have hs : 0 < x.indices.card := Finset.card_pos.mpr hne
  have hr : a ^ d ≤ (thinBudget r : ℝ≥0) / x.indices.card :=
    (le_div_iff₀ (by exact_mod_cast hs)).mpr (by dsimp [a]; exact_mod_cast hnat)
  have hpow : (a ^ d : ℝ≥0) ^ exponent r = a := by
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    have he : (d : ℝ) * exponent r = 1 := by
      simp [d, exponent, ne_of_gt (by positivity : 0 < (r : ℝ) + 5)]
    rw [he, NNReal.rpow_one]
  have h := NNReal.rpow_le_rpow hr (by unfold exponent; positivity : 0 ≤ exponent r)
  rw [hpow] at h
  apply hw.not_ge
  rw [heq, price]
  calc (32 : ℝ≥0) = (1 / 2 : ℝ≥0) ^ r * a := by
         dsimp [a]; rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
       _ ≤ _ := mul_le_mul_of_nonneg_left h zero_le

end MathlibExt.MeasureTheory.Talagrand
