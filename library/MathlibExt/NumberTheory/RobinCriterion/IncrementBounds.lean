/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.LogDivisors
public import MathlibExt.NumberTheory.RobinCriterion.ScaledLogs

/-!
# Pricing one exponent increment

For `p ≥ 2`, raising the exponent from `j` to `j+1` increases the logarithmic gain by
`log(1 + 1/(p + ⋯ + p^(j+1)))`. Charge a price proportional to `log p`
and allow an extra amount when the new power does not divide 5040.
-/

namespace MetaMathlibExt.Robin

/-- Sum of powers from the first through the `(j+1)`st. -/
@[expose] public def powerTotal (p : ℕ) : ℕ → ℕ
  | 0 => p
  | j + 1 => p ^ (j + 2) + powerTotal p j

private theorem powerTotal_cast (p j : ℕ) :
    (powerTotal p j : ℝ) = p * ∑ i ∈ Finset.range (j + 1), (p : ℝ) ^ i := by
  induction j with
  | zero => simp [powerTotal]
  | succ j ih =>
    rw [powerTotal, Nat.cast_add, Nat.cast_pow, ih, Finset.sum_range_succ _ (j + 1)]
    ring

private theorem powerTotal_bounds {p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    p ≤ p ^ (j + 1) ∧ p ^ (j + 1) ≤ powerTotal p j := by
  refine ⟨le_self_pow₀ (by omega) (Nat.succ_ne_zero _), ?_⟩
  cases j with
  | zero => simp [powerTotal]
  | succ j => rw [powerTotal]; exact Nat.le_add_right _ _

private theorem increment_eq {p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    primeGain p (j + 1) - primeGain p j = Real.log (1 + 1 / (powerTotal p j : ℝ)) := by
  have h₀ : 0 < (p : ℝ) := by positivity
  let s := ∑ i ∈ Finset.range (j + 1), (p : ℝ) ^ i
  have hs : 0 < s := Finset.sum_pos' (fun _ _ => by positivity)
    ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have he : (∑ i ∈ Finset.range (j + 1 + 1), (p : ℝ) ^ i) = 1 + p * s := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ, mul_comm, add_comm]
  rw [primeGain_eq hp, primeGain_eq hp, he, ← Real.log_div (by positivity)
    (div_pos hs (by positivity)).ne', powerTotal_cast]
  congr 1
  change (1 + p * s) / (p : ℝ) ^ (j + 1) / (s / (p : ℝ) ^ j) = 1 + 1 / (p * s)
  rw [pow_succ]
  field_simp
  ring

/-- Extra amount per power not dividing 5040, in units of `10^(-7)`. -/
@[expose] public def excess (p j d : ℕ) : ℕ :=
  if 5040 % (p ^ (j + 1)) = 0 then 0 else d

/-- Rounded upper bound on the positive part of a priced increment, in units of
`10^(-14)`, for base `p ≥ 2`. The price and extra amount use units of `10^(-7)`. -/
@[expose] public def charge (p j z d : ℕ) : ℕ :=
  let t := powerTotal p j
  (partialLog (t + 1) t 15 + 16 + excess p j d) * 10000000 - z * lowerLog p 1

/-- Exact increment of the logarithmic gain with the extra amount and the
price applied, multiplied by `10^14`. -/
@[expose] public noncomputable def netIncrement (p j z d : ℕ) : ℝ :=
  (10000000 * (primeGain p (j + 1) - primeGain p j) + excess p j d) * 10000000 -
    (z : ℝ) * (10000000 * Real.log p)

/-- For every `p ≥ 2` and step `j → j+1` the integer charge bounds the scaled
net increment above. -/
public theorem netIncrement_le {p : ℕ} (hp : 2 ≤ p) (j z d : ℕ) :
    netIncrement p j z d ≤ charge p j z d := by
  obtain ⟨h₁, h₂⟩ := powerTotal_bounds hp j
  have hi := increment_upper (hp.trans (h₁.trans h₂))
  have hl := lowerLog_le (a := p) (b := 1) Nat.one_pos (by omega)
  rw [Nat.cast_one, div_one] at hl
  have h (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show a ≤ a - b + b by omega)
  unfold netIncrement charge
  rw [increment_eq hp]
  refine le_trans ?_ (h _ _)
  push_cast
  exact sub_le_sub (by gcongr) (mul_le_mul_of_nonneg_left hl (by positivity))

/-- Price and extra amount conditions for dropping all primes above 600
and all powers with exponent at least 13. -/
@[expose] public def HighPrice (z d : ℕ) : Prop :=
  100000000000000 + d * 10000000 * 600 ≤ z * lowerLog 600 1 * 600 ∧
  100000000000000 + d * 10000000 * 8192 ≤ z * lowerLog 2 1 * 8192

private theorem omitted {p q r z d : ℕ} (hp : 2 ≤ p) (j : ℕ)
    (hq : 0 < q) (hpq : q ≤ p) (hr : 0 < r) (ht : r ≤ powerTotal p j)
    (hz : 100000000000000 + d * 10000000 * r ≤ z * lowerLog q 1 * r) :
    netIncrement p j z d ≤ 0 := by
  have hl := lowerLog_le (a := q) (b := 1) Nat.one_pos hq
  rw [Nat.cast_one, div_one] at hl
  have hl' := hl.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr hpq)) (by norm_num))
  have he : (excess p j d : ℝ) ≤ d := by
    unfold excess
    split <;> simp
  have hr' : 0 < (r : ℝ) := by positivity
  have ht0 := hr.trans_le ht
  have hi := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (powerTotal p j : ℝ) by positivity)
  rw [add_sub_cancel_left] at hi
  have hi' := hi.trans (one_div_le_one_div_of_le hr' (Nat.cast_le.mpr ht))
  have hz' : 100000000000000 + (d : ℝ) * 10000000 * r ≤ z * (lowerLog q 1 : ℝ) * r := by
    exact_mod_cast hz
  have hb : 100000000000000 / (r : ℝ) + d * 10000000 ≤ z * (lowerLog q 1 : ℝ) := by
    rw [← le_sub_iff_add_le, div_le_iff₀ hr']
    linarith
  rw [netIncrement, increment_eq hp]
  rw [div_eq_mul_inv] at hb
  rw [one_div (r : ℝ)] at hi'
  linarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α := ℝ) z)]

/-- Under the two integer price conditions the scaled net increment is
nonpositive for bases above 600 or steps with `j ≥ 12`, assuming `p ≥ 2`. -/
public theorem netIncrement_nonpos {p j z d : ℕ} (hp : 2 ≤ p) (hz : HighPrice z d)
    (h : 600 < p ∨ 12 ≤ j) : netIncrement p j z d ≤ 0 := by
  obtain ⟨h₁, h₂⟩ := powerTotal_bounds hp j
  rcases h with h | h
  · exact omitted hp j (by decide) h.le (by decide) (h.le.trans (h₁.trans h₂)) hz.1
  · refine omitted hp j (by decide) hp (by decide) (le_trans ?_ h₂) hz.2
    exact (show 8192 = 2 ^ (12 + 1) by decide).le.trans
      ((Nat.pow_le_pow_left hp (12 + 1)).trans (Nat.pow_le_pow_of_le hp (by omega)))

end MetaMathlibExt.Robin
