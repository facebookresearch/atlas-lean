/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer bounds for natural logarithms

Write a positive integer as `2 ^ j * (1 - z)` with `0 ≤ z ≤ 1/2`.
Use 24 terms for `-log (1 - z)`, rounding each term down after scaling
by 10^14. The same precision suffices both for the divisor lists and for
the larger endpoint in the bound on the index of the prime.
-/

namespace MetaMathlibExt.LogPrimeEnvelope

open Finset Real

/-- Sum of the first `n` scaled terms for −log(1 − u/v). Each term is
rounded down separately, using natural division with scale 10^14. -/
@[expose] public def taylor (u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => taylor u v n + 100000000000000 * u ^ (n + 1) / ((n + 1) * v ^ (n + 1))

/-- Binary normalization followed by subtraction of the rounded series
from a scaled upper approximation to `j * log 2`, with `j = log₂ d + 1`
using the integer logarithm. -/
@[expose] public def upper (d : ℕ) : ℕ :=
  let j := Nat.log2 d + 1
  let y := 2 ^ j
  j * 69314718080000 - taylor (y - d) y 24

private theorem rounding (u v : ℕ) (hv : 0 < v) (n : ℕ) :
    let s := 100000000000000 * ∑ i ∈ range n, ((u : ℝ) / v) ^ (i + 1) / (i + 1)
    (taylor u v n : ℝ) ≤ s ∧ s ≤ taylor u v n + (n : ℝ) := by
  induction n with
  | zero => simp [taylor]
  | succ n ih =>
    let m := 100000000000000 * u ^ (n + 1)
    let k := (n + 1) * v ^ (n + 1)
    have hk : 0 < k := by unfold k; positivity
    have h₁ : ((m / k : ℕ) : ℝ) ≤ (m : ℝ) / k := Nat.cast_div_le
    have h₂ : (m : ℝ) / k ≤ ((m / k : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity), add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a := m) hk).le
    have he : (m : ℝ) / k =
        100000000000000 * (((u : ℝ) / v) ^ (n + 1) / (n + 1)) := by
      unfold m k
      push_cast
      rw [div_pow]
      field_simp
    rw [he] at h₁ h₂
    dsimp only at *
    rw [sum_range_succ, taylor, Nat.cast_add, Nat.cast_succ, mul_add]
    constructor <;> linarith

private theorem series_error {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    let s := ∑ i ∈ range 24, x ^ (i + 1) / (i + 1)
    (-1 : ℝ) / 2 ^ 24 ≤ s + log (1 - x) ∧ s + log (1 - x) ≤ 0 := by
  have h : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have hs := hasSum_pow_div_log_of_abs_lt_one h
  have ht := hs.summable.sum_le_tsum (range 24) (fun i _ => by positivity)
  rw [hs.tsum_eq] at ht
  have he := (abs_le.mp (abs_log_sub_add_sum_range_le h 24)).1
  rw [abs_of_nonneg hx] at he
  have hr : x ^ (24 + 1) / (1 - x) ≤ (1 / 2 : ℝ) ^ (24 + 1) / (1 - 1 / 2) := by
    gcongr
  dsimp only
  constructor <;> linarith

/-- For positive `d < 2^58`, `upper d` bounds `10^14 * log d` from above,
and subtracting 10^7 in the naturals gives a lower bound. -/
public theorem log_bounds {d : ℕ} (hd : 0 < d) (hd' : d < 2 ^ 58) :
    ((upper d - 10000000 : ℕ) : ℝ) ≤ 100000000000000 * log d ∧
    100000000000000 * log d ≤ (upper d : ℝ) := by
  let j := d.log2 + 1
  let y := 2 ^ j
  have hj : j ≤ 58 := (Nat.log2_lt hd.ne').mpr hd'
  have hy : d < y := by
    unfold y j
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) d
  have hy' : y ≤ 2 * d := by
    unfold y j
    rw [Nat.log2_eq_log_two, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hd.ne')
  have hy₀ : 0 < y := hd.trans hy
  let x : ℝ := ((y - d : ℕ) : ℝ) / y
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 / 2 := by
    unfold x
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (y - d) * 2 ≤ 1 * y by omega)
  have hlog : log (1 - x) = log d - j * log 2 := by
    have he : 1 - x = (d : ℝ) / y := by
      unfold x
      rw [Nat.cast_sub hy.le]
      field_simp
      ring
    rw [he, log_div (by positivity) (by positivity)]
    unfold y
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have hr := rounding (y - d) y hy₀ 24
  have hs := series_error hx hx'
  dsimp only at hr hs
  rw [hlog] at hs
  have h₂ := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  have h₃ := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  have h₄ : (j : ℝ) ≤ 58 := by exact_mod_cast hj
  have h₅ : 0 ≤ 100000000000000 * log d :=
    mul_nonneg (by norm_num) (log_natCast_nonneg _)
  have hu : 100000000000000 * log d ≤ (j : ℝ) * 69314718080000 - taylor (y - d) y 24 := by
    linarith only [hr.1, hs.2, h₂]
  have hn : taylor (y - d) y 24 ≤ j * 69314718080000 := by
    exact_mod_cast (sub_nonneg.mp (h₅.trans hu))
  have he : (upper d : ℝ) = (j : ℝ) * 69314718080000 - taylor (y - d) y 24 := by
    change ((j * 69314718080000 - taylor (y - d) y 24 : ℕ) : ℝ) = _
    rw [Nat.cast_sub hn, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨?_, he.symm ▸ hu⟩
  by_cases hl : 10000000 ≤ upper d
  · rw [Nat.cast_sub hl, he]
    norm_num only [Nat.cast_ofNat] at hr ⊢
    linarith only [hr.2, hs.1, h₃, h₄]
  · rw [Nat.sub_eq_zero_of_le (by omega : upper d ≤ 10000000), Nat.cast_zero]
    exact h₅

end MetaMathlibExt.LogPrimeEnvelope
