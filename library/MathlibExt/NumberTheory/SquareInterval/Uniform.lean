/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Defs
import MathlibExt.NumberTheory.SquareInterval.Base
import MathlibExt.NumberTheory.SquareInterval.Step
import MathlibExt.NumberTheory.SquareInterval.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sieve estimates in the reciprocal-density coordinate

At a prime step `p`, dividing the multiples by `p` produces a shorter interval with
exactly the old sieve cutoff. Induction on this cutoff lets the starting point and the
length of the interval vary. The scale is chosen by the first crossing of a density
threshold, not by finding a prime in a short interval.
-/

namespace Nat.SquareInterval

open Finset

/-- Normalization of the sieve coordinate. -/
public theorem density_mul_height (k : ℕ) : density k * height k = 0.585 := by
  rw [height, mul_div_cancel₀ _ (density_pos k).ne']

/-- Assume `0.518 ≤ density n * log (n + 1) ≤ 0.585` for each `n ≥ 10` with `n + 1` prime.
Then every prime `p ≥ 11` satisfies `0.518 * height (p - 1) ≤ 0.585 * log p` and
`log p ≤ height (p - 1)`. -/
public theorem log_vs_height {p : ℕ} (hp : p.Prime) (hp' : 11 ≤ p)
    (hprod : ∀ n : ℕ, 10 ≤ n → (n + 1).Prime →
      0.518 ≤ density n * Real.log (n + 1 : ℝ) ∧ density n * Real.log (n + 1 : ℝ) ≤ 0.585) :
    0.518 * height (p - 1) ≤ 0.585 * Real.log p ∧ Real.log p ≤ height (p - 1) := by
  have he : p - 1 + 1 = p := by omega
  have hh := hprod (p - 1) (by omega) (by rwa [he])
  rw [← Nat.cast_add_one, he] at hh
  constructor
  · apply le_of_mul_le_mul_left _ (density_pos (p - 1))
    linarith only [hh.1, density_mul_height (p - 1)]
  · apply le_of_mul_le_mul_left _ (density_pos (p - 1))
    rw [density_mul_height]
    exact hh.2

/-- Assume `log p ≤ height (p - 1)` for each prime `p ≥ 11`. For `a ≥ 0`, `h > 1`
and `k ≥ 10`, the survivor count in `(a, a + h]` satisfies both the discrepancy estimate
and the short-interval bound in `SieveEstimate` at density `density k` and scale `height k`. -/
public theorem uniform_of_height
    (hlog : ∀ p : ℕ, p.Prime → 11 ≤ p → Real.log p ≤ height (p - 1))
    (k : ℕ) (hk : 10 ≤ k) (a h : ℝ) (ha : 0 ≤ a) (hh : 1 < h) :
    SieveEstimate (density k) (height k) h (num a h k) := by
  induction k, hk using Nat.le_induction generalizing a h with
  | base => exact sieve_start a h ha hh
  | succ k hk ih =>
    by_cases hp : (k + 1).Prime
    · have he := num_succ a h ha (by linarith) k hp
      have hs : 0 ≤ num a h (k + 1) := Nat.cast_nonneg _
      rw [density_succ_prime hp, height_succ_prime hp, he]
      refine sieve_step (density_pos k) (height_pos k) (density_mul_height k) hh
        (by exact_mod_cast (show 11 ≤ k + 1 by omega)) ?_ (Nat.cast_nonneg _) (by linarith)
        (ih a h ha hh) (fun h' => ih _ _ (by positivity) h')
      simpa only [Nat.add_sub_cancel] using hlog (k + 1) hp (by omega)
    · have hn : num a h (k + 1) = num a h k := by
        simp only [num, rough, primesLE_succ, ite_eq_right hp]
      rw [hn, height, density_succ_not_prime hp]
      exact ih a h ha hh

private lemma initial_height : height 88 < 4.8 := by
  have ht : primesLE 88 = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
      43, 47, 53, 59, 61, 67, 71, 73, 79, 83} := by decide +kernel
  norm_num [height, density, ht, Finset.prod_insert]

/-- Assume `log p ≤ height (p - 1)` for every prime `p ≥ 11`. For any `L ≥ 37` there
is a cutoff `k ≥ 89` with `0.13 L ≤ height k ≤ 0.132 L`. -/
public theorem exists_cutoff
    (hlog : ∀ p : ℕ, p.Prime → 11 ≤ p → Real.log p ≤ height (p - 1))
    (L : ℝ) (hl : 37 ≤ L) :
    ∃ k : ℕ, 89 ≤ k ∧ 0.13 * L ≤ height k ∧ height k ≤ 0.132 * L := by
  classical
  have hex : ∃ k : ℕ, 0.13 * L ≤ height k := by
    obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (⌈Real.exp L⌉₊ + 11)
    have he : Real.exp L ≤ (p : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (by omega))
    have hlp := Real.log_le_log (Real.exp_pos L) he
    rw [Real.log_exp] at hlp
    exact ⟨p - 1, (show 0.13 * L ≤ Real.log p by linarith).trans (hlog p hpr (by omega))⟩
  let k := Nat.find hex
  have hk : 0.13 * L ≤ height k := Nat.find_spec hex
  have hlarge : 89 ≤ k := by
    by_contra! h
    linarith [height_mono (show k ≤ 88 by omega), initial_height]
  have hprev : height (k - 1) < 0.13 * L := lt_of_not_ge
    (Nat.find_min hex (show k - 1 < k by omega))
  refine ⟨k, hlarge, hk, ?_⟩
  have he : k - 1 + 1 = k := by omega
  have hp : (k - 1 + 1).Prime := by
    by_contra hn
    have hh := density_succ_not_prime hn
    rw [he] at hh
    unfold height at hprev hk
    rw [hh] at hk
    exact hprev.not_ge hk
  have ht := height_succ_prime hp
  rw [he] at ht
  have hk' : (89 : ℝ) ≤ k := by exact_mod_cast hlarge
  have hi : (88 : ℝ) / 89 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 / 89 := one_div_le_one_div_of_le (by norm_num) hk'
    linarith
  rw [ht, div_le_iff₀ (by linarith : 0 < 1 - 1 / (k : ℝ))]
  linarith [mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ 0.132 * L)]

end Nat.SquareInterval
