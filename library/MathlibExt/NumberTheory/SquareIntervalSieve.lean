/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.AlmostPrime
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.AlmostPrimesBetweenSquares
import MathlibExt.NumberTheory.SquareInterval.Anchor
import MathlibExt.NumberTheory.SquareInterval.Mass
import MathlibExt.NumberTheory.SquareInterval.Small
import MathlibExt.NumberTheory.SquareInterval.Summation
import MathlibExt.NumberTheory.SquareInterval.Transfer

/-!
# At most three prime factors between consecutive squares

We combine a finite sieve and a weighted interval sieve. The transition point is chosen
so that the logarithm of the interval length is at least 37 in the second argument.
Neither part needs a table of prime gaps.

## References

* [P. J. Campbell, *On the Existence of Integers with at Most 3 Prime Factors Between
  Every Pair of Consecutive Squares* (Theorem 1.1)][campbell2026squares].
-/

namespace Nat.SquareInterval

private lemma prime_product (n : ℕ) (hn : 10 ≤ n) (hp : (n + 1).Prime) :
    0.518 ≤ density n * Real.log (n + 1 : ℝ) ∧ density n * Real.log (n + 1 : ℝ) ≤ 0.585 := by
  rcases lt_or_ge n 65536 with h | h
  · exact small_density_log n hn h hp
  · exact density_log_of_mass logMass_bounds density_anchor n h

private lemma log_length {n : ℕ} (hn : 6369051672525772 ≤ n) :
    37 ≤ Real.log (2 * (n : ℝ)) := by
  have hn' : (6369051672525772 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < 2 * n)]
  calc
    Real.exp 37 = Real.exp 1 ^ 37 := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ (2.72 : ℝ) ^ 37 := pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ 2 * 6369051672525772 := by norm_num
    _ ≤ _ := by linarith

/-- **Three-almost-prime analogue of Legendre's conjecture.** For every positive integer
`n`, there is an integer `m` strictly between `n²` and `(n+1)²` with at most three prime
factors, counted with multiplicity.

Source: [P. J. Campbell, *On the Existence of Integers with at Most 3 Prime Factors Between
Every Pair of Consecutive Squares* (Theorem 1.1)][campbell2026squares]. -/
public theorem exists_isAtMostAlmostPrime_three (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m := by
  rcases lt_or_ge n 6369051672525772 with h | h
  · exact exists_isAtMostAlmostPrime_three_of_lt n hn h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : (1 : ℝ) < 2 * n := by linarith
  have ha : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have he : ⌊(n : ℝ) ^ 2 + 2 * n⌋₊ = n ^ 2 + 2 * n := by
    rw [show (n : ℝ) ^ 2 + 2 * n = ((n ^ 2 + 2 * n : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast]
  have hsize : Real.log (⌊(n : ℝ) ^ 2 + 2 * n⌋₊ : ℕ) ≤ 2 * Real.log (2 * n : ℝ) := by
    rw [he]
    push_cast
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 + 2 * n)
      (show (n : ℝ) ^ 2 + 2 * n ≤ (2 * n : ℝ) ^ 2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at hle
  obtain ⟨m, hm, h3⟩ := long_interval_of_product prime_product ha hh (log_length h) hsize
  rw [he, show ⌊(n : ℝ) ^ 2⌋₊ = n ^ 2 by rw [← Nat.cast_pow, Nat.floor_natCast]] at hm
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hm
  exact ⟨m, hl, by nlinarith, h3⟩

end Nat.SquareInterval
