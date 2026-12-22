/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlmostPrimeIndex
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.SumPrimeReciprocals

namespace MetaMathlibExt.AlmostPrimeIndex

private theorem one_factor_eq_prime : Nat.IsAlmostPrime 1 = Nat.Prime :=
  funext fun _ ↦ propext Nat.isAlmostPrime_one_iff

-- The only zero-almost prime is 1. Two rounds of prime indexing send 1 to 2 to 3.
example : almostPrimeIndexSet 1 [1, 0] = {3} := by
  ext n
  simp [almostPrimeIndexSet, one_factor_eq_prime]

-- With a prime as the last index, 2 gives the chain 2, 3, 5.
private theorem five_mem_one_one : 5 ∈ almostPrimeIndexSet 1 [1, 1] := by
  refine ⟨3, ⟨2, Nat.prime_two.isAlmostPrime_one, by decide, ?_⟩, by decide, ?_⟩
  · exact one_factor_eq_prime ▸ Nat.nth_prime_one_eq_three.symm
  · exact one_factor_eq_prime ▸ Nat.nth_prime_two_eq_five.symm

-- The case `m = 2`: the `j`-almost primes of `k`-almost prime index.
example {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    Summable fun n : almostPrimeIndexSet j [k] => (1 : ℝ) / n :=
  summable_inv_almostPrimeIndexSet hj (List.cons_ne_nil _ _) (by simpa using hk)

-- Summability makes the sum genuine (not the junk value `0`): it dominates the term `1 / 5`.
example : (1 : ℝ) / 5 ≤ ∑' n : almostPrimeIndexSet 1 [1, 1], (1 : ℝ) / n := by
  have hs := summable_inv_almostPrimeIndexSet (k := 1) (L := [1, 1]) le_rfl (by simp) (by simp)
  exact_mod_cast hs.le_tsum ⟨5, five_mem_one_one⟩ fun _ _ ↦ by positivity

-- The index list must be nonempty: the reciprocal sum of the primes diverges.
example : ¬ Summable fun n : almostPrimeIndexSet 1 [] => (1 : ℝ) / n := by
  have h : almostPrimeIndexSet 1 [] = {p | p.Prime} := by
    simp [almostPrimeIndexSet]
  rw [h]
  exact summable_subtype_iff_indicator.not.mpr not_summable_one_div_on_primes

-- The smallest positive factor count may be fixed in either position.
-- At innermost index 2, the chains are 2 → 3 → 9 and 2 → 6 → 13, respectively.
private theorem nth_two_factor_at_two : Nat.nth (Nat.IsAlmostPrime 2) 2 = 9 := by
  have h : Nat.count (Nat.IsAlmostPrime 2) 9 = 2 := by decide +kernel
  simpa only [h] using Nat.nth_count (by decide +kernel : Nat.IsAlmostPrime 2 9)

private theorem nth_two_factor_at_one : Nat.nth (Nat.IsAlmostPrime 2) 1 = 6 := by
  have h : Nat.count (Nat.IsAlmostPrime 2) 6 = 1 := by decide +kernel
  simpa only [h] using Nat.nth_count (by decide +kernel : Nat.IsAlmostPrime 2 6)

example : 9 ∈ almostPrimeIndexSet 2 [1, 1] := by
  exact ⟨3, ⟨2, Nat.prime_two.isAlmostPrime_one, by decide,
    one_factor_eq_prime ▸ Nat.nth_prime_one_eq_three.symm⟩, by decide, nth_two_factor_at_two.symm⟩

example : 13 ∈ almostPrimeIndexSet 1 [2, 1] := by
  refine ⟨6, ⟨2, Nat.prime_two.isAlmostPrime_one, by decide, nth_two_factor_at_one.symm⟩,
    by decide, ?_⟩
  rw [one_factor_eq_prime]
  have h : Nat.count Nat.Prime 13 = 5 := by decide +kernel
  simpa only [h] using (Nat.nth_count (by decide : Nat.Prime 13)).symm

-- A fixed positive outer index is not interchangeable with the inner index.
example : 9 ∉ almostPrimeIndexSet 1 [2, 1] := by
  rintro ⟨i, -, hi, he⟩
  rw [one_factor_eq_prime] at he
  have hp : Nat.Prime 9 := he ▸ Nat.prime_nth_prime _
  exact (by decide : ¬ Nat.Prime 9) hp

open Asymptotics Filter in
example {j : ℕ} (hj : 1 ≤ j) :
    (fun k : ℕ => ∑' n : almostPrimeIndexSet 1 [j, k], (1 : ℝ) / n)
      =O[atTop] fun k : ℕ => Real.exp (-(k : ℝ) / 2) :=
  tsum_inv_almostPrimeIndexSet_triple_isBigO le_rfl hj

open Asymptotics Filter in
example {j : ℕ} (hj : 1 ≤ j) :
    (fun k : ℕ => ∑' n : almostPrimeIndexSet j [1, k], (1 : ℝ) / n)
      =O[atTop] fun k : ℕ => Real.exp (-(k : ℝ) / 2) :=
  tsum_inv_almostPrimeIndexSet_triple_isBigO hj le_rfl

open Asymptotics Filter Real

-- With no iteration and a single factor, the product contributes exactly one.
example : (fun x : ℝ =>
    (Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 1 [] ∧ (n : ℝ) ≤ x} : ℝ) - x / log x)
    =O[atTop] fun x => x / log x / log (log x) := by
  simpa using almostPrimeIndexSet_count_asymptotic (k := 1) (ks := []) (by simp)

-- Three indices with a nontrivial factorial and two powers of the iterated logarithm.
example : (fun x : ℝ =>
    (Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 1 [3, 1] ∧ (n : ℝ) ≤ x} : ℝ) -
      x / log x ^ 3 * (log (log x) ^ 2 / 2))
    =O[atTop] fun x => x / log x ^ 3 * (log (log x) ^ 2 / 2) / log (log x) := by
  simpa [Nat.factorial] using
    almostPrimeIndexSet_count_asymptotic (k := 1) (ks := [3, 1]) (by decide)

open Filter

-- For primes, the power of k is zero: the sums stay bounded away from zero.
example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    c ≤ ∑' n : almostPrimeIndexSet 1 [k], (1 : ℝ) / n := by
  simpa using (tsum_inv_almostPrimeIndexSet_pair_lower_bound (j := 1) le_rfl).1

-- Semiprimes are the first case where the bound forces divergence.
example : Tendsto (fun k : ℕ ↦ ∑' n : almostPrimeIndexSet 2 [k], (1 : ℝ) / n) atTop atTop :=
  (tsum_inv_almostPrimeIndexSet_pair_lower_bound (by decide : 1 ≤ 2)).2 le_rfl

-- For three factors we get at least quadratic growth.
example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    c * (k : ℝ) ^ 2 ≤ ∑' n : almostPrimeIndexSet 3 [k], (1 : ℝ) / n :=
  (tsum_inv_almostPrimeIndexSet_pair_lower_bound (by decide : 1 ≤ 3)).1

end MetaMathlibExt.AlmostPrimeIndex
