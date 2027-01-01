/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Product moments of prime divisibility indicators

The mean of a product of weights attached to distinct prime divisors factors exactly over
any full period. This follows by expanding over subsets and counting common multiples.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset

private theorem all_dvd_iff {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {n : ℕ} :
    (∀ p ∈ s, p ∣ n) ↔ (∏ p ∈ s, p) ∣ n :=
  ⟨Finset.prod_primes_dvd n (fun p hp ↦ (hs p hp).prime),
    fun h _ hp ↦ (dvd_prod_of_mem id hp).trans h⟩

private theorem mean_weight_on_multiples {d Q : ℕ} (hd : 0 < d) (hQ : 0 < Q) (hdQ : d ∣ Q)
    (c : ℝ) : (∑ n ∈ range Q, if d ∣ n then c else 0) / Q = c / d := by
  have hcard : ((range Q).filter (d ∣ ·)).card = Q / d := by
    simpa [Nat.count_eq_card_filter_range, Nat.modEq_zero_iff_dvd, Nat.mod_eq_zero_of_dvd hdQ] using
      Nat.count_modEq_card Q hd 0
  rw [← sum_filter, sum_const, nsmul_eq_mul, hcard, Nat.cast_div hdQ (Nat.cast_ne_zero.mpr hd.ne')]
  field_simp [Nat.cast_ne_zero.mpr hQ.ne']

/-- **Product moments of prime divisors over a full period.** Let $S$ be a finite set of
primes whose product divides the positive integer $Q$. For any real weights $f(p)$, the mean
over $0\le n<Q$ of the product of $f(p)$ over $p\in S$ dividing $n$ equals the product of
$1+(f(p)-1)/p$ over $p\in S$. -/
public theorem mean_prod_prime_divisors {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {Q : ℕ}
    (hQ : 0 < Q) (hsQ : (∏ p ∈ s, p) ∣ Q) (f : ℕ → ℝ) :
    (∑ n ∈ range Q, ∏ p ∈ s with p ∣ n, f p) / Q = ∏ p ∈ s, (1 + (f p - 1) / p) := by
  classical
  have hfactor (n p : ℕ) : (if p ∣ n then f p else 1) = 1 + if p ∣ n then f p - 1 else 0 := by
    split_ifs <;> ring
  simp_rw [prod_filter, hfactor, prod_one_add]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro t ht
  have ht' := mem_powerset.mp ht
  have hprime (p : ℕ) (hp : p ∈ t) := hs p (ht' hp)
  have hd : 0 < ∏ p ∈ t, p := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p hp ↦
    (hprime p hp).ne_zero)
  have hdQ := (prod_dvd_prod_of_subset t s id ht').trans hsQ
  simp_rw [prod_ite_zero, all_dvd_iff hprime, prod_div_distrib]
  simpa only [Nat.cast_prod] using mean_weight_on_multiples hd hQ hdQ (∏ p ∈ t, (f p - 1))

end MathlibExt.NumberTheory.OneModDivisorDensity
