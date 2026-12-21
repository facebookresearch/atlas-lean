/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RoughNumbers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Kuhn's weighted almost-prime sieve

On a sifted integer, charge half a unit for each occurrence of a prime in the half-open
window $[z,y)$. Collecting this charge by prime gives a first-divisor term and an exact
repeated-divisor correction. The latter can be bounded by counts of multiples of prime squares.
These are finite inequalities; no estimate for the distribution of a sifted sequence is assumed.
When all prime factors of the family belong to a prescribed sieving set, using all primes here
has the same effect: primes outside that set divide no member. The upper endpoint is not charged.
At $n=y^k$ there can be $k$ large factors, but then none can be accompanied by a smaller factor.

## References

* [A. W. Dudek and D. R. Johnston, *Almost primes between all squares*
  (§3, (3.4) and proof of Lemma 3.1)][dudek2025almost]
-/

namespace MetaMathlibExt.KuhnSieve

open Finset

/-- **Sieve window.** The finite set of primes $q$ satisfying $z \le q < y$. -/
@[expose] public def primeWindow (z y : ℕ) : Finset ℕ := (Ico z y).filter Nat.Prime

/-- **Kuhn's weight.** From $1$ subtract half the number of prime factors of $n$ in $[z,y)$,
counted with multiplicity. We use the usual prime factorization for $n>0$ and assign all exponents
zero for $n=0$. The sieve itself sums this weight only on positive integers with no prime
factor below $z$.

Source: [A. W. Dudek and D. R. Johnston, *Almost primes between all squares*
(§3, weight preceding (3.3))][dudek2025almost]. -/
@[expose] public noncomputable def weight (z y n : ℕ) : ℝ :=
  1 - (∑ q ∈ primeWindow z y, n.factorization q : ℕ) / (2 : ℝ)

private theorem window_count (P : Finset ℕ) (l : List ℕ) :
    ∑ q ∈ P, l.count q = l.countP (fun q => q ∈ P) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.count_cons, List.countP_cons, beq_iff_eq, decide_eq_true_eq,
      sum_add_distrib, sum_ite_eq, ih]

private theorem split_product (P : Finset ℕ) (y : ℕ) (l : List ℕ)
    (hl : ∀ q ∈ l, 2 ≤ q ∧ (q ∉ P → y ≤ q)) :
    let r := l.countP (fun q => q ∈ P)
    let s := l.countP (fun q => q ∉ P)
    r + s = l.length ∧ 2 ^ r * y ^ s ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hlen, hprod⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨hp₂, hpy⟩ := hl p List.mem_cons_self
    dsimp only
    simp only [List.countP_cons, decide_eq_true_eq, List.length_cons, List.prod_cons]
    by_cases hp : p ∈ P
    · simp only [hp, ite_true, not_true_eq_false, ite_false, Nat.add_zero, pow_succ]
      refine ⟨by omega, ?_⟩
      simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul hp₂ hprod
    · simp only [hp, ite_false, not_false_eq_true, ite_true, Nat.add_zero, pow_succ]
      refine ⟨by omega, ?_⟩
      simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul (hpy hp) hprod

private theorem two_le_charge {n z y k : ℕ} (hr : n.IsRough (z - 1)) (hy : 2 ≤ y)
    (hn : n ≤ y ^ k) (hk : k < n.primeFactorsList.length) :
    2 ≤ ∑ q ∈ primeWindow z y, n.factorization q := by
  let P := primeWindow z y
  let l := n.primeFactorsList
  let r := l.countP (fun q => q ∈ P)
  let s := l.countP (fun q => q ∉ P)
  have hsum : (∑ q ∈ P, n.factorization q) = r := by
    simpa only [Nat.primeFactorsList_count_eq] using window_count P n.primeFactorsList
  obtain ⟨hlen, hprod⟩ : r + s = l.length ∧ 2 ^ r * y ^ s ≤ n := by
    rw [← Nat.prod_primeFactorsList hr.ne_zero]
    apply split_product P y l
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactorsList hq
    refine ⟨hprime.two_le, fun hnot => ?_⟩
    have hz := hr.lt_of_prime_dvd hprime (Nat.dvd_of_mem_primeFactorsList hq)
    by_contra! hlt
    exact hnot (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hlt⟩, hprime⟩)
  change k < l.length at hk
  change 2 ≤ ∑ q ∈ P, n.factorization q
  rw [hsum]
  by_contra! h
  rcases (by omega : r = 0 ∨ r = 1) with h₀ | h₁
  · simp only [h₀, pow_zero, one_mul] at hprod
    exact (Nat.pow_lt_pow_right (by omega : 1 < y) (by omega : k < s)).not_ge (hprod.trans hn)
  · simp only [h₁, pow_one] at hprod
    have hpow := Nat.pow_le_pow_right (by omega : 0 < y) (by omega : k ≤ s)
    have hpos : 0 < y ^ s := pow_pos (by omega) _
    omega

/-- **Kuhn's weighted sieve.** For an indexed finite family of natural numbers bounded by
`y ^ k`, where `2 ≤ y`, the sum of the weights over its positive members with no prime factor
below `z` is at most the number of its positive members with at most `k` prime factors, counted
with multiplicity. Repeated family values are counted once for each index.

Source: [A. W. Dudek and D. R. Johnston, *Almost primes between all squares*
(§3, (3.3)–(3.4))][dudek2025almost]. -/
public theorem sum_weight_le_card {ι : Type*} (A : Finset ι) (a : ι → ℕ) {z y k : ℕ}
    (hy : 2 ≤ y) (hA : ∀ i ∈ A, a i ≤ y ^ k) :
    ∑ i ∈ A.filter (fun i => (a i).IsRough (z - 1)), weight z y (a i) ≤
      ((A.filter fun i => 0 < a i ∧ (a i).primeFactorsList.length ≤ k).card : ℝ) := by
  classical
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ i ∈ A, (if 0 < a i ∧ (a i).primeFactorsList.length ≤ k then 1 else 0 : ℝ) := by
      apply sum_le_sum
      intro i hi
      by_cases hr : (a i).IsRough (z - 1)
      · rw [ite_eq_left hr]
        by_cases h : (a i).primeFactorsList.length ≤ k
        · rw [ite_eq_left ⟨hr.pos, h⟩, weight]
          exact sub_le_self _ (by positivity)
        · rw [ite_eq_right (fun hc => h hc.2), weight]
          have hc : (2 : ℝ) ≤ (∑ q ∈ primeWindow z y, (a i).factorization q : ℕ) := by
            exact_mod_cast two_le_charge hr hy (hA i hi) (by omega)
          linarith
      · rw [ite_eq_right hr]
        split <;> norm_num
    _ = _ := by simp

/-- **Prime exponent excess.** Sum $\max(v_q(a_i)-1,0)$ over all indices $i$ in the family
and primes $z\le q<y$, where $v_q$ is the multiplicity of $q$ (zero at $a_i=0$).
An exact prime cube in the window contributes two. -/
@[expose] public def squareExcess {ι : Type*} (B : Finset ι) (a : ι → ℕ) (z y : ℕ) : ℕ :=
  ∑ q ∈ primeWindow z y, ∑ i ∈ B, ((a i).factorization q - 1)

private theorem sum_factorization_eq {ι : Type*} (B : Finset ι) (a : ι → ℕ) (z y : ℕ)
    (hB : ∀ i ∈ B, a i ≠ 0) :
    (∑ i ∈ B, ∑ q ∈ primeWindow z y, (a i).factorization q) =
      (∑ q ∈ primeWindow z y, (B.filter fun i => q ∣ a i).card) + squareExcess B a z y := by
  rw [sum_comm, squareExcess, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hp : q.Prime := (mem_filter.mp hq).2
  rw [card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases hd : q ∣ a i
  · have := hp.factorization_pos_of_dvd (hB i hi) hd
    rw [ite_eq_left hd]
    omega
  · simp [hd, Nat.factorization_eq_zero_of_not_dvd hd]

/-- **Exact divisor expansion of the weighted sum.** On a finite family `B` of positive integers,
subtract from its cardinality half the sum of its counts of multiples of each prime in `[z,y)`,
and half the total excess of their exponents above one. This equals the sum of the weights on `B`.
In the sieve one takes `B` to be the sifted family.

Source: [A. W. Dudek and D. R. Johnston, *Almost primes between all squares*
(§3, (3.7) and the subsequent decomposition)][dudek2025almost]. -/
public theorem sum_weight_eq {ι : Type*} (B : Finset ι) (a : ι → ℕ) (z y : ℕ)
    (hB : ∀ i ∈ B, a i ≠ 0) :
    ∑ i ∈ B, weight z y (a i) = B.card -
      ((∑ q ∈ primeWindow z y, (B.filter fun i => q ∣ a i).card) + squareExcess B a z y : ℕ) /
        (2 : ℝ) := by
  simp only [weight, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div,
    ← Nat.cast_sum, ← sum_factorization_eq B a z y hB]

/-- **Prime-square bound for the repeated-divisor correction.** If every member of a finite
positive family is at most $z^m$, each prime $q$ in $[z,y)$ has at most $m-1$ repeated occurrences
per member divisible by $q^2$, and none on other members. Thus the total excess is at most
$m-1$ times the sum, over those primes, of the numbers of members divisible by $q^2$.
Use $0$ for the multiplier when $m=0$. -/
public theorem squareExcess_le {ι : Type*} (B : Finset ι) (a : ι → ℕ) {z y m : ℕ}
    (hB : ∀ i ∈ B, a i ≠ 0 ∧ a i ≤ z ^ m) :
    squareExcess B a z y ≤
      (m - 1) * ∑ q ∈ primeWindow z y, (B.filter fun i => q ^ 2 ∣ a i).card := by
  rw [squareExcess, mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hqzy, hp⟩ := mem_filter.mp hq
  have hzq := (mem_Ico.mp hqzy).1
  rw [card_filter, mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hn, hb⟩ := hB i hi
  have he := Nat.factorization_le_of_le_pow (hb.trans (Nat.pow_le_pow_left hzq m))
  by_cases hd : q ^ 2 ∣ a i
  · simpa only [ite_eq_left hd, mul_one] using Nat.sub_le_sub_right he 1
  · have := mt (hp.pow_dvd_iff_le_factorization hn).mpr hd
    simp only [ite_eq_right hd, mul_zero]
    omega

/-- **Kuhn's sieve with a prime-square error.** For a finite indexed family below both power
bounds `y ^ k` and `z ^ m`, count first divisors on the sifted family `B`, but bound the error
by multiples of prime squares on all of `A`. No distribution estimate is built into this
inequality. The cutoff `y ≥ 2` is excluded from the prime window even when it is prime.

Source: [A. W. Dudek and D. R. Johnston, *Almost primes between all squares*
(§3, Lemma 3.1, proof after (3.7))][dudek2025almost]. -/
public theorem card_lower_bound {ι : Type*} (A : Finset ι) (a : ι → ℕ) {z y k m : ℕ}
    (hy : 2 ≤ y) (hA : ∀ i ∈ A, a i ≤ y ^ k ∧ a i ≤ z ^ m) :
    let B := A.filter fun i => (a i).IsRough (z - 1)
    (B.card : ℝ) - ((∑ q ∈ primeWindow z y, (B.filter fun i => q ∣ a i).card) +
      (m - 1) * ∑ q ∈ primeWindow z y, (A.filter fun i => q ^ 2 ∣ a i).card : ℕ) / 2 ≤
      (A.filter fun i => 0 < a i ∧ (a i).primeFactorsList.length ≤ k).card := by
  intro B
  have hB (i) (hi : i ∈ B) := (mem_filter.mp hi).2.ne_zero
  have hw := sum_weight_le_card A a hy (fun i hi => (hA i hi).1) (z := z)
  rw [sum_weight_eq B a z y hB] at hw
  refine le_trans ?_ hw
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  norm_cast
  apply Nat.add_le_add_left
  refine (squareExcess_le B a (fun i hi => ⟨hB i hi, (hA i (mem_filter.mp hi).1).2⟩)).trans ?_
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro q _
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩

/-- The integer cutoffs given by natural ceilings select exactly the primes in the real
half-open interval, including an integral lower endpoint and excluding an integral upper one. -/
public theorem mem_primeWindow_ceil {q : ℕ} {z y : ℝ} :
    q ∈ primeWindow ⌈z⌉₊ ⌈y⌉₊ ↔ z ≤ q ∧ (q : ℝ) < y ∧ q.Prime := by
  simp [primeWindow, Nat.ceil_le, Nat.lt_ceil, and_assoc]

/-- **Kuhn's sieve with real cutoffs.** Suppose `1 ≤ z`, `2 ≤ y`, `0 < u`, and every family
member is at most both `y ^ k` and `z ^ u`. If `M` bounds the sum of the counts of multiples of
`q²` over primes `z ≤ q < y`, then the lower bound is the sifted cardinality minus half the
first-divisor count on the sifted family and minus `u * M / 2`. In particular any upper bound
of the form (3.5) is multiplied *in its entirety* by `u / 2` in the error. This finite version
follows the proof of Lemma 3.1, not the last coefficient printed in (3.6); it gives no analytic
estimate for `M` or for a sifted count.

Source: [A. W. Dudek and D. R. Johnston, *Almost primes between all squares*
(§3, (3.4)–(3.7), proof of Lemma 3.1)][dudek2025almost]. -/
public theorem card_lower_bound_of_square_budget {ι : Type*} (A : Finset ι) (a : ι → ℕ)
    {z y u M : ℝ} {k : ℕ} (hz : 1 ≤ z) (hy : 2 ≤ y) (hu : 0 < u)
    (hA : ∀ i ∈ A, (a i : ℝ) ≤ y ^ k ∧ (a i : ℝ) ≤ z ^ u)
    (hM : (∑ q ∈ primeWindow ⌈z⌉₊ ⌈y⌉₊, (A.filter fun i => q ^ 2 ∣ a i).card : ℕ) ≤ M) :
    let B := A.filter fun i => (a i).IsRough (⌈z⌉₊ - 1)
    (B.card : ℝ) - (∑ q ∈ primeWindow ⌈z⌉₊ ⌈y⌉₊, (B.filter fun i => q ∣ a i).card : ℕ) / 2 -
      u * M / 2 ≤ (A.filter fun i => 0 < a i ∧ (a i).primeFactorsList.length ≤ k).card := by
  have hy' : 2 ≤ ⌈y⌉₊ := by exact_mod_cast hy.trans (Nat.le_ceil y)
  have hI (i) (hi : i ∈ A) : a i ≤ ⌈y⌉₊ ^ k ∧ a i ≤ ⌈z⌉₊ ^ ⌈u⌉₊ := by
    obtain ⟨h₁, h₂⟩ := hA i hi
    constructor
    · exact_mod_cast h₁.trans (pow_le_pow_left₀ (by linarith : 0 ≤ y) (Nat.le_ceil y) k)
    · have h := h₂.trans (Real.rpow_le_rpow_of_exponent_le hz (Nat.le_ceil u))
      rw [Real.rpow_natCast] at h
      exact_mod_cast h.trans (pow_le_pow_left₀ (by linarith : 0 ≤ z) (Nat.le_ceil z) ⌈u⌉₊)
  have hc : ((⌈u⌉₊ - 1 : ℕ) : ℝ) ≤ u := by
    rw [Nat.cast_sub (Nat.ceil_pos.mpr hu), Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hu.le]
  have he := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg
    (∑ q ∈ primeWindow ⌈z⌉₊ ⌈y⌉₊, (A.filter fun i => q ^ 2 ∣ a i).card))).trans
    (mul_le_mul_of_nonneg_left hM hu.le)
  intro B
  have h := card_lower_bound A a hy' hI
  change (B.card : ℝ) - _ / 2 ≤ _ at h
  push_cast only [Nat.cast_add, Nat.cast_mul] at h
  linarith

end MetaMathlibExt.KuhnSieve
