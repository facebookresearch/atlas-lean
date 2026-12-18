/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Rat.Defs
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryDivisor
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryDivisorParity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryFortyOne
import MathlibExt.NumberTheory.ArithmeticFunction.UnitaryConvolution
import MathlibExt.NumberTheory.BangZsigmondy
import MathlibExt.NumberTheory.PrimitivePrimeDivisorPowAddOne
import MathlibExt.NumberTheory.PrimitivePrimeDivisorPowSubOne

/-!
# Biunitary divisor sums and biunitary triperfect numbers

## Main statements

* `sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le`: for a prime `p` and natural numbers
  `m ≥ 1` and `e ≥ 2 * m - 1`, the normalized sum `σ**(p ^ e) / p ^ e` is at least
  `σ**(p ^ (2 * m)) / p ^ (2 * m)`, and, if `e ≠ 2 * m`, at least
  `∑ i ∈ range (m + 1), 1 / p ^ i`. Reindexing `σ**(p ^ e)` by the distance below the highest
  exponent writes the normalized sum as a geometric progression with at most the middle term
  omitted.
* `factorization_two_ne_six_of_biunitaryTriperfect`: a positive integer `N` with `σ**(N) = 3N`
  and `3 ≤ N.factorization 3` does not have `N.factorization 2 = 6` (Lemma 11). Since
  `σ**(2 ^ 6) = 7 * 17`, both `7` and `17` divide `N`, and lower bounds for the normalized sums
  `σ**(p ^ e) / p ^ e` at the primes `2, 3, 5, 7, 13, 17` then push `σ**(N) / N` above `3`.
* `two_pow_card_primeFactors_dvd_sigmaBiunitary_of_odd`: for every odd natural number `n`,
  `2 ^ ω(n)` divides `σ**(n)`, where `ω(n)` is the number of distinct prime factors of `n`. The
  biunitary divisor sum is multiplicative, and its value at an odd prime power is even.
* `four_le_factorization_two_of_biunitaryTriperfect`: a positive integer `N` with `σ**(N) = 3N`
  and `3 ≤ N.factorization 3` satisfies `4 ≤ N.factorization 2`.
* `not_seven_le_and_factorization_three_eq_three`: a positive integer `N` with `σ**(N) = 3N`
  and `3 ≤ N.factorization 3` does not have both `7 ≤ N.factorization 2` and
  `N.factorization 3 = 3` (Lemma 12).
* `not_seven_le_and_factorization_three_eq_four`: a positive integer `N` with `σ**(N) = 3N`
  and `3 ≤ N.factorization 3` does not have both `7 ≤ N.factorization 2` and
  `N.factorization 3 = 4` (Lemma 13). Since `σ**(3 ^ 4) = 2 ^ 4 * 7`, lower bounds for the
  normalized sums force `7`, `5` and `13`, in turn, to occur exactly squared, and then `5 ^ 3`
  divides `σ**(7 ^ 2) * σ**(13 ^ 2)`, hence `N`.
* `eq_2160_of_factorization_two_eq_four`: a positive integer `N` with `σ**(N) = 3N`, exact
  exponent four at two and exponent three or four at three equals `2160` (Lemma 14). After
  removing the factor `2 ^ 4`, the multiplicativity of `σ**` and the parity of `σ**` at odd
  prime powers leave only `N = 2 ^ 4 * 3 ^ 3 * 5`.

* `sigmaBiunitary_three_pow_cases`: for $f \ge 5$, $\eta \le 1$ and $f + 1 + \eta = 2t$,
  Lemma 6 classifies the prime factors supplied by the factorization of $\sigma^{**}(3^f)$.

Here `σ**` is the biunitary divisor sum.

## References

* Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
  Journal of Integer Sequences 28 (2025), Article 25.4.5, pp. 1–15, Lemmas 2, 3, 6 (pp. 4–5),
  9, 11, 13 (p. 9) and 14. The proof of Lemma 6 uses Equation (2) and Lemma 4.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Yamada/yamada13.pdf
* Charles R. Wall, *Bi-unitary perfect numbers*, Proceedings of the American Mathematical
  Society 33 (1972), 39–42, for coprime multiplicativity and the prime-power formula recalled in
  Yamada’s Section 2.
* The exponent-three exclusion follows Yamada, Lemma 12 (pp. 8–9), Equations (10)–(12).
* The two-prime result for powers of 13 follows Yamada, Lemma 8 (IV) (p. 6), and uses
  Equation (2) and the primitive plus divisors of Lemma 5.
* A. S. Bang, *Taltheoretiske Undersøgelser*, Tidsskrift for Mathematik, 5th series,
  4 (1886), 70–80 and 130–137, for the primitive divisor theorem in Yamada’s Lemma 4.
  Yamada also credits K. Zsigmondy, *Zur Theorie der Potenzreste*, Monatshefte für Mathematik
  und Physik 3 (1892), 265–284; L. E. Dickson, *On the Cyclotomic Function*, American
  Mathematical Monthly 12 (1905), 86–89; and H.-J. Kanold, *Sätze über
  Kreisteilungspolynome und ihre Anwendungen auf einige zahlentheoretische Probleme, I*,
  Journal für die reine und angewandte Mathematik 187 (1950), 169–182. See also Harold N.
  Shapiro, *Introduction to the Theory of Numbers*, John Wiley and Sons (1983), Theorem 6.4A.1.
* The exponent-five exclusion follows Yamada, Lemma 10 (pp. 7–8), Equations (4)–(5).
-/

namespace MetaMathlibExt

open Finset

namespace sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le

-- A prime power divisor is biunitary exactly off the middle exponent.
private theorem biunitary_pow_iff {p g i : ℕ} (hp : p.Prime) (hg : 0 < g) (hi : i ≤ g) :
    gcdUnitary (p ^ i) (p ^ g / p ^ i) = 1 ↔ 2 * i ≠ g := by
  rw [Nat.pow_div hi hp.pos]
  constructor
  · intro h hmid
    have he : g - i = i := by omega
    have hmem : p ^ i ∈ (p ^ i).unitaryDivisors := by simp [Nat.unitaryDivisors_prime_pow hp]
    rw [he] at h
    have hle := le_gcdUnitary hmem hmem
    rw [h] at hle
    exact (Nat.one_lt_pow (by omega : i ≠ 0) hp.one_lt).not_ge hle
  · intro hmid
    obtain ⟨h₁, h₂⟩ := gcdUnitary_mem_unitaryDivisors
      (pow_ne_zero i hp.ne_zero) (pow_ne_zero (g - i) hp.ne_zero)
    simp only [Nat.unitaryDivisors_prime_pow hp, mem_insert, mem_singleton] at h₁ h₂
    rcases h₁ with h | h
    · exact h
    rcases h₂ with h' | h'
    · exact h'
    have he := Nat.pow_right_injective hp.two_le (h.symm.trans h')
    omega

-- Every power up to the given exponent occurs except the middle one.
private theorem sigmaBiunitary_prime_pow_eq_sum {p g : ℕ} (hp : p.Prime) (hg : 0 < g) :
    sigmaBiunitary (p ^ g) = ∑ i ∈ range (g + 1), if 2 * i = g then 0 else p ^ i := by
  rw [sigmaBiunitary, biunitaryDivisors, sum_filter, Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro i hi
  simp [biunitary_pow_iff hp hg (Nat.le_of_lt_succ (mem_range.mp hi)), ite_not]

-- Reindex by the distance below the highest exponent; the normalized term is `1 / p ^ i`.
private theorem normalized {p g : ℕ} (hp : p.Prime) (hg : 0 < g) :
    (sigmaBiunitary (p ^ g) : ℚ) / (p : ℚ) ^ g =
      ∑ i ∈ range (g + 1), (if 2 * (g - i) = g then 0 else 1 / (p : ℚ) ^ i) := by
  have hne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [sigmaBiunitary_prime_pow_eq_sum hp hg, Nat.cast_sum, sum_div, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hie : i ≤ g := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.cast_ite, Nat.cast_zero, Nat.cast_pow]
  by_cases h : 2 * (g - i) = g
  · simp only [h, ite_true, zero_div]
  · simp only [h, ite_false]
    apply (div_eq_div_iff (pow_ne_zero _ hne) (pow_ne_zero _ hne)).2
    rw [← pow_add, Nat.sub_add_cancel hie, one_mul]

-- Partial geometric sums over unomitted indices bound the normalized sum.
private theorem partial_le {p g : ℕ} (hp : p.Prime) (hg : 0 < g) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i ≤ g ∧ 2 * (g - i) ≠ g) :
    ∑ i ∈ s, 1 / (p : ℚ) ^ i ≤ (sigmaBiunitary (p ^ g) : ℚ) / (p : ℚ) ^ g := by
  rw [normalized hp hg]
  calc ∑ i ∈ s, 1 / (p : ℚ) ^ i
      = ∑ i ∈ s, (if 2 * (g - i) = g then (0 : ℚ) else 1 / (p : ℚ) ^ i) :=
        sum_congr rfl fun i hi => by simp [(hs i hi).2]
    _ ≤ ∑ i ∈ range (g + 1), (if 2 * (g - i) = g then (0 : ℚ) else 1 / (p : ℚ) ^ i) :=
        sum_le_sum_of_subset_of_nonneg
          (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hs i hi).1))
          (fun i _ _ => by split <;> positivity)

-- At odd exponents no term is omitted.
private theorem normalized_of_odd {p g : ℕ} (hp : p.Prime) (hg : 0 < g) (hodd : Odd g) :
    (sigmaBiunitary (p ^ g) : ℚ) / (p : ℚ) ^ g =
      ∑ i ∈ range (g + 1), 1 / (p : ℚ) ^ i := by
  rw [normalized hp hg]
  refine sum_congr rfl fun i _ => ?_
  have h : 2 * (g - i) ≠ g := by
    intro hcon
    have heven : Even g := ⟨g - i, by omega⟩
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  simp only [h, ite_false]

-- At even exponents exactly the middle term is omitted.
private theorem normalized_of_even {p g k : ℕ} (hp : p.Prime) (hg : g = 2 * k)
    (hk : 0 < k) :
    (sigmaBiunitary (p ^ g) : ℚ) / (p : ℚ) ^ g =
      (∑ i ∈ range (g + 1), 1 / (p : ℚ) ^ i) - 1 / (p : ℚ) ^ k := by
  have hgpos : 0 < g := by omega
  have hmem : k ∈ range (g + 1) := mem_range.mpr (by omega)
  have hsplit : ∀ i ∈ range (g + 1),
      (if 2 * (g - i) = g then (0 : ℚ) else 1 / (p : ℚ) ^ i) =
        1 / (p : ℚ) ^ i - (if i = k then 1 / (p : ℚ) ^ i else 0) := by
    intro i hi
    have hie : i ≤ g := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases hik : i = k
    · have hkk : 2 * (g - k) = g := by omega
      simp [hkk, hik]
    · have hkk : 2 * (g - i) ≠ g := by omega
      simp [hkk, hik]
  rw [normalized hp hgpos]
  calc ∑ i ∈ range (g + 1), (if 2 * (g - i) = g then (0 : ℚ) else 1 / (p : ℚ) ^ i)
      = ∑ i ∈ range (g + 1), (1 / (p : ℚ) ^ i - (if i = k then 1 / (p : ℚ) ^ i else 0)) :=
        sum_congr rfl hsplit
    _ = (∑ i ∈ range (g + 1), 1 / (p : ℚ) ^ i) -
          ∑ i ∈ range (g + 1), (if i = k then 1 / (p : ℚ) ^ i else 0) :=
        sum_sub_distrib _ _
    _ = (∑ i ∈ range (g + 1), 1 / (p : ℚ) ^ i) - 1 / (p : ℚ) ^ k := by
        simp [sum_ite_eq', hmem]

end sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le

open sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le

/-- **Comparison bounds for the biunitary divisor sum of a prime power.** Let $p$ be a prime and
let $m \ge 1$ and $e \ge 2m - 1$ be natural numbers, and write $\sigma^{**}$ for the biunitary
divisor sum. Then, in $\mathbb{Q}$,
$\sigma^{**}(p^e)/p^e \ge \sigma^{**}(p^{2m})/p^{2m}$, and if moreover $e \ne 2m$, then
$\sigma^{**}(p^e)/p^e \ge \sum_{i=0}^{m} 1/p^i$.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 3 (`jis-2025-25.4.5-lem-3`). -/
public theorem sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le (p m e : ℕ)
    (hp : p.Prime) (hm : 0 < m) (he : 2 * m - 1 ≤ e) :
    ((sigmaBiunitary (p ^ (2 * m)) : ℚ) / (p : ℚ) ^ (2 * m) ≤
        (sigmaBiunitary (p ^ e) : ℚ) / (p : ℚ) ^ e) ∧
      (e ≠ 2 * m → ∑ i ∈ Finset.range (m + 1), 1 / (p : ℚ) ^ i ≤
        (sigmaBiunitary (p ^ e) : ℚ) / (p : ℚ) ^ e) := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hepos : 0 < e := by omega
  have hmain : (sigmaBiunitary (p ^ (2 * m)) : ℚ) / (p : ℚ) ^ (2 * m) =
      (∑ i ∈ range (2 * m + 1), 1 / (p : ℚ) ^ i) - 1 / (p : ℚ) ^ m :=
    normalized_of_even hp rfl hm
  constructor
  · by_cases hcase : e = 2 * m
    · subst hcase
      exact le_rfl
    · rcases Nat.even_or_odd e with hev | hodd
      · obtain ⟨k, hk⟩ := hev
        have hkpos : 0 < k := by omega
        have hke : e = 2 * k := by omega
        have heven : (sigmaBiunitary (p ^ e) : ℚ) / (p : ℚ) ^ e =
            (∑ i ∈ range (e + 1), 1 / (p : ℚ) ^ i) - 1 / (p : ℚ) ^ k :=
          normalized_of_even hp hke hkpos
        have hsub : range (2 * m + 1) ⊆ range (e + 1) := by
          intro x hx
          simp only [mem_range] at hx ⊢
          omega
        have hfull : ∑ i ∈ range (2 * m + 1), 1 / (p : ℚ) ^ i ≤
            ∑ i ∈ range (e + 1), 1 / (p : ℚ) ^ i :=
          sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
        have hpm : (0 : ℚ) < (p : ℚ) ^ m := by exact_mod_cast pow_pos hp.pos _
        have hle : (p : ℚ) ^ m ≤ (p : ℚ) ^ k := pow_le_pow_right₀ (by linarith) (by omega)
        have hpow : 1 / (p : ℚ) ^ k ≤ 1 / (p : ℚ) ^ m :=
          one_div_le_one_div_of_le hpm hle
        rw [hmain, heven]
        linarith
      · have hoddeq : (sigmaBiunitary (p ^ e) : ℚ) / (p : ℚ) ^ e =
            ∑ i ∈ range (e + 1), 1 / (p : ℚ) ^ i :=
          normalized_of_odd hp hepos hodd
        by_cases hle : 2 * m ≤ e
        · have hsub : range (2 * m + 1) ⊆ range (e + 1) := by
            intro x hx
            simp only [mem_range] at hx ⊢
            omega
          have hfull : ∑ i ∈ range (2 * m + 1), 1 / (p : ℚ) ^ i ≤
              ∑ i ∈ range (e + 1), 1 / (p : ℚ) ^ i :=
            sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
          have hnonneg : (0 : ℚ) ≤ 1 / (p : ℚ) ^ m := by positivity
          rw [hmain, hoddeq]
          linarith
        · have heq1 : e + 1 = 2 * m := by omega
          have hpm : (0 : ℚ) < (p : ℚ) ^ m := by exact_mod_cast pow_pos hp.pos _
          have hle2 : (p : ℚ) ^ m ≤ (p : ℚ) ^ (2 * m) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have hpow : 1 / (p : ℚ) ^ (2 * m) ≤ 1 / (p : ℚ) ^ m :=
            one_div_le_one_div_of_le hpm hle2
          rw [hmain, hoddeq, heq1, sum_range_succ]
          linarith
  · intro hne
    refine partial_le hp hepos _ fun i hi => ?_
    have hi' : i < m + 1 := mem_range.mp hi
    refine ⟨by omega, by intro hcon; omega⟩

private theorem ne_zero_of_dvd_ne_zero {d m : ℕ} (hd : d ∣ m) (hm : m ≠ 0) : d ≠ 0 := by
  rintro rfl
  obtain ⟨k, hk⟩ := hd
  exact hm (by simpa using hk)

private theorem div_ne_zero_of_dvd {d m : ℕ} (hd : d ∣ m) (hm : m ≠ 0) : m / d ≠ 0 := by
  intro h
  apply hm
  rw [← Nat.div_mul_cancel hd, h, zero_mul]

private theorem gcd_mul_gcd_eq_of_dvd_mul {d m n : ℕ} (hmn : m.Coprime n)
    (hd : d ∣ m * n) : d.gcd m * d.gcd n = d := by
  rw [← Nat.Coprime.gcd_mul d hmn, Nat.gcd_eq_left hd]

private theorem gcdUnitary_eq_one_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gcdUnitary a b = 1 ↔ ∀ u ∈ a.unitaryDivisors ∩ b.unitaryDivisors, u = 1 := by
  constructor
  · intro h u hu
    obtain ⟨hua, hub⟩ := mem_inter.mp hu
    have hle := le_gcdUnitary hua hub
    rw [h] at hle
    have hu0 : u ≠ 0 :=
      ne_zero_of_dvd_ne_zero (Nat.dvd_of_mem_unitaryDivisors hua) ha
    omega
  · intro h
    have h1mem : 1 ∈ a.unitaryDivisors ∩ b.unitaryDivisors :=
      mem_inter.mpr ⟨by simp [ha], by simp [hb]⟩
    simp only [gcdUnitary]
    apply le_antisymm
    · apply Finset.sup_le
      intro u hu
      rw [h u hu]
      exact le_refl 1
    · simpa using Finset.le_sup (f := id) h1mem

private theorem mul_mem_inter_unitaryDivisors {d1 e1 d2 e2 u1 u2 : ℕ}
    (h12d : d1.Coprime d2) (h12e : e1.Coprime e2)
    (h1 : u1 ∈ d1.unitaryDivisors ∩ e1.unitaryDivisors)
    (h2 : u2 ∈ d2.unitaryDivisors ∩ e2.unitaryDivisors) :
    u1 * u2 ∈ (d1 * d2).unitaryDivisors ∩ (e1 * e2).unitaryDivisors := by
  rw [mem_inter] at h1 h2 ⊢
  exact ⟨Nat.mul_mem_unitaryDivisors_mul h12d h1.1 h2.1,
    Nat.mul_mem_unitaryDivisors_mul h12e h1.2 h2.2⟩

private theorem gcd_mem_inter_unitaryDivisors {m n d1 d2 e1 e2 u : ℕ} (hmn : m.Coprime n)
    (hm : m ≠ 0) (hn : n ≠ 0)
    (hd1 : d1 ∣ m) (hd2 : d2 ∣ n) (he1 : e1 ∣ m) (he2 : e2 ∣ n)
    (hu : u ∈ (d1 * d2).unitaryDivisors ∩ (e1 * e2).unitaryDivisors) :
    u.gcd m ∈ d1.unitaryDivisors ∩ e1.unitaryDivisors ∧
      u.gcd n ∈ d2.unitaryDivisors ∩ e2.unitaryDivisors ∧ u.gcd m * u.gcd n = u := by
  obtain ⟨hud, hue⟩ := mem_inter.mp hu
  have huDdvd : u ∣ d1 * d2 := Nat.dvd_of_mem_unitaryDivisors hud
  have huEdvd : u ∣ e1 * e2 := Nat.dvd_of_mem_unitaryDivisors hue
  have huDcop : u.Coprime ((d1 * d2) / u) := Nat.coprime_div_of_mem_unitaryDivisors hud
  have huEcop : u.Coprime ((e1 * e2) / u) := Nat.coprime_div_of_mem_unitaryDivisors hue
  have hu1m : u.gcd m ∣ m := Nat.gcd_dvd_right u m
  have hu2n : u.gcd n ∣ n := Nat.gcd_dvd_right u n
  have hu1u : u.gcd m ∣ u := Nat.gcd_dvd_left u m
  have hu2u : u.gcd n ∣ u := Nat.gcd_dvd_left u n
  have hc1d2 : (u.gcd m).Coprime d2 := (hmn.coprime_dvd_left hu1m).coprime_dvd_right hd2
  have hc1e2 : (u.gcd m).Coprime e2 := (hmn.coprime_dvd_left hu1m).coprime_dvd_right he2
  have hc2d1 : (u.gcd n).Coprime d1 :=
    (hmn.symm.coprime_dvd_left hu2n).coprime_dvd_right hd1
  have hc2e1 : (u.gcd n).Coprime e1 :=
    (hmn.symm.coprime_dvd_left hu2n).coprime_dvd_right he1
  have hu1d1 : u.gcd m ∣ d1 := hc1d2.dvd_of_dvd_mul_right (hu1u.trans huDdvd)
  have hu2d2 : u.gcd n ∣ d2 := hc2d1.dvd_of_dvd_mul_left (hu2u.trans huDdvd)
  have hu1e1 : u.gcd m ∣ e1 := hc1e2.dvd_of_dvd_mul_right (hu1u.trans huEdvd)
  have hu2e2 : u.gcd n ∣ e2 := hc2e1.dvd_of_dvd_mul_left (hu2u.trans huEdvd)
  have humn : u ∣ m * n := huDdvd.trans (Nat.mul_dvd_mul hd1 hd2)
  have hsplit : u.gcd m * u.gcd n = u := gcd_mul_gcd_eq_of_dvd_mul hmn humn
  have hqd : (d1 * d2) / u = d1 / u.gcd m * (d2 / u.gcd n) := by
    conv_lhs => rw [← hsplit]
    exact (Nat.div_mul_div_comm hu1d1 hu2d2).symm
  have hqe : (e1 * e2) / u = e1 / u.gcd m * (e2 / u.gcd n) := by
    conv_lhs => rw [← hsplit]
    exact (Nat.div_mul_div_comm hu1e1 hu2e2).symm
  rw [hqd] at huDcop
  rw [hqe] at huEcop
  have hc1d : (u.gcd m).Coprime (d1 / u.gcd m) :=
    (huDcop.coprime_dvd_left hu1u).coprime_dvd_right (Nat.dvd_mul_right _ _)
  have hc2d : (u.gcd n).Coprime (d2 / u.gcd n) :=
    (huDcop.coprime_dvd_left hu2u).coprime_dvd_right (Nat.dvd_mul_left _ _)
  have hc1e : (u.gcd m).Coprime (e1 / u.gcd m) :=
    (huEcop.coprime_dvd_left hu1u).coprime_dvd_right (Nat.dvd_mul_right _ _)
  have hc2e : (u.gcd n).Coprime (e2 / u.gcd n) :=
    (huEcop.coprime_dvd_left hu2u).coprime_dvd_right (Nat.dvd_mul_left _ _)
  have hd10 : d1 ≠ 0 := ne_zero_of_dvd_ne_zero hd1 hm
  have hd20 : d2 ≠ 0 := ne_zero_of_dvd_ne_zero hd2 hn
  have he10 : e1 ≠ 0 := ne_zero_of_dvd_ne_zero he1 hm
  have he20 : e2 ≠ 0 := ne_zero_of_dvd_ne_zero he2 hn
  refine ⟨mem_inter.mpr ⟨?_, ?_⟩, mem_inter.mpr ⟨?_, ?_⟩, hsplit⟩
  · exact Nat.mem_unitaryDivisors.mpr ⟨hu1d1, hd10, hc1d⟩
  · exact Nat.mem_unitaryDivisors.mpr ⟨hu1e1, he10, hc1e⟩
  · exact Nat.mem_unitaryDivisors.mpr ⟨hu2d2, hd20, hc2d⟩
  · exact Nat.mem_unitaryDivisors.mpr ⟨hu2e2, he20, hc2e⟩

private theorem gcd_mem_biunitaryDivisors_of_mem_mul_left {m n d : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) (hd : d ∈ biunitaryDivisors (m * n)) :
    d.gcd m ∈ biunitaryDivisors m := by
  obtain ⟨hdvd, hmn0, hunit⟩ := mem_biunitaryDivisors.mp hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hdvd hmn0
  have hd1 : d.gcd m ∣ m := Nat.gcd_dvd_right d m
  have hd2 : d.gcd n ∣ n := Nat.gcd_dvd_right d n
  have hd10 : d.gcd m ≠ 0 := ne_zero_of_dvd_ne_zero hd1 hm
  have hd20 : d.gcd n ≠ 0 := ne_zero_of_dvd_ne_zero hd2 hn
  have he10 : m / d.gcd m ≠ 0 := div_ne_zero_of_dvd hd1 hm
  have he20 : n / d.gcd n ≠ 0 := div_ne_zero_of_dvd hd2 hn
  have hsplit : d.gcd m * d.gcd n = d := gcd_mul_gcd_eq_of_dvd_mul hmn hdvd
  have hqsplit : m / d.gcd m * (n / d.gcd n) = m * n / d := by
    rw [Nat.div_mul_div_comm hd1 hd2, hsplit]
  have hquot0 : m * n / d ≠ 0 := div_ne_zero_of_dvd hdvd hmn0
  refine mem_biunitaryDivisors.mpr ⟨hd1, hm, ?_⟩
  rw [gcdUnitary_eq_one_iff hd10 he10]
  intro u1 hu1
  have h1mem : (1 : ℕ) ∈ (d.gcd n).unitaryDivisors ∩ (n / d.gcd n).unitaryDivisors :=
    mem_inter.mpr ⟨by simp [hd20], by simp [he20]⟩
  have hprod := mul_mem_inter_unitaryDivisors
    ((hmn.coprime_dvd_left hd1).coprime_dvd_right hd2)
    ((hmn.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)).coprime_dvd_right
      (Nat.div_dvd_of_dvd hd2))
    hu1 h1mem
  rw [hsplit, hqsplit, mul_one] at hprod
  exact (gcdUnitary_eq_one_iff hd0 hquot0).mp hunit _ hprod

private theorem gcd_mem_biunitaryDivisors_of_mem_mul_right {m n d : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) (hd : d ∈ biunitaryDivisors (m * n)) :
    d.gcd n ∈ biunitaryDivisors n := by
  rw [mul_comm m n] at hd
  exact gcd_mem_biunitaryDivisors_of_mem_mul_left hn hm hmn.symm hd

private theorem mul_mem_biunitaryDivisors_mul {m n d1 d2 : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) (h1 : d1 ∈ biunitaryDivisors m) (h2 : d2 ∈ biunitaryDivisors n) :
    d1 * d2 ∈ biunitaryDivisors (m * n) := by
  obtain ⟨hd1, -, hunit1⟩ := mem_biunitaryDivisors.mp h1
  obtain ⟨hd2, -, hunit2⟩ := mem_biunitaryDivisors.mp h2
  have hdvd : d1 * d2 ∣ m * n := Nat.mul_dvd_mul hd1 hd2
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  have hd0 : d1 * d2 ≠ 0 := ne_zero_of_dvd_ne_zero hdvd hmn0
  have hq : m * n / (d1 * d2) = m / d1 * (n / d2) :=
    (Nat.div_mul_div_comm hd1 hd2).symm
  have hquot0 : m * n / (d1 * d2) ≠ 0 := div_ne_zero_of_dvd hdvd hmn0
  have hd10 : d1 ≠ 0 := ne_zero_of_dvd_ne_zero hd1 hm
  have he10 : m / d1 ≠ 0 := div_ne_zero_of_dvd hd1 hm
  have hd20 : d2 ≠ 0 := ne_zero_of_dvd_ne_zero hd2 hn
  have he20 : n / d2 ≠ 0 := div_ne_zero_of_dvd hd2 hn
  refine mem_biunitaryDivisors.mpr ⟨hdvd, hmn0, ?_⟩
  rw [gcdUnitary_eq_one_iff hd0 hquot0, hq]
  intro u hu
  obtain ⟨hu1, hu2, hsplit⟩ := gcd_mem_inter_unitaryDivisors hmn hm hn hd1 hd2
    (Nat.div_dvd_of_dvd hd1) (Nat.div_dvd_of_dvd hd2) hu
  have e1 := (gcdUnitary_eq_one_iff hd10 he10).mp hunit1 _ hu1
  have e2 := (gcdUnitary_eq_one_iff hd20 he20).mp hunit2 _ hu2
  rw [e1, e2, mul_one] at hsplit
  exact hsplit.symm

/-- **Coprime multiplicativity of the biunitary divisor sum.** For coprime natural numbers
$m$ and $n$, the biunitary divisor sum satisfies $\sigma^{**}(mn) =
\sigma^{**}(m)\sigma^{**}(n)$. -/
public theorem sigmaBiunitary_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    sigmaBiunitary (m * n) = sigmaBiunitary m * sigmaBiunitary n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [sigmaBiunitary]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x => x.1 * x.2) (fun d => (d.gcd m, d.gcd n)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    rw [mem_product] at hab
    exact mul_mem_biunitaryDivisors_mul hm hn hmn hab.1 hab.2
  · intro d hd
    rw [mem_product]
    exact ⟨gcd_mem_biunitaryDivisors_of_mem_mul_left hm hn hmn hd,
      gcd_mem_biunitaryDivisors_of_mem_mul_right hm hn hmn hd⟩
  · rintro ⟨a, b⟩ hab
    rw [mem_product] at hab
    have ha : a ∣ m := dvd_of_mem_biunitaryDivisors hab.1
    have hb : b ∣ n := dvd_of_mem_biunitaryDivisors hab.2
    have hbm : b.Coprime m := hmn.symm.coprime_dvd_left hb
    have han : a.Coprime n := hmn.coprime_dvd_left ha
    change ((a * b).gcd m, (a * b).gcd n) = (a, b)
    simp only [Prod.mk.injEq]
    exact ⟨by rw [Nat.Coprime.gcd_mul_right_cancel a hbm, Nat.gcd_eq_left ha],
      by rw [mul_comm a b, Nat.Coprime.gcd_mul_right_cancel b han, Nat.gcd_eq_left hb]⟩
  · intro d hd
    exact gcd_mul_gcd_eq_of_dvd_mul hmn (dvd_of_mem_biunitaryDivisors hd)
  · rintro ⟨a, b⟩ _
    rfl

/-- **Powers of two dividing the biunitary divisor sum of an odd number.** For every odd natural
number $n$, $2^{\omega(n)}$ divides $\sigma^{**}(n)$, where $\omega(n)$ is the number of distinct
prime factors of $n$ and $\sigma^{**}$ is the biunitary divisor sum.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 2 (`jis-2025-25.4.5-lem-2`). -/
public theorem two_pow_card_primeFactors_dvd_sigmaBiunitary_of_odd (n : ℕ)
    (hn : Odd n) : 2 ^ n.primeFactors.card ∣ sigmaBiunitary n := by
  have hn0 : n ≠ 0 := fun h => Nat.not_odd_zero (h ▸ hn)
  have hmul : ∀ x y : ℕ, x.Coprime y →
      sigmaBiunitary (x * y) = sigmaBiunitary x * sigmaBiunitary y :=
    fun x y h => sigmaBiunitary_mul_of_coprime h
  have hfact : sigmaBiunitary n = n.factorization.prod fun p k => sigmaBiunitary (p ^ k) :=
    Nat.multiplicative_factorization sigmaBiunitary hmul sigmaBiunitary_one hn0
  rw [hfact]
  change 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, sigmaBiunitary (p ^ n.factorization p)
  have h2 : (2 : ℕ) ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 :=
    (Finset.prod_const 2).symm
  rw [h2]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  change 2 ∣ sigmaBiunitary (p ^ n.factorization p)
  obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
  have hodd_p : Odd p := by
    obtain ⟨a, rfl⟩ := hpdvd
    exact Nat.Odd.of_mul_left hn
  have he : 1 ≤ n.factorization p := hpprime.factorization_pos_of_dvd hn0 hpdvd
  have hpos : 0 < p ^ n.factorization p := pow_pos hpprime.pos _
  rw [← even_iff_two_dvd, ← Nat.not_odd_iff_even]
  intro hodd
  obtain ⟨k, hk⟩ := (odd_sigmaBiunitary_iff _ hpos).mp hodd
  have hodd_pow : Odd (p ^ n.factorization p) := hodd_p.pow
  rw [hk] at hodd_pow
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero] at hk
    have hlt : 1 < p ^ n.factorization p := Nat.one_lt_pow (by omega) hpprime.one_lt
    omega
  · exact hodd_pow.not_two_dvd_nat (dvd_pow_self 2 hk0.ne')

private theorem sigmaBiunitary_two : sigmaBiunitary 2 = 3 := by decide

private theorem sigmaBiunitary_eight : sigmaBiunitary 8 = 15 := by decide

/-- **The biunitary divisor sum of 25.** $\sigma^{**}(25) = 26$. -/
public theorem sigmaBiunitary_twentyFive : sigmaBiunitary 25 = 26 := by decide

/-- **The biunitary divisor sum of 13.** $\sigma^{**}(13) = 14$. -/
public theorem sigmaBiunitary_thirteen : sigmaBiunitary 13 = 14 := by decide

/-- **The biunitary divisor sum of 169.** $\sigma^{**}(169) = 170$. -/
public theorem sigmaBiunitary_oneSixtyNine : sigmaBiunitary 169 = 170 := by decide

/-- **Factorization of the biunitary divisor sum of a prime power.** For a prime $p$ and
positive exponent $g$, the sum equals the product of $p^{\lfloor g/2\rfloor+1}+1$ and the
geometric sum from exponent $0$ through $\lfloor (g-1)/2\rfloor$. -/
public theorem sigmaBiunitary_prime_pow_eq_mul_sum {p : ℕ} (hp : p.Prime) (g : ℕ) (hg : 0 < g) :
    sigmaBiunitary (p ^ g) = (p ^ (g / 2 + 1) + 1) * ∑ i ∈ range ((g + 1) / 2), p ^ i := by
  let n := g / 2 + 1
  let k := (g + 1) / 2
  have hsplit : g + 1 = n + k := by dsimp [n, k]; omega
  have hblocks : n = k ∨ n = k + 1 := by dsimp [n, k]; omega
  let f (i : ℕ) := if 2 * i = g then 0 else p ^ i
  have hsum : sigmaBiunitary (p ^ g) = ∑ i ∈ range (g + 1), f i :=
    sigmaBiunitary_prime_pow_eq_sum hp hg
  have low : ∑ i ∈ range k, f i = ∑ i ∈ range k, p ^ i := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp [f, show 2 * i ≠ g by omega]
  have lowBlock : ∑ i ∈ range n, f i = ∑ i ∈ range k, p ^ i := by
    rcases hblocks with h | h
    · rwa [h]
    · rw [h, sum_range_succ, low]
      simp [f, show 2 * k = g by omega]
  change sigmaBiunitary (p ^ g) = (p ^ n + 1) * ∑ i ∈ range k, p ^ i
  rw [hsum, hsplit, sum_range_add, lowBlock, add_mul, one_mul, add_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [f, show 2 * (n + i) ≠ g by omega, pow_add]

private theorem pow_add_one_dvd_sum {p : ℕ} (hp : p.Prime) (g : ℕ) (hg : 0 < g) :
    p ^ (g / 2 + 1) + 1 ∣ sigmaBiunitary (p ^ g) := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum hp g hg]
  exact dvd_mul_right _ _

private theorem sigmaBiunitary_prime_pow_mod {p g : ℕ} (hp : p.Prime) (hg : 1 ≤ g) :
    sigmaBiunitary (p ^ g) % p = 1 := by
  have hsum := sigmaBiunitary_prime_pow_eq_sum hp (by omega : 0 < g)
  have h0 : (if 2 * 0 = g then (0 : ℕ) else p ^ 0) = 1 := by simp [show (0 : ℕ) ≠ g by omega]
  have hrest : p ∣ ∑ i ∈ range (g + 1) \ {0}, (if 2 * i = g then (0 : ℕ) else p ^ i) := by
    apply dvd_sum
    intro i hi
    simp only [mem_sdiff, mem_range, mem_singleton] at hi
    by_cases hmid : 2 * i = g
    · simp [hmid]
    · simp only [hmid, ite_false]
      exact dvd_pow_self p (by omega : i ≠ 0)
  have hmem : (0 : ℕ) ∈ range (g + 1) := mem_range.mpr (by omega)
  have hsplit := Finset.add_sum_erase (range (g + 1))
    (fun i => if 2 * i = g then (0 : ℕ) else p ^ i) hmem
  rw [sdiff_singleton_eq_erase] at hrest
  obtain ⟨T, hT⟩ := hrest
  rw [hsum, ← hsplit, h0, hT, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hp.one_lt

private theorem even_sigmaBiunitary_of_odd_pos {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    Even (sigmaBiunitary m) := by
  rw [← Nat.not_odd_iff_even]
  intro hodd
  rw [odd_sigmaBiunitary_iff m (by omega : 0 < m)] at hodd
  obtain ⟨k, hk⟩ := hodd
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp at hk
    omega
  · exact hm.not_two_dvd_nat (hk ▸ dvd_pow_self 2 (by omega : k ≠ 0))

private theorem self_mem_biunitaryDivisors {n : ℕ} (hn : 1 ≤ n) :
    n ∈ biunitaryDivisors n := by
  have hn0 : n ≠ 0 := by omega
  rw [mem_biunitaryDivisors, Nat.div_self (by omega : 0 < n), gcdUnitary_comm]
  refine ⟨dvd_rfl, hn0, (gcdUnitary_eq_one_iff (by omega) hn0).mpr ?_⟩
  intro e he
  obtain ⟨he1, -⟩ := Finset.mem_inter.mp he
  rw [Nat.mem_unitaryDivisors] at he1
  exact Nat.dvd_one.mp he1.1

private theorem sigmaBiunitary_ge_self {n : ℕ} (hn : 1 ≤ n) : n ≤ sigmaBiunitary n := by
  rw [sigmaBiunitary]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (self_mem_biunitaryDivisors hn)

private theorem sigmaBiunitary_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sigmaBiunitary n :=
  lt_of_lt_of_le (by omega) (sigmaBiunitary_ge_self hn)

private theorem dvd_sigmaBiunitary_of_exact {m n : ℕ} (hcop : m.Coprime n) :
    sigmaBiunitary m ∣ sigmaBiunitary (m * n) := by
  rw [sigmaBiunitary_mul_of_coprime hcop]
  exact dvd_mul_right _ _

private theorem le_of_mod_eq_one {q t : ℕ} (hq : q.Prime) (hmod : q % t = 1) :
    t + 1 ≤ q := by
  rcases lt_or_ge q (t + 1) with hlt | hge
  · rcases lt_or_ge q t with hlt2 | hge2
    · rw [Nat.mod_eq_of_lt hlt2] at hmod
      have hq2 := hq.two_le
      omega
    · have heq : q = t := by omega
      rw [heq, Nat.mod_self] at hmod
      exact (one_ne_zero hmod.symm).elim
  · exact hge

private theorem three_geom_sum_eq (s : ℕ) :
    (∑ i ∈ range s, (3 : ℕ) ^ i) = (3 ^ s - 1) / 2 := by
  have h := geom_sum_mul_of_one_le (by decide : 1 ≤ (3 : ℕ)) s
  change (∑ i ∈ range s, (3 : ℕ) ^ i) * 2 = 3 ^ s - 1 at h
  omega

-- Multiplying the geometric factor by two recovers the power minus one.
/-- **$3^s - 1$ is even.** For every natural number $s$, $2 \cdot ((3^s - 1) / 2) = 3^s - 1$. -/
public theorem two_mul_three_pow_sub_one_div (s : ℕ) :
    2 * ((3 ^ s - 1) / 2) = 3 ^ s - 1 := by
  rw [← three_geom_sum_eq, mul_comm]
  exact geom_sum_mul_of_one_le (by decide : 1 ≤ (3 : ℕ)) s

/-- **Factorization of the biunitary divisor sum at powers of three.** For $f > 0$ and natural
numbers $t,\eta$ with $\eta \le 1$ and $f + 1 + \eta = 2t$, the biunitary divisor sum at $3^f$
is $(3^t + 1)((3^{t-\eta} - 1)/2)$. This is Equation (2) of Yamada specialized to $p = 3$. -/
public theorem sigmaBiunitary_three_pow_eq_mul (f t η : ℕ) (hf : 0 < f) (hη : η ≤ 1)
    (hft : f + 1 + η = 2 * t) :
    sigmaBiunitary (3 ^ f) = (3 ^ t + 1) * ((3 ^ (t - η) - 1) / 2) := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_three f hf,
    show f / 2 + 1 = t by omega, show (f + 1) / 2 = t - η by omega, three_geom_sum_eq]

-- A primitive prime divisor has order `s` modulo that prime, so it is at least `s + 1`.
private theorem exists_prime_gt_five_dvd_three_pow_sub_one_div {s : ℕ}
    (hs : 3 ≤ s) (hs₄ : s ≠ 4) : ∃ p, p.Prime ∧ p ∣ (3 ^ s - 1) / 2 ∧ 5 < p := by
  rcases eq_or_ne s 3 with rfl | hs₃
  · exact ⟨13, by decide, by decide, by decide⟩
  have hexc : ¬ IsBangZsigmondyExceptional 3 1 s := by
    rintro (⟨h, _, _⟩ | ⟨h, _⟩) <;> omega
  obtain ⟨p, hp⟩ := bangZsigmondy_exists_primitivePrimeDivisor (by decide : 0 < 1)
    (by decide : 1 < 3) (Nat.coprime_one_right 3) (by omega : 2 ≤ s) hexc
  have hp' : IntegerSequence.IsPrimitivePrimeDivisor (fun m => (3 : ℤ) ^ m - 1) s p := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, one_pow] using hp
  have hle := le_of_mod_eq_one hp.prime
    (primitivePrimeDivisor_pow_sub_one_mod_eq_one 3 s p (by omega) hp')
  have hge : 5 < p := by omega
  have hpos : 1 ≤ (3 : ℕ) ^ s := pow_pos (by decide : (0 : ℕ) < 3) _
  have hcast : ((p : ℕ) : ℤ) ∣ (((3 ^ s - 1 : ℕ) : ℤ)) := by
    rw [Int.ofNat_sub hpos, Int.natCast_pow, Int.ofNat_one]
    exact hp'.dvd
  have hdvd : p ∣ 3 ^ s - 1 := by exact_mod_cast hcast
  rw [← two_mul_three_pow_sub_one_div s] at hdvd
  exact ⟨p, hp.prime, (hp.prime.dvd_mul.mp hdvd).resolve_left
    (fun h => (not_le_of_gt hge) ((Nat.le_of_dvd (by decide) h).trans (by decide))), hge⟩

private theorem three_pow_sub_one_div_double (s : ℕ) :
    (3 ^ (2 * s) - 1) / 2 = ((3 ^ s - 1) / 2) * (3 ^ s + 1) := by
  have h := two_mul_three_pow_sub_one_div (2 * s)
  have hpow : (3 : ℕ) ^ (2 * s) = (3 ^ s) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hpow] at h ⊢
  have hpos : 1 ≤ (3 : ℕ) ^ s := pow_pos (by decide : (0 : ℕ) < 3) _
  have heq : 2 * ((3 ^ s - 1) / 2) + 1 = 3 ^ s := by
    have := two_mul_three_pow_sub_one_div s
    omega
  have hmul := congrArg (· * ((3 : ℕ) ^ s + 1)) heq
  have hprod : 2 * (((3 ^ s - 1) / 2) * (3 ^ s + 1)) + 1 = (3 ^ s) ^ 2 := by
    nlinarith only [hmul]
  omega

-- When `s` is odd, none of the three primes up to five divides the geometric factor.
private theorem small_primes_not_dvd_three_pow_sub_one_div {s : ℕ} (hs : Odd s) :
    ¬ 2 ∣ (3 ^ s - 1) / 2 ∧ ¬ 3 ∣ (3 ^ s - 1) / 2 ∧ ¬ 5 ∣ (3 ^ s - 1) / 2 := by
  obtain ⟨k, hk⟩ := hs
  have hpos : 1 ≤ (3 : ℕ) ^ s := pow_pos (by decide : (0 : ℕ) < 3) _
  have heq := two_mul_three_pow_sub_one_div s
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h₁ : (3 : ℕ) ^ s ≡ 1 [MOD 4] := by
      apply ((Nat.modEq_iff_dvd' hpos).mpr _).symm
      rw [← heq]
      exact Nat.mul_dvd_mul_left 2 h
    have h₃ : (3 : ℕ) ^ s ≡ 3 [MOD 4] := by
      rw [hk, pow_add, pow_mul]
      simpa using (((by decide : (3 : ℕ) ^ 2 ≡ 1 [MOD 4]).pow k).mul_right (3 : ℕ))
    exact (by decide : ¬ (3 : ℕ) ≡ 1 [MOD 4]) (h₃.symm.trans h₁)
  · intro h
    have h₁ : (3 : ℕ) ^ s ≡ 1 [MOD 3] :=
      ((Nat.modEq_iff_dvd' hpos).mpr (heq ▸ h.mul_left 2)).symm
    have h₀ : (3 : ℕ) ^ s ≡ 0 [MOD 3] := (dvd_pow_self 3 (by omega : s ≠ 0)).modEq_zero_nat
    exact (by decide : ¬ (0 : ℕ) ≡ 1 [MOD 3]) (h₀.symm.trans h₁)
  · intro h
    have h₁ : (3 : ℕ) ^ s ≡ 1 [MOD 5] :=
      ((Nat.modEq_iff_dvd' hpos).mpr (heq ▸ h.mul_left 2)).symm
    have h₁' := h₁.pow 2
    rw [← pow_mul, mul_comm s 2, one_pow] at h₁'
    have h₄ : (3 : ℕ) ^ (2 * s) ≡ 4 [MOD 5] := by
      rw [show 2 * s = 4 * k + 2 by omega, pow_add, pow_mul]
      have h := ((by decide : (3 : ℕ) ^ 4 ≡ 1 [MOD 5]).pow k).mul_right ((3 : ℕ) ^ 2)
      exact h.trans (by simpa only [one_pow, one_mul] using
        (by decide : (3 : ℕ) ^ 2 ≡ 4 [MOD 5]))
    exact (by decide : ¬ (4 : ℕ) ≡ 1 [MOD 5]) (h₄.symm.trans h₁')

/-- **Prime factors of the biunitary divisor sum of a power of $3$.** Let $f$, $t$ and $\eta$ be
natural numbers with $\eta \in \{0, 1\}$ and $f = 2t - 1 - \eta$, suppose $f \ge 5$, and write
$\sigma^{**}$ for the biunitary divisor sum. Then at least one of the following holds:
(A) $\eta = 0$ and $\sigma^{**}(3^f)$ has a prime factor $p$ with $5 < p \le (3^t - 1)/2$;
(B) $5 \mid \sigma^{**}(3^f)$, and $f \equiv 2 \pmod 4$ or $f \in \{7, 8\}$;
(C) $\sigma^{**}(3^f)$ has a prime factor $p$ with $p > 5$ and $p^2 \le (3^{t - \eta} - 1)/2$;
(D) $4 \mid t$, $\eta = 1$, and $(3^{t-1} - 1)/2$ is prime.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 6 (`jis-2025-25.4.5-lem-6`). -/
public theorem sigmaBiunitary_three_pow_cases (f t η : ℕ) (hη : η ≤ 1)
    (hft : f + 1 + η = 2 * t) (hf : 5 ≤ f) :
    (η = 0 ∧ ∃ p, p.Prime ∧ p ∣ sigmaBiunitary (3 ^ f) ∧ 5 < p ∧ p ≤ (3 ^ t - 1) / 2) ∨
      (5 ∣ sigmaBiunitary (3 ^ f) ∧ (f % 4 = 2 ∨ f = 7 ∨ f = 8)) ∨
      (∃ p, p.Prime ∧ p ∣ sigmaBiunitary (3 ^ f) ∧ 5 < p ∧ p ^ 2 ≤ (3 ^ (t - η) - 1) / 2) ∨
      (4 ∣ t ∧ η = 1 ∧ ((3 ^ (t - 1) - 1) / 2).Prime) := by
  have hσ := sigmaBiunitary_three_pow_eq_mul f t η (by omega) hη hft
  rw [hσ]
  rcases (by omega : η = 0 ∨ η = 1) with rfl | rfl
  · by_cases ht₄ : t = 4
    · right; left
      have hf₇ : f = 7 := by omega
      rw [ht₄]
      exact ⟨by decide, Or.inr (Or.inl hf₇)⟩
    · obtain ⟨p, hp, hdvd, hgt⟩ :=
        exists_prime_gt_five_dvd_three_pow_sub_one_div (s := t) (by omega) ht₄
      have hpos : 0 < (3 ^ t - 1) / 2 := by
        have := pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) (by omega : 1 ≤ t)
        norm_num at this
        omega
      exact Or.inl ⟨rfl, p, hp, by simpa only [Nat.sub_zero] using hdvd.mul_left (3 ^ t + 1),
        hgt, Nat.le_of_dvd hpos hdvd⟩
  · by_cases hodd : Odd t
    · by_cases ht₅ : t = 5
      · right; left
        have hf₈ : f = 8 := by omega
        rw [ht₅]
        exact ⟨by decide, Or.inr (Or.inr hf₈)⟩
      · by_cases ht₉ : t = 9
        · right; right; left
          rw [ht₉]
          exact ⟨7, by decide, by decide, by decide, by decide⟩
        · obtain ⟨s, hs⟩ := hodd
          have ht : t - 1 = 2 * s := by omega
          have hsl : 3 ≤ s := by omega
          obtain ⟨p, hp, hdvd, hgt⟩ :=
            exists_prime_gt_five_dvd_three_pow_sub_one_div hsl (by omega)
          have hpos : 0 < (3 ^ s - 1) / 2 := by
            have := pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) (by omega : 1 ≤ s)
            norm_num at this
            omega
          have hle := Nat.le_of_dvd hpos hdvd
          have hle' : p ≤ (3 : ℕ) ^ s + 1 := by omega
          right; right; left
          rw [ht, three_pow_sub_one_div_double]
          exact ⟨p, hp, (hdvd.mul_right (3 ^ s + 1)).mul_left (3 ^ t + 1), hgt,
            by simpa only [pow_two] using Nat.mul_le_mul hle hle'⟩
    · by_cases ht₄ : 4 ∣ t
      · let m := (3 ^ (t - 1) - 1) / 2
        by_cases hm : m.Prime
        · exact Or.inr (Or.inr (Or.inr ⟨ht₄, rfl, hm⟩))
        · have hpow : (3 : ℕ) ≤ 3 ^ (t - 1) := by
            simpa only [pow_one] using
              pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) (by omega : 1 ≤ t - 1)
          have hmpos : 0 < m := by dsimp [m]; omega
          have hmne : m ≠ 1 := by
            have hbig : (3 : ℕ) ^ 2 ≤ 3 ^ (t - 1) :=
              pow_le_pow_right₀ (by decide) (by omega)
            dsimp [m]
            norm_num at hbig
            omega
          have hprime := Nat.minFac_prime hmne
          have hdvd := Nat.minFac_dvd m
          have hs : Odd (t - 1) := by
            rw [Nat.odd_iff]
            omega
          obtain ⟨h₂, h₃, h₅⟩ := small_primes_not_dvd_three_pow_sub_one_div hs
          have hgt : 5 < m.minFac := by
            by_contra! hle
            have htwo := hprime.two_le
            rcases (by omega : m.minFac = 2 ∨ m.minFac = 3 ∨ m.minFac = 4 ∨ m.minFac = 5) with
              h | h | h | h
            · exact h₂ (by simpa only [h] using hdvd)
            · exact h₃ (by simpa only [h] using hdvd)
            · exact (by decide : ¬ Nat.Prime 4) (by simpa only [h] using hprime)
            · exact h₅ (by simpa only [h] using hdvd)
          exact Or.inr (Or.inr (Or.inl ⟨m.minFac, hprime, hdvd.mul_left _, hgt,
            Nat.minFac_sq_le_self hmpos hm⟩))
      · have ht₂ : t = 4 * (t / 4) + 2 := by
          rw [Nat.odd_iff] at hodd
          omega
        have hdiv : 5 ∣ (3 : ℕ) ^ t + 1 := by
          apply Nat.modEq_zero_iff_dvd.mp
          rw [ht₂, pow_add, pow_mul]
          have h := ((by decide : (3 : ℕ) ^ 4 ≡ 1 [MOD 5]).pow (t / 4)).mul_right ((3 : ℕ) ^ 2)
          exact (h.add_right 1).trans (by simpa only [one_pow, one_mul] using
            (by decide : (3 : ℕ) ^ 2 + 1 ≡ 0 [MOD 5]))
        exact Or.inr (Or.inl ⟨hdiv.mul_right _, Or.inl (by omega)⟩)

private theorem sigmaBiunitary_ordProj_dvd (N p : ℕ) (hN : N ≠ 0) (hp : p.Prime) :
    sigmaBiunitary (p ^ N.factorization p) ∣ sigmaBiunitary N := by
  have h := dvd_sigmaBiunitary_of_exact (n := ordCompl[p] N)
    ((Nat.coprime_ordCompl hp hN).pow_left (N.factorization p))
  rwa [Nat.ordProj_mul_ordCompl_eq_self N p] at h

private theorem sigmaBiunitary_ratio_prod_le (s : Finset ℕ) (N : ℕ) (hN : N ≠ 0)
    (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, ((sigmaBiunitary (p ^ N.factorization p) : ℚ) / (p : ℚ) ^ N.factorization p) ≤
      (sigmaBiunitary N : ℚ) / N := by
  induction s using Finset.induction_on generalizing N with
  | empty =>
    simp only [prod_empty]
    rw [le_div_iff₀ (by exact_mod_cast hN.bot_lt), one_mul]
    exact_mod_cast sigmaBiunitary_ge_self (Nat.one_le_iff_ne_zero.mpr hN)
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self p s)
    have hM : ordCompl[p] N ≠ 0 := (Nat.ordCompl_pos p hN).ne'
    have hfac (q : ℕ) (hq : q ∈ s) : (ordCompl[p] N).factorization q = N.factorization q := by
      rw [Nat.factorization_ordCompl, Finsupp.erase_ne (ne_of_mem_of_not_mem hq hp)]
    have hprod : (∏ q ∈ s, ((sigmaBiunitary (q ^ (ordCompl[p] N).factorization q) : ℚ) /
        (q : ℚ) ^ (ordCompl[p] N).factorization q)) =
        ∏ q ∈ s, ((sigmaBiunitary (q ^ N.factorization q) : ℚ) /
          (q : ℚ) ^ N.factorization q) := by
      apply prod_congr rfl
      intro q hq
      rw [hfac q hq]
    have hsplit : (sigmaBiunitary N : ℚ) / N =
        ((sigmaBiunitary (p ^ N.factorization p) : ℚ) / (p : ℚ) ^ N.factorization p) *
          ((sigmaBiunitary (ordCompl[p] N) : ℚ) / ((ordCompl[p] N : ℕ) : ℚ)) := by
      rw [div_mul_div_comm]
      have hmul := sigmaBiunitary_mul_of_coprime ((Nat.coprime_ordCompl hprime hN).pow_left
        (N.factorization p))
      rw [Nat.ordProj_mul_ordCompl_eq_self N p] at hmul
      rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul,
        Nat.ordProj_mul_ordCompl_eq_self N p, ← hmul]
    rw [prod_insert hp, hsplit]
    have hpos : (0 : ℚ) < p := by exact_mod_cast hprime.pos
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (le_of_lt (pow_pos hpos _)))
    rw [← hprod]
    exact ih (ordCompl[p] N) hM (fun q hq => hs q (mem_insert_of_mem hq))

/-- **A product bound for biunitary triperfect numbers.** Let $\sigma^{**}(N) = 3 N$ with
$N \ne 0$. For a list of distinct primes $p$, each paired with a nonnegative rational number at
most $\sigma^{**}(p^{e_p}) / p^{e_p}$ where $e_p$ is the exponent of $p$ in $N$, the product of
those rational numbers is at most $3$. -/
public theorem sigmaBiunitary_ratio_list_bound (N : ℕ) (hN : N ≠ 0)
    (hσ : sigmaBiunitary N = 3 * N) (l : List (ℕ × ℚ))
    (hl : (l.map Prod.fst).Nodup) (hp : ∀ x ∈ l, x.1.Prime)
    (hb0 : ∀ x ∈ l, 0 ≤ x.2)
    (hb : ∀ x ∈ l, x.2 ≤ (sigmaBiunitary (x.1 ^ N.factorization x.1) : ℚ) /
      (x.1 : ℚ) ^ N.factorization x.1) : (l.map Prod.snd).prod ≤ 3 := by
  have hl' := List.Nodup.of_map Prod.fst hl
  rw [← List.prod_toFinset Prod.snd hl']
  have hi : Set.InjOn Prod.fst (l.toFinset : Set (ℕ × ℚ)) := by
    intro x hx y hy heq
    exact (List.nodup_map_iff_inj_on hl').mp hl x (List.mem_toFinset.mp hx)
      y (List.mem_toFinset.mp hy) heq
  have hle := Finset.prod_le_prod₀ (fun x hx => hb0 x (List.mem_toFinset.mp hx))
    (fun x hx => hb x (List.mem_toFinset.mp hx))
  apply hle.trans
  rw [← Finset.prod_image (f := fun p : ℕ => (sigmaBiunitary (p ^ N.factorization p) : ℚ) /
    (p : ℚ) ^ N.factorization p) hi]
  have h := sigmaBiunitary_ratio_prod_le (l.toFinset.image Prod.fst) N hN (by
    intro p hp'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp'
    exact hp x (List.mem_toFinset.mp hx))
  simpa [hσ, hN] using h

-- `σ**(3 ^ f) / 3 ^ f ≥ 1066/729` for `f ≥ 3`, `f ≠ 4`: at `f = 3` it is `40/27`, and for
-- `f ≥ 5` Lemma 3 at `p = m = 3` compares it with `σ**(3 ^ 6) / 3 ^ 6 = 1066/729`.
/-- **The ratio at a power of three.** For $f \ge 3$ with $f \ne 4$,
$\sigma^{**}(3^f) / 3^f \ge 1066 / 729$. -/
public theorem sigmaBiunitary_three_ratio (f : ℕ) (hf : 3 ≤ f) (hf4 : f ≠ 4) :
    (1066 / 729 : ℚ) ≤ (sigmaBiunitary (3 ^ f) : ℚ) / (3 : ℚ) ^ f := by
  rcases (by omega : f = 3 ∨ 5 ≤ f) with rfl | hf5
  · norm_num [sigmaBiunitary_twentySeven]
  · have h6 := sigmaBiunitary_prime_pow_eq_sum (p := 3) (g := 6) (by decide) (by decide)
    norm_num [Finset.sum_range_succ] at h6
    have h := (sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le 3 3 f (by decide)
      (by decide) (by omega)).1
    norm_num [h6] at h
    linarith

private theorem sigmaBiunitary_prod_dvd (s : Finset ℕ) (N : ℕ) (hN : N ≠ 0)
    (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, sigmaBiunitary (p ^ N.factorization p) ∣ sigmaBiunitary N := by
  induction s using Finset.induction_on generalizing N with
  | empty => simp
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self p s)
    have hM : ordCompl[p] N ≠ 0 := (Nat.ordCompl_pos p hN).ne'
    have hprod : (∏ q ∈ s, sigmaBiunitary (q ^ (ordCompl[p] N).factorization q)) =
        ∏ q ∈ s, sigmaBiunitary (q ^ N.factorization q) := by
      apply prod_congr rfl
      intro q hq
      rw [Nat.factorization_ordCompl, Finsupp.erase_ne (ne_of_mem_of_not_mem hq hp)]
    have hmul := sigmaBiunitary_mul_of_coprime ((Nat.coprime_ordCompl hprime hN).pow_left
      (N.factorization p))
    rw [Nat.ordProj_mul_ordCompl_eq_self N p] at hmul
    rw [prod_insert hp, hmul, ← hprod]
    exact Nat.mul_dvd_mul dvd_rfl
      (ih (ordCompl[p] N) hM (fun q hq => hs q (mem_insert_of_mem hq)))

/-- **Divisors of the prime power factors divide $\sigma^{**}(N)$.** Let $N \ne 0$. For a list of
distinct primes $p$, each paired with a divisor of $\sigma^{**}(p^{e_p})$ where $e_p$ is the exponent
of $p$ in $N$, the product of those divisors divides $\sigma^{**}(N)$. -/
public theorem sigmaBiunitary_divisibility_list (N : ℕ) (hN : N ≠ 0)
    (l : List (ℕ × ℕ)) (hl : (l.map Prod.fst).Nodup) (hp : ∀ x ∈ l, x.1.Prime)
    (hd : ∀ x ∈ l, x.2 ∣ sigmaBiunitary (x.1 ^ N.factorization x.1)) :
    (l.map Prod.snd).prod ∣ sigmaBiunitary N := by
  have hl' := List.Nodup.of_map Prod.fst hl
  rw [← List.prod_toFinset Prod.snd hl']
  have hi : Set.InjOn Prod.fst (l.toFinset : Set (ℕ × ℕ)) := by
    intro x hx y hy heq
    exact (List.nodup_map_iff_inj_on hl').mp hl x (List.mem_toFinset.mp hx)
      y (List.mem_toFinset.mp hy) heq
  apply (prod_dvd_prod_of_dvd Prod.snd (fun x => sigmaBiunitary (x.1 ^ N.factorization x.1))
    (fun x hx => hd x (List.mem_toFinset.mp hx))).trans
  rw [← Finset.prod_image (f := fun p : ℕ => sigmaBiunitary (p ^ N.factorization p)) hi]
  exact sigmaBiunitary_prod_dvd (l.toFinset.image Prod.fst) N hN (by
    intro p hp'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp'
    exact hp x (List.mem_toFinset.mp hx))

/-- **Odd prime powers have even biunitary divisor sum.** For an odd prime $p$ and $e > 0$,
$2$ divides $\sigma^{**}(p^e)$. -/
public theorem two_dvd_sigmaBiunitary_odd_prime_pow (p e : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (he : 0 < e) : 2 ∣ sigmaBiunitary (p ^ e) :=
  even_iff_two_dvd.mp (even_sigmaBiunitary_of_odd_pos ((hp.eq_two_or_odd'.resolve_left hp2).pow)
    (Nat.one_lt_pow he.ne' hp.one_lt))

/-- **The biunitary divisor sum of a prime square.** For a prime $p$,
$\sigma^{**}(p^2) = p^2 + 1$. -/
public theorem sigmaBiunitary_prime_pow_two (p : ℕ) (hp : p.Prime) :
    sigmaBiunitary (p ^ 2) = p ^ 2 + 1 := by
  rw [sigmaBiunitary_prime_pow_eq_sum hp (by decide)]
  simp [Finset.sum_range_succ, add_comm]

private theorem sigmaBiunitary_sixtyFour : sigmaBiunitary (2 ^ 6) = 119 := by
  have h := sigmaBiunitary_prime_pow_eq_sum (p := 2) (g := 6) (by decide) (by decide)
  norm_num [Finset.sum_range_succ] at h
  exact h

/-- **Prime divisors of the factors divide a biunitary triperfect number.** Let
$\sigma^{**}(N) = 3 N$ with $N \ne 0$, let $p$ be a prime and $q \ne 3$ a prime dividing
$\sigma^{**}(p^{e_p})$, where $e_p$ is the exponent of $p$ in $N$. Then $q$ divides $N$. -/
public theorem prime_dvd_of_sigmaBiunitary_prime_pow (N p q : ℕ) (hN : N ≠ 0)
    (hσ : sigmaBiunitary N = 3 * N) (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (hd : q ∣ sigmaBiunitary (p ^ N.factorization p)) : q ∣ N := by
  have h := hd.trans (sigmaBiunitary_ordProj_dvd N p hN hp)
  rw [hσ] at h
  exact (hq.dvd_mul.mp h).resolve_left
    (fun hqdiv => hq3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hqdiv |>.resolve_left
      hq.ne_one))

/-- **No biunitary triperfect number divisible by $27$ is exactly divisible by $2^5$.** Let $N$
be a biunitary triperfect number, that is, a positive integer with $\sigma^{**}(N) = 3N$, where
$\sigma^{**}$ is the biunitary divisor sum. If $3^3$ divides $N$, then the exact power of $2$
dividing $N$ is not $2^5$.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 10 (`jis-2025-25.4.5-lem-10`). -/
public theorem factorization_two_ne_five_of_biunitaryTriperfect (N : ℕ) (hN : 0 < N)
    (hσ : sigmaBiunitary N = 3 * N) (hf : 3 ≤ N.factorization 3) :
    N.factorization 2 ≠ 5 := by
  intro he
  have h2sum : sigmaBiunitary (2 ^ N.factorization 2) = 63 := by
    rw [he, sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_two _ (by decide)]
    norm_num [Finset.sum_range_succ]
  have h2 : (sigmaBiunitary (2 ^ N.factorization 2) : ℚ) /
      (2 : ℚ) ^ N.factorization 2 = 63 / 32 := by
    rw [h2sum, he]
    norm_num
  have h7p : Nat.Prime 7 := by decide
  have h5p : Nat.Prime 5 := by decide
  have h7dvd : 7 ∣ N := prime_dvd_of_sigmaBiunitary_prime_pow N 2 7 hN.ne' hσ
    Nat.prime_two h7p (by decide) (by rw [h2sum]; decide)
  have bound := sigmaBiunitary_ratio_list_bound N hN.ne' hσ
  have he7 : N.factorization 7 = 2 := by
    by_contra hne
    have h3 := (sigmaBiunitary_prime_pow_div_ge 3 _ Nat.prime_three (by omega)).2.2 hf
    have h7 := (sigmaBiunitary_prime_pow_div_ge 7 _ h7p
      (h7p.factorization_pos_of_dvd hN.ne' h7dvd)).2.1 hne
    have h := bound [(2, 63 / 32), (3, 112 / 81), (7, 8 / 7)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact h2.ge
        · convert h3 using 1; norm_num
        · convert h7 using 1; norm_num)
    norm_num at h
  have h7sum : sigmaBiunitary (7 ^ N.factorization 7) = 50 := by
    rw [he7, sigmaBiunitary_prime_pow_two 7 h7p]
    norm_num
  have h25σ : 25 ∣ sigmaBiunitary N := by
    apply dvd_trans _ (sigmaBiunitary_ordProj_dvd N 7 hN.ne' h7p)
    rw [h7sum]
    decide
  have h25 : 25 ∣ N := (by decide : Nat.Coprime 25 3).dvd_of_dvd_mul_left (hσ ▸ h25σ)
  have h5ge : 2 ≤ N.factorization 5 := (h5p.pow_dvd_iff_le_factorization hN.ne').mp h25
  by_cases hf4 : N.factorization 3 = 4
  · have h5even := two_dvd_sigmaBiunitary_odd_prime_pow 5 (N.factorization 5)
      h5p (by decide) (by omega)
    have h64 : 64 ∣ sigmaBiunitary N := by
      simpa using sigmaBiunitary_divisibility_list N hN.ne' [(3, 16), (7, 2), (5, 2)]
        (by decide) (by decide) (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · rw [hf4, sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_three _ (by decide)]
            norm_num [Finset.sum_range_succ]
          · rw [h7sum]
            decide
          · exact h5even)
    have hd : 64 ∣ N := (by decide : Nat.Coprime 64 3).dvd_of_dvd_mul_left (hσ ▸ h64)
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 6) hN.ne').mp hd
    omega
  · have h3 := sigmaBiunitary_three_ratio (N.factorization 3) hf hf4
    have h7 : (sigmaBiunitary (7 ^ N.factorization 7) : ℚ) /
        (7 : ℚ) ^ N.factorization 7 = 50 / 49 := by
      rw [h7sum, he7]
      norm_num
    have h5 := (sigmaBiunitary_prime_pow_div_ge 5 (N.factorization 5) h5p (by omega)).1
    have h := bound [(2, 63 / 32), (3, 1066 / 729), (7, 50 / 49), (5, 26 / 25)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h2.ge
        · exact h3
        · exact h7.ge
        · convert h5 using 1; norm_num)
    norm_num at h

private theorem factorization_seven_eq_two (N : ℕ) (hN : N ≠ 0)
    (hσ : sigmaBiunitary N = 3 * N)
    (h2 : (sigmaBiunitary (2 ^ N.factorization 2) : ℚ) /
      (2 : ℚ) ^ N.factorization 2 = 119 / 64)
    (h3 : (112 / 81 : ℚ) ≤ (sigmaBiunitary (3 ^ N.factorization 3) : ℚ) /
      (3 : ℚ) ^ N.factorization 3)
    (h7pos : 0 < N.factorization 7) (h17pos : 0 < N.factorization 17) :
    N.factorization 7 = 2 := by
  have bound := sigmaBiunitary_ratio_list_bound N hN hσ
  by_contra hne7
  have h7 : (8 / 7 : ℚ) ≤ (sigmaBiunitary (7 ^ N.factorization 7) : ℚ) /
      (7 : ℚ) ^ N.factorization 7 := by
    convert (sigmaBiunitary_prime_pow_div_ge 7 (N.factorization 7)
      (by decide) h7pos).2.1 hne7 using 1
    norm_num
  by_cases he17 : N.factorization 17 = 2
  · have h5dvd : 5 ∣ N := prime_dvd_of_sigmaBiunitary_prime_pow N 17 5 hN hσ
      (by decide) (by decide) (by decide) (by
        rw [he17, sigmaBiunitary_prime_pow_two 17 (by decide)]
        decide)
    have h5pos : 0 < N.factorization 5 := (Nat.Prime.dvd_iff_one_le_factorization
      (by decide : Nat.Prime 5) hN).mp h5dvd
    have h5 : (26 / 25 : ℚ) ≤ (sigmaBiunitary (5 ^ N.factorization 5) : ℚ) /
        (5 : ℚ) ^ N.factorization 5 := by
      convert (sigmaBiunitary_prime_pow_div_ge 5 (N.factorization 5)
        (by decide) h5pos).1 using 1
      norm_num
    have h := bound [(2, 119 / 64), (3, 112 / 81), (5, 26 / 25), (7, 8 / 7)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h2.ge
        · exact h3
        · exact h5
        · exact h7)
    norm_num at h
  · have h17 : (18 / 17 : ℚ) ≤ (sigmaBiunitary (17 ^ N.factorization 17) : ℚ) /
        (17 : ℚ) ^ N.factorization 17 := by
      convert (sigmaBiunitary_prime_pow_div_ge 17 (N.factorization 17)
        (by decide) h17pos).2.1 he17 using 1
      norm_num
    have h := bound [(2, 119 / 64), (3, 112 / 81), (7, 8 / 7), (17, 18 / 17)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h2.ge
        · exact h3
        · exact h7
        · exact h17)
    norm_num at h

/-- **No biunitary triperfect number divisible by $27$ is exactly divisible by $2^6$.** Let $N$
be a biunitary triperfect number, that is, a positive integer with $\sigma^{**}(N) = 3N$, where
$\sigma^{**}$ is the biunitary divisor sum. If $3^3$ divides $N$, then the exact power of $2$
dividing $N$ is not $2^6$.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 11 (`jis-2025-25.4.5-lem-11`). -/
public theorem factorization_two_ne_six_of_biunitaryTriperfect (N : ℕ) (hN : 0 < N)
    (hσ : sigmaBiunitary N = 3 * N) (hf : 3 ≤ N.factorization 3) :
    N.factorization 2 ≠ 6 := by
  intro he
  have h2 : (sigmaBiunitary (2 ^ N.factorization 2) : ℚ) /
      (2 : ℚ) ^ N.factorization 2 = 119 / 64 := by
    rw [he, sigmaBiunitary_sixtyFour]
    norm_num
  have h3 : (112 / 81 : ℚ) ≤ (sigmaBiunitary (3 ^ N.factorization 3) : ℚ) /
      (3 : ℚ) ^ N.factorization 3 := by
    have h := (sigmaBiunitary_prime_pow_div_ge 3 (N.factorization 3) (by decide) (by omega)).2.2 hf
    norm_num1 at h
    exact h
  have h7dvd : 7 ∣ N := prime_dvd_of_sigmaBiunitary_prime_pow N 2 7 hN.ne' hσ
    (by decide) (by decide) (by decide) (by rw [he, sigmaBiunitary_sixtyFour]; decide)
  have h17dvd : 17 ∣ N := prime_dvd_of_sigmaBiunitary_prime_pow N 2 17 hN.ne' hσ
    (by decide) (by decide) (by decide) (by rw [he, sigmaBiunitary_sixtyFour]; decide)
  have h7pos : 0 < N.factorization 7 := (Nat.Prime.dvd_iff_one_le_factorization
    (by decide : Nat.Prime 7) hN.ne').mp h7dvd
  have h17pos : 0 < N.factorization 17 := (Nat.Prime.dvd_iff_one_le_factorization
    (by decide : Nat.Prime 17) hN.ne').mp h17dvd
  have bound := sigmaBiunitary_ratio_list_bound N hN.ne' hσ
  have divides := sigmaBiunitary_divisibility_list N hN.ne'
  have he7 := factorization_seven_eq_two N hN.ne' hσ h2 h3 h7pos h17pos
  have h25sigma : 25 ∣ sigmaBiunitary N := by
    apply dvd_trans _ (sigmaBiunitary_ordProj_dvd N 7 hN.ne' (by decide))
    rw [he7, sigmaBiunitary_prime_pow_two 7 (by decide)]
    decide
  have h25 : 25 ∣ N := (by decide : Nat.Coprime 25 3).dvd_of_dvd_mul_left (hσ ▸ h25sigma)
  have h5ge : 2 ≤ N.factorization 5 :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hN.ne').mp h25
  have h5even : 2 ∣ sigmaBiunitary (5 ^ N.factorization 5) :=
    two_dvd_sigmaBiunitary_odd_prime_pow 5 _ (by decide) (by decide) (by omega)
  have h17even : 2 ∣ sigmaBiunitary (17 ^ N.factorization 17) :=
    two_dvd_sigmaBiunitary_odd_prime_pow 17 _ (by decide) (by decide) h17pos
  have hf4 : N.factorization 3 ≠ 4 := by
    intro hf4
    have h := divides [(3, 16), (7, 2), (5, 2), (17, 2)] (by decide) (by decide) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hf4]
        change 16 ∣ sigmaBiunitary (3 ^ 4)
        rw [sigmaBiunitary_prime_pow_eq_sum (by decide : Nat.Prime 3) (by decide)]
        norm_num [Finset.sum_range_succ]
      · rw [he7, sigmaBiunitary_prime_pow_two 7 (by decide)]
        decide
      · exact h5even
      · exact h17even)
    norm_num only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Prod.snd, mul_one] at h
    have hσ0 : sigmaBiunitary N ≠ 0 := by
      rw [hσ]
      exact mul_ne_zero (by decide) hN.ne'
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization (k := 7) Nat.prime_two hσ0).mp h
    rw [hσ, Nat.factorization_mul (by decide) hN.ne', Finsupp.add_apply] at hle
    norm_num [he, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 3)] at hle
  have h3' := sigmaBiunitary_three_ratio (N.factorization 3) hf hf4
  have h7 : (sigmaBiunitary (7 ^ N.factorization 7) : ℚ) /
      (7 : ℚ) ^ N.factorization 7 = 50 / 49 := by
    rw [he7, sigmaBiunitary_prime_pow_two 7 (by decide)]
    norm_num
  have he5 : N.factorization 5 = 2 := by
    by_contra hne5
    have h5 : (6 / 5 : ℚ) ≤ (sigmaBiunitary (5 ^ N.factorization 5) : ℚ) /
        (5 : ℚ) ^ N.factorization 5 := by
      convert (sigmaBiunitary_prime_pow_div_ge 5 (N.factorization 5)
        (by decide) (by omega)).2.1 hne5 using 1
      norm_num
    have h := bound [(2, 119 / 64), (3, 1066 / 729), (7, 50 / 49), (5, 6 / 5)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h2.ge
        · exact h3'
        · exact h7.ge
        · exact h5)
    norm_num at h
  have h13dvd : 13 ∣ N := prime_dvd_of_sigmaBiunitary_prime_pow N 5 13 hN.ne' hσ
    (by decide) (by decide) (by decide) (by
      rw [he5, sigmaBiunitary_prime_pow_two 5 (by decide)]
      decide)
  have h13pos : 0 < N.factorization 13 := (Nat.Prime.dvd_iff_one_le_factorization
    (by decide : Nat.Prime 13) hN.ne').mp h13dvd
  have he13 : N.factorization 13 ≠ 2 := by
    intro he13
    have h := divides [(7, 25), (13, 5)] (by decide) (by decide) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [he7, sigmaBiunitary_prime_pow_two 7 (by decide)]
        decide
      · rw [he13, sigmaBiunitary_prime_pow_two 13 (by decide)]
        decide)
    norm_num only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Prod.snd, mul_one] at h
    have hd : 125 ∣ N := (by decide : Nat.Coprime 125 3).dvd_of_dvd_mul_left (hσ ▸ h)
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization (k := 3)
      (by decide : Nat.Prime 5) hN.ne').mp hd
    omega
  have h5 : (sigmaBiunitary (5 ^ N.factorization 5) : ℚ) /
      (5 : ℚ) ^ N.factorization 5 = 26 / 25 := by
    rw [he5, sigmaBiunitary_prime_pow_two 5 (by decide)]
    norm_num
  have h13 : (14 / 13 : ℚ) ≤ (sigmaBiunitary (13 ^ N.factorization 13) : ℚ) /
      (13 : ℚ) ^ N.factorization 13 := by
    convert (sigmaBiunitary_prime_pow_div_ge 13 (N.factorization 13)
      (by decide) h13pos).2.1 he13 using 1
    norm_num
  have h := bound [(2, 119 / 64), (3, 1066 / 729), (7, 50 / 49), (5, 26 / 25), (13, 14 / 13)]
    (by decide) (by decide) (by norm_num [List.mem_cons]) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h2.ge
      · exact h3'
      · exact h7.ge
      · exact h5.ge
      · exact h13)
  norm_num at h

/-- **No biunitary triperfect number has $3$-exponent $3$ and $2$-exponent at least $7$.** Let
$N$ be a positive integer with $\sigma^{**}(N) = 3N$, where $\sigma^{**}$ is the biunitary divisor
sum, and let $e$ and $f$ be the exponents of $2$ and $3$ in the prime factorization of $N$. If
$f \ge 3$, then $e \ge 7$ and $f = 3$ do not both hold.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 12 (`jis-2025-25.4.5-lem-12`). -/
public theorem not_seven_le_and_factorization_three_eq_three (N : ℕ) (hN : 0 < N)
    (hσ : sigmaBiunitary N = 3 * N) (hf : 3 ≤ N.factorization 3) :
    ¬ (7 ≤ N.factorization 2 ∧ N.factorization 3 = 3) := by
  rintro ⟨he, hf3le⟩
  have hf3 : N.factorization 3 = 3 := le_antisymm hf3le.le hf
  have h2 : (495 / 256 : ℚ) ≤ (sigmaBiunitary (2 ^ N.factorization 2) : ℚ) /
      (2 : ℚ) ^ N.factorization 2 := by
    have h := (sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le 2 4 _
      Nat.prime_two (by decide) (by simpa using he)).1
    rw [sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_two _ (by decide)] at h
    norm_num [Finset.sum_range_succ] at h ⊢
    exact h
  have hσ3 : sigmaBiunitary (3 ^ N.factorization 3) = 40 := by
    rw [hf3, show (3 : ℕ) ^ 3 = 27 by decide, sigmaBiunitary_twentySeven]
  have h3 : (sigmaBiunitary (3 ^ N.factorization 3) : ℚ) /
      (3 : ℚ) ^ N.factorization 3 = 40 / 27 := by
    rw [hσ3, hf3]
    norm_num
  have bound := sigmaBiunitary_ratio_list_bound N hN.ne' hσ
  have divides := sigmaBiunitary_divisibility_list N hN.ne'
  have force {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
      (hd : q ∣ sigmaBiunitary (p ^ N.factorization p)) : 0 < N.factorization q :=
    hq.factorization_pos_of_dvd hN.ne'
      (prime_dvd_of_sigmaBiunitary_prime_pow N p q hN.ne' hσ hp hq hq3 hd)
  have h5p : Nat.Prime 5 := by decide
  have h13p : Nat.Prime 13 := by decide
  have h17p : Nat.Prime 17 := by decide
  have he5 : N.factorization 5 = 2 := by
    by_contra hne
    have h5pos := force Nat.prime_three h5p (by decide) (by rw [hσ3]; decide)
    have h5 := (sigmaBiunitary_prime_pow_div_ge 5 _ h5p h5pos).2.1 hne
    have h := bound [(2, 495 / 256), (3, 40 / 27), (5, 6 / 5)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact h2
        · exact h3.ge
        · convert h5 using 1; norm_num)
    norm_num at h
  have hσ5 : sigmaBiunitary (5 ^ N.factorization 5) = 26 := by
    rw [he5, show (5 : ℕ) ^ 2 = 25 by decide, sigmaBiunitary_twentyFive]
  have h5 : (sigmaBiunitary (5 ^ N.factorization 5) : ℚ) /
      (5 : ℚ) ^ N.factorization 5 = 26 / 25 := by
    rw [hσ5, he5]
    norm_num
  have he13 : N.factorization 13 = 2 := by
    by_contra hne
    have h13pos := force h5p h13p (by decide) (by rw [hσ5]; decide)
    have h13 := (sigmaBiunitary_prime_pow_div_ge 13 _ h13p h13pos).2.1 hne
    have h := bound [(2, 495 / 256), (3, 40 / 27), (5, 26 / 25), (13, 14 / 13)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h2
        · exact h3.ge
        · exact h5.ge
        · convert h13 using 1; norm_num)
    norm_num at h
  have hσ13 : sigmaBiunitary (13 ^ N.factorization 13) = 170 := by
    rw [he13, show (13 : ℕ) ^ 2 = 169 by decide, sigmaBiunitary_oneSixtyNine]
  have h13 : (sigmaBiunitary (13 ^ N.factorization 13) : ℚ) /
      (13 : ℚ) ^ N.factorization 13 = 170 / 169 := by
    rw [hσ13, he13]
    norm_num
  have he17 : N.factorization 17 = 2 := by
    by_contra hne
    have h17pos := force h13p h17p (by decide) (by rw [hσ13]; decide)
    have h17 := (sigmaBiunitary_prime_pow_div_ge 17 _ h17p h17pos).2.1 hne
    have h := bound [(2, 495 / 256), (3, 40 / 27), (5, 26 / 25), (13, 170 / 169), (17, 18 / 17)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact h2
        · exact h3.ge
        · exact h5.ge
        · exact h13.ge
        · convert h17 using 1; norm_num)
    norm_num at h
  have hσ17 : sigmaBiunitary (17 ^ N.factorization 17) = 290 := by
    rw [he17, sigmaBiunitary_prime_pow_eq_mul_sum h17p _ (by decide)]
    norm_num [Finset.sum_range_succ]
  have h : 125 ∣ sigmaBiunitary N := by
    simpa using divides [(3, 5), (13, 5), (17, 5)] (by decide) (by decide) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hσ3]
        decide
      · rw [hσ13]
        decide
      · rw [hσ17]
        decide)
  have hd : 125 ∣ N := (by decide : Nat.Coprime 125 3).dvd_of_dvd_mul_left (hσ ▸ h)
  have hle := (h5p.pow_dvd_iff_le_factorization (k := 3) hN.ne').mp hd
  omega

private theorem exists_prime_ge_seven_dvd_sigmaBiunitary_prime_pow_aux {p g : ℕ}
    (hp : p.Prime) (hodd : p ≠ 2) (hg : 4 ≤ g) :
    ∃ q, q.Prime ∧ q ∣ sigmaBiunitary (p ^ g) ∧ 7 ≤ q := by
  have hu : 3 ≤ g / 2 + 1 := by omega
  obtain ⟨q, hq, hmod⟩ := exists_primitivePrimeDivisor_pow_add_one p (g / 2 + 1)
    hp.two_le (by omega) (fun h => hodd h.1) (fun h => (by omega : g / 2 + 1 ≠ 1) h.1)
  have hdvd1 : q ∣ p ^ (g / 2 + 1) + 1 := by exact_mod_cast hq.dvd
  have hdvd : q ∣ sigmaBiunitary (p ^ g) :=
    hdvd1.trans (pow_add_one_dvd_sum hp g (by omega))
  have hge := le_of_mod_eq_one hq.prime hmod
  exact ⟨q, hq.prime, hdvd, by omega⟩

private theorem exists_prime_gt_five_dvd_sigmaBiunitary_five_pow {g : ℕ} (hg : 2 ≤ g) :
    ∃ q, q.Prime ∧ q ∣ sigmaBiunitary (5 ^ g) ∧ 5 < q := by
  have hu : 2 ≤ g / 2 + 1 := by omega
  obtain ⟨q, hq, hmod⟩ := exists_primitivePrimeDivisor_pow_add_one 5 (g / 2 + 1)
    (by decide) (by omega) (fun h => (by decide : (5 : ℕ) ≠ 2) h.1)
    (fun h => (by omega : g / 2 + 1 ≠ 1) h.1)
  have hdvd1 : q ∣ 5 ^ (g / 2 + 1) + 1 := by exact_mod_cast hq.dvd
  have hdvd : q ∣ sigmaBiunitary (5 ^ g) :=
    hdvd1.trans (pow_add_one_dvd_sum (by decide) g (by omega))
  have hge := le_of_mod_eq_one hq.prime hmod
  have hq5 : 5 ≤ q := by omega
  have hqne : q ≠ 5 := by
    intro hqq
    have hmod5 := sigmaBiunitary_prime_pow_mod (by decide : Nat.Prime 5) (by omega : 1 ≤ g)
    rw [hqq] at hdvd
    omega
  exact ⟨q, hq.prime, hdvd, by omega⟩

private theorem sigmaBiunitary_thirteen_cubed : sigmaBiunitary (13 ^ 3) = 2380 := by
  rw [sigmaBiunitary_prime_pow_eq_sum (by decide) (by decide)]
  decide

private theorem exists_prime_dvd_sigmaBiunitary_thirteen_pow {g : ℕ} (hg : 1 ≤ g) :
    ∃ q, q.Prime ∧ q ∣ sigmaBiunitary (13 ^ g) ∧ q ∉ ({2, 3, 5, 13} : Finset ℕ) := by
  rcases eq_or_ne g 1 with rfl | h1
  · refine ⟨7, by decide, ?_, by decide⟩
    simp only [pow_one]
    rw [sigmaBiunitary_thirteen]
    decide
  rcases eq_or_ne g 2 with rfl | h2
  · refine ⟨17, by decide, ?_, by decide⟩
    have h169 : (13 : ℕ) ^ 2 = 169 := by decide
    rw [h169, sigmaBiunitary_oneSixtyNine]
    decide
  rcases eq_or_ne g 3 with rfl | h3
  · refine ⟨7, by decide, ?_, by decide⟩
    rw [sigmaBiunitary_thirteen_cubed]
    decide
  · have hg4 : 4 ≤ g := by omega
    obtain ⟨q, hqprime, hdvd, hq7⟩ :=
      exists_prime_ge_seven_dvd_sigmaBiunitary_prime_pow_aux (p := 13) (by decide)
        (by decide) hg4
    have hq13 : q ≠ 13 := by
      intro hqq
      have hmod13 := sigmaBiunitary_prime_pow_mod (by decide : Nat.Prime 13)
        (by omega : 1 ≤ g)
      rw [hqq] at hdvd
      omega
    refine ⟨q, hqprime, hdvd, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by omega, by omega, by omega, hq13⟩

-- The two exceptional candidate primes have orders 40 and 21, respectively.
private theorem orderOf_thirteen_zmod_fortyOne : orderOf (13 : ZMod 41) = 40 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
  intro p hp hd
  rcases hp.dvd_mul.mp (show p ∣ 2 ^ 3 * 5 from hd) with h | h
  · have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    subst p
    decide
  · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
    subst p
    decide

private theorem orderOf_thirteen_zmod_fiveHundredFortySeven :
    orderOf (13 : ZMod 547) = 21 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
  intro p hp hd
  rcases hp.dvd_mul.mp (show p ∣ 3 * 7 from hd) with h | h
  · have hp3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    subst p
    decide
  · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h
    subst p
    decide

private theorem dvd_thirteen_pow_add_one_iff {p t : ℕ} :
    p ∣ 13 ^ t + 1 ↔ (13 : ZMod p) ^ t = -1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    eq_neg_iff_add_eq_zero]

private theorem not_dvd_twelve_of_prime_ne_two_ne_three {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) : ¬ p ∣ 12 := by
  intro hd
  rcases hp.dvd_mul.mp (show p ∣ 2 ^ 2 * 3 from hd) with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)

private theorem dvd_thirteen_geom_sum_iff {p s : ℕ} (hp : p.Prime) (hp12 : ¬ p ∣ 12) :
    p ∣ (∑ i ∈ range s, (13 : ℕ) ^ i) ↔ (13 : ZMod p) ^ s = 1 := by
  have hn : (∑ i ∈ range s, (13 : ℕ) ^ i) * 12 + 1 = 13 ^ s := geom_sum_mul_add 12 s
  have hsum : (↑(∑ i ∈ range s, (13 : ℕ) ^ i) : ZMod p) * 12 + 1 = 13 ^ s := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ZMod p)) hn
  have hprod : p ∣ (∑ i ∈ range s, (13 : ℕ) ^ i) * 12 ↔ (13 : ZMod p) ^ s = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, ← hsum, add_eq_right]
  exact ⟨fun h => hprod.mp (dvd_mul_of_dvd_left h _),
    fun h => (hp.dvd_mul.mp (hprod.mpr h)).resolve_right hp12⟩

private theorem dvd_thirteen_geom_sum_iff_of_cast_eq_one {p s : ℕ} (h : (13 : ZMod p) = 1) :
    p ∣ (∑ i ∈ range s, (13 : ℕ) ^ i) ↔ p ∣ s := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff s p]
  simp [Nat.cast_sum, h]

-- Primitive plus divisors exclude 2, 3 and 7. A factor 41 can be replaced by 14281.
private theorem exists_prime_dvd_thirteen_pow_add_one {t : ℕ} (ht : 2 ≤ t) :
    ∃ p, p.Prime ∧ p ∣ 13 ^ t + 1 ∧ p ∉ ({2, 3, 7, 41, 547} : Finset ℕ) := by
  obtain ⟨p, hp, hmod⟩ := exists_primitivePrimeDivisor_pow_add_one 13 t (by decide) (by omega)
    (fun h => (by decide : (13 : ℕ) ≠ 2) h.1) (fun h => (by omega : t ≠ 1) h.1)
  have hpdvd : p ∣ 13 ^ t + 1 := by exact_mod_cast hp.dvd
  have hge := le_of_mod_eq_one hp.prime hmod
  have hp7 : p ≠ 7 := by
    rintro rfl
    exact hp.not_dvd_of_lt (s := 1) (by decide) (by omega) (by decide)
  have hneg := dvd_thirteen_pow_add_one_iff.mp hpdvd
  have h2t : orderOf (13 : ZMod p) ∣ 2 * t :=
    orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, hneg, neg_one_sq])
  by_cases hp41 : p = 41
  · subst p
    rw [orderOf_thirteen_zmod_fortyOne] at h2t
    have hnot : ¬ 40 ∣ t := by
      rw [← orderOf_thirteen_zmod_fortyOne, orderOf_dvd_iff_pow_eq_one, hneg]
      decide
    have ht40 : t = 40 * (t / 40) + 20 := by omega
    refine ⟨14281, (by norm_num : Nat.Prime 14281), dvd_thirteen_pow_add_one_iff.mpr ?_, by decide⟩
    have hperiod : (13 : ZMod 14281) ^ 40 = 1 := by
      rw [show (13 : ZMod 14281) = ((13 : ℕ) : ZMod 14281) by rfl, ← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff' (13 ^ 40) 1 14281).mpr (by norm_num)
    conv_lhs => rw [ht40, pow_add, pow_mul]
    rw [hperiod, one_pow, one_mul]
    exact dvd_thirteen_pow_add_one_iff.mp (by norm_num : 14281 ∣ 13 ^ 20 + 1)
  · have hp547 : p ≠ 547 := by
      rintro rfl
      rw [orderOf_thirteen_zmod_fiveHundredFortySeven] at h2t
      have hd : 21 ∣ t := by omega
      rw [← orderOf_thirteen_zmod_fiveHundredFortySeven, orderOf_dvd_iff_pow_eq_one, hneg] at hd
      exact (by decide : (-1 : ZMod 547) ≠ 1) hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨p, hp.prime, hpdvd, by omega, by omega, hp7, hp41, hp547⟩

-- At an even index, the lower block inherits a divisor of 13^(s/2) + 1. At an odd
-- index divisible by 3, use 61; otherwise every prime of the lower block is allowed.
private theorem exists_prime_dvd_thirteen_geom_sum {s : ℕ} (hs : 3 ≤ s) :
    ∃ p, p.Prime ∧ p ∣ (∑ i ∈ range s, (13 : ℕ) ^ i) ∧
      p ∉ ({2, 3, 7, 41, 547} : Finset ℕ) := by
  by_cases he : Even s
  · obtain ⟨t, rfl⟩ := he
    obtain ⟨p, hp, hd, hgood⟩ := exists_prime_dvd_thirteen_pow_add_one (by omega : 2 ≤ t)
    have hne : p ≠ 2 ∧ p ≠ 3 :=
      ⟨fun h => hgood (by simp [h]), fun h => hgood (by simp [h])⟩
    refine ⟨p, hp, (dvd_thirteen_geom_sum_iff hp
      (not_dvd_twelve_of_prime_ne_two_ne_three hp hne.1 hne.2)).mpr ?_, hgood⟩
    rw [← two_mul, mul_comm, pow_mul, dvd_thirteen_pow_add_one_iff.mp hd, neg_one_sq]
  · have hodd := Nat.not_even_iff_odd.mp he
    by_cases h3 : 3 ∣ s
    · refine ⟨61, by decide, (dvd_thirteen_geom_sum_iff (by decide) (by decide)).mpr ?_,
        by decide⟩
      obtain ⟨k, rfl⟩ := h3
      rw [pow_mul, show (13 : ZMod 61) ^ 3 = 1 by decide, one_pow]
    · have hsum : (∑ i ∈ range s, (13 : ℕ) ^ i) ≠ 1 := by
        rw [show s = s - 1 + 1 by omega, Finset.sum_range_succ]
        have hp : 1 < (13 : ℕ) ^ (s - 1) := Nat.one_lt_pow (by omega) (by decide)
        omega
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hsum
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact hodd.not_two_dvd_nat ((dvd_thirteen_geom_sum_iff_of_cast_eq_one (by decide)).mp hd)
      have hp3 : p ≠ 3 := by
        rintro rfl
        exact h3 ((dvd_thirteen_geom_sum_iff_of_cast_eq_one (by decide)).mp hd)
      have hpow := (dvd_thirteen_geom_sum_iff hp
        (not_dvd_twelve_of_prime_ne_two_ne_three hp hp2 hp3)).mp hd
      have horder := orderOf_dvd_of_pow_eq_one hpow
      have hp7 : p ≠ 7 := by
        rintro rfl
        rw [orderOf_eq_prime (by decide : (13 : ZMod 7) ^ 2 = 1) (by decide)] at horder
        exact hodd.not_two_dvd_nat horder
      have hp41 : p ≠ 41 := by
        rintro rfl
        rw [orderOf_thirteen_zmod_fortyOne] at horder
        exact hodd.not_two_dvd_nat ((by decide : 2 ∣ 40).trans horder)
      have hp547 : p ≠ 547 := by
        rintro rfl
        rw [orderOf_thirteen_zmod_fiveHundredFortySeven] at horder
        exact h3 ((by decide : 3 ∣ 21).trans horder)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨p, hp, hd, hp2, hp3, hp7, hp41, hp547⟩

/-- **Two prime factors of the biunitary divisor sum of $13^g$.** For every integer $g \ge 2$, the
biunitary divisor sum $\sigma^{**}(13^g)$ has two distinct prime factors $q_1$ and $q_2$, neither
of which lies in $\{2, 3, 41, 547\}$.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 8 (IV) (`jis-2025-25.4.5-lem-8`). -/
public theorem exists_two_primes_dvd_sigmaBiunitary_thirteen_pow (g : ℕ) (hg : 2 ≤ g) :
    ∃ q₁ q₂, q₁ ≠ q₂ ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ∣ sigmaBiunitary (13 ^ g) ∧
      q₂ ∣ sigmaBiunitary (13 ^ g) ∧ q₁ ∉ ({2, 3, 41, 547} : Finset ℕ) ∧
      q₂ ∉ ({2, 3, 41, 547} : Finset ℕ) := by
  rcases (by omega : g = 2 ∨ g = 3 ∨ g = 4 ∨ 5 ≤ g) with rfl | rfl | rfl | h5
  · rw [show (13 : ℕ) ^ 2 = 169 by decide, sigmaBiunitary_oneSixtyNine]
    exact ⟨5, 17, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rw [sigmaBiunitary_thirteen_cubed]
    exact ⟨5, 7, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rw [sigmaBiunitary_prime_pow_eq_mul_sum (by decide : Nat.Prime 13) 4 (by decide)]
    refine ⟨7, 157, by decide, by decide, by decide, ?_, ?_, by decide, by decide⟩ <;>
      norm_num [Finset.sum_range_succ]
  · let t := g / 2 + 1
    let s := (g + 1) / 2
    obtain ⟨p, hp, hpdvd, hpgood⟩ := exists_prime_dvd_thirteen_pow_add_one
      (show 2 ≤ t by dsimp [t]; omega)
    obtain ⟨q, hq, hqdvd, hqgood⟩ := exists_prime_dvd_thirteen_geom_sum
      (show 3 ≤ s by dsimp [s]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpgood hqgood ⊢
    have hpq : p ≠ q := by
      rintro rfl
      have hpneg := dvd_thirteen_pow_add_one_iff.mp hpdvd
      have hpone := (dvd_thirteen_geom_sum_iff hp
        (not_dvd_twelve_of_prime_ne_two_ne_three hp hpgood.1 hpgood.2.1)).mp hqdvd
      have ht : t = s + (t - s) := by dsimp [s, t]; omega
      rw [ht, pow_add, hpone, one_mul] at hpneg
      have hd := dvd_thirteen_pow_add_one_iff.mpr hpneg
      have hd14 : p ∣ 14 := by
        rcases (show t - s = 0 ∨ t - s = 1 by dsimp [s, t]; omega) with h | h
        · rw [h, pow_zero] at hd
          exact hd.trans (by decide : 2 ∣ 14)
        · simpa only [h, pow_one] using hd
      rcases hp.dvd_mul.mp (show p ∣ 2 * 7 from hd14) with h | h
      · exact hpgood.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact hpgood.2.2.1 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h)
    rw [sigmaBiunitary_prime_pow_eq_mul_sum (by decide : Nat.Prime 13) g (by omega)]
    exact ⟨p, q, hpq, hp, hq, dvd_mul_of_dvd_left hpdvd _, dvd_mul_of_dvd_right hqdvd _,
      ⟨hpgood.1, hpgood.2.1, hpgood.2.2.2⟩, ⟨hqgood.1, hqgood.2.1, hqgood.2.2.2⟩⟩

private theorem exists_eq_prime_pow_mul {N p : ℕ} (hN : 0 < N) (hp : p.Prime) :
    ∃ m : ℕ, N = p ^ N.factorization p * m ∧ ¬ p ∣ m ∧ m ≠ 0 := by
  set e := N.factorization p with he
  have hpow : p ^ e ∣ N := (hp.pow_dvd_iff_le_factorization hN.ne').mpr (by omega)
  have hNeq : N = p ^ e * (N / p ^ e) := by
    conv_lhs => rw [← Nat.div_mul_cancel hpow]
    exact mul_comm _ _
  refine ⟨_, hNeq, ?_, ?_⟩
  · intro hpm
    obtain ⟨k, hk⟩ := hpm
    have hsucc : p ^ (e + 1) ∣ N := by
      refine ⟨k, ?_⟩
      rw [hNeq, hk, pow_succ]
      exact (mul_assoc _ _ _).symm
    have hle := (hp.pow_dvd_iff_le_factorization hN.ne').mp hsucc
    omega
  · intro hm0
    rw [hNeq, hm0, mul_zero] at hN
    omega

private theorem aux_e0 {N : ℕ} (hN : 0 < N) (hσ : sigmaBiunitary N = 3 * N)
    (hf : 3 ≤ N.factorization 3) (he : N.factorization 2 = 0) : False := by
  have h3pow : (3 : ℕ) ^ 3 ∣ N :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hN.ne').mpr hf
  have h27 : (3 : ℕ) ^ 3 = 27 := rfl
  rw [h27] at h3pow
  have hN1 : 1 < N := by
    obtain ⟨k, hk⟩ := h3pow
    omega
  have hoddN : Odd N := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2N
    have h21 : (2 : ℕ) ^ 1 ∣ N := by
      rw [pow_one]
      exact h2N
    have h1 := (Nat.prime_two.pow_dvd_iff_le_factorization hN.ne').mp h21
    omega
  have heven : Even (sigmaBiunitary N) := even_sigmaBiunitary_of_odd_pos hoddN hN1
  rw [hσ, even_iff_two_dvd] at heven
  have h2N : 2 ∣ N := (by decide : Nat.Coprime 2 3).dvd_of_dvd_mul_left heven
  exact hoddN.not_two_dvd_nat h2N

private theorem aux_e1 {N : ℕ} (hN : 0 < N) (hσ : sigmaBiunitary N = 3 * N)
    (hf : 3 ≤ N.factorization 3) (he : N.factorization 2 = 1) : False := by
  obtain ⟨M, hNM, h2M, hM0⟩ := exists_eq_prime_pow_mul hN Nat.prime_two
  rw [he, pow_one] at hNM
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
  have hcop2M : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr h2M
  have hσN : sigmaBiunitary N = 3 * sigmaBiunitary M := by
    rw [hNM, sigmaBiunitary_mul_of_coprime hcop2M, sigmaBiunitary_two]
  have hσM : sigmaBiunitary M = 2 * M := by
    rw [hσN, hNM] at hσ
    omega
  obtain ⟨m, hMm, h3m, hm0⟩ := exists_eq_prime_pow_mul hMpos Nat.prime_three
  have h3M : 3 ∣ M := by
    have h3pow : (3 : ℕ) ^ 3 ∣ N :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hN.ne').mpr hf
    have h27 : (3 : ℕ) ^ 3 = 27 := rfl
    rw [h27, hNM] at h3pow
    exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left
      ((by decide : (3 : ℕ) ∣ 27).trans h3pow)
  have hf'M : 1 ≤ M.factorization 3 := by
    have h31 : (3 : ℕ) ^ 1 ∣ M := by
      rw [pow_one]
      exact h3M
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hM0).mp h31
  have hcop3m : Nat.Coprime (3 ^ M.factorization 3) m :=
    ((Nat.prime_three.coprime_iff_not_dvd).mpr h3m).pow_left _
  have hσM2 : sigmaBiunitary M =
      sigmaBiunitary (3 ^ M.factorization 3) * sigmaBiunitary m := by
    conv_lhs => rw [hMm]
    exact sigmaBiunitary_mul_of_coprime hcop3m
  have hσ3pos : 0 < sigmaBiunitary (3 ^ M.factorization 3) := by
    apply sigmaBiunitary_pos
    have hpos : 0 < (3 : ℕ) ^ M.factorization 3 := pow_pos (by decide) _
    omega
  have hσmpos : 0 < sigmaBiunitary m := sigmaBiunitary_pos (Nat.pos_of_ne_zero hm0)
  have hv2 : (sigmaBiunitary (3 ^ M.factorization 3)).factorization 2 +
      (sigmaBiunitary m).factorization 2 = 1 := by
    have hfac := congrArg (fun F : ℕ →₀ ℕ => F 2)
      (Nat.factorization_mul hσ3pos.ne' hσmpos.ne')
    simp only [Finsupp.add_apply] at hfac
    rw [← hσM2, hσM] at hfac
    have h2Mfac : (2 * M).factorization 2 = 1 := by
      have hfac2 := congrArg (fun F : ℕ →₀ ℕ => F 2)
        (Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hM0)
      simp only [Finsupp.add_apply] at hfac2
      have h2fac : (2 : ℕ).factorization 2 = 1 := by
        have h := Nat.prime_two.factorization_pow (k := 1)
        have h1 : ((2 : ℕ) ^ 1).factorization 2 = 1 := by
          rw [h]
          simp
        rw [pow_one] at h1
        exact h1
      have hMfac : M.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2M
      rw [h2fac, hMfac, add_zero] at hfac2
      exact hfac2
    rw [h2Mfac] at hfac
    exact hfac.symm
  have h3odd : Odd (3 ^ M.factorization 3) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    have h23 : (2 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    exact (by decide : ¬ (2 : ℕ) ∣ 3) h23
  have h3gt1 : 1 < 3 ^ M.factorization 3 :=
    Nat.one_lt_pow (by omega : M.factorization 3 ≠ 0) (by decide : (1 : ℕ) < 3)
  have heven3 : Even (sigmaBiunitary (3 ^ M.factorization 3)) :=
    even_sigmaBiunitary_of_odd_pos h3odd h3gt1
  have hv3ge1 : 1 ≤ (sigmaBiunitary (3 ^ M.factorization 3)).factorization 2 := by
    have h2dvd : (2 : ℕ) ∣ sigmaBiunitary (3 ^ M.factorization 3) :=
      even_iff_two_dvd.mp heven3
    have h21 : (2 : ℕ) ^ 1 ∣ sigmaBiunitary (3 ^ M.factorization 3) := by
      rw [pow_one]
      exact h2dvd
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hσ3pos.ne').mp h21
  have hvm0 : (sigmaBiunitary m).factorization 2 = 0 := by omega
  have hmodd : Odd (sigmaBiunitary m) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2dvd
    have h21 : (2 : ℕ) ^ 1 ∣ sigmaBiunitary m := by
      rw [pow_one]
      exact h2dvd
    have h1 := (Nat.prime_two.pow_dvd_iff_le_factorization hσmpos.ne').mp h21
    omega
  rw [odd_sigmaBiunitary_iff m (Nat.pos_of_ne_zero hm0)] at hmodd
  obtain ⟨k, hmk⟩ := hmodd
  have hmM : m ∣ M := ⟨3 ^ M.factorization 3, hMm.trans (mul_comm _ _)⟩
  have h2m : ¬ 2 ∣ m := fun h => h2M (h.trans hmM)
  have hm1 : m = 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using hmk
    · exfalso
      have h2m' : 2 ∣ m := by
        rw [hmk]
        exact dvd_pow_self 2 (by omega : k ≠ 0)
      exact h2m h2m'
  have hM3 : M = 3 ^ M.factorization 3 := by
    conv_lhs => rw [hMm]
    rw [hm1, mul_one]
  have hσ3eq : sigmaBiunitary (3 ^ M.factorization 3) = 2 * 3 ^ M.factorization 3 := by
    rw [← hM3]
    exact hσM
  have hmod3 := sigmaBiunitary_prime_pow_mod Nat.prime_three hf'M
  rw [hσ3eq] at hmod3
  have h3dvd : (3 : ℕ) ∣ 2 * 3 ^ M.factorization 3 :=
    dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : M.factorization 3 ≠ 0)) 2
  omega

private theorem aux_e2 {N : ℕ} (hN : 0 < N) (hσ : sigmaBiunitary N = 3 * N)
    (hf : 3 ≤ N.factorization 3) (he : N.factorization 2 = 2) : False := by
  obtain ⟨M, hNM, h2M, hM0⟩ := exists_eq_prime_pow_mul hN Nat.prime_two
  rw [he] at hNM
  have h4 : (2 : ℕ) ^ 2 = 4 := rfl
  rw [h4] at hNM
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
  have hcop4M : Nat.Coprime 4 M := by
    have hbase : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr h2M
    have h4eq : (4 : ℕ) = 2 ^ 2 := rfl
    rw [h4eq]
    exact hbase.pow_left 2
  have hσN : sigmaBiunitary N = 5 * sigmaBiunitary M := by
    conv_lhs => rw [hNM]
    rw [sigmaBiunitary_mul_of_coprime hcop4M, sigmaBiunitary_four]
  have h5M : 5 ∣ M := by
    have heq : 5 * sigmaBiunitary M = 3 * N := by rw [← hσN, hσ]
    have h5N : (5 : ℕ) ∣ 3 * N := ⟨sigmaBiunitary M, heq.symm⟩
    have h5N' : (5 : ℕ) ∣ N := (by decide : Nat.Coprime 5 3).dvd_of_dvd_mul_left h5N
    rw [hNM] at h5N'
    exact (by decide : Nat.Coprime 5 4).dvd_of_dvd_mul_left h5N'
  obtain ⟨m, hMm, h3m, hm0⟩ := exists_eq_prime_pow_mul hMpos Nat.prime_three
  have h3M : 3 ∣ M := by
    have h3pow : (3 : ℕ) ^ 3 ∣ N :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hN.ne').mpr hf
    have h27 : (3 : ℕ) ^ 3 = 27 := rfl
    rw [h27, hNM] at h3pow
    exact (by decide : Nat.Coprime 3 4).dvd_of_dvd_mul_left
      ((by decide : (3 : ℕ) ∣ 27).trans h3pow)
  have hf'M : 1 ≤ M.factorization 3 := by
    have h31 : (3 : ℕ) ^ 1 ∣ M := by
      rw [pow_one]
      exact h3M
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hM0).mp h31
  have h5m : 5 ∣ m := by
    have h5Mm : (5 : ℕ) ∣ 3 ^ M.factorization 3 * m := by
      rw [← hMm]
      exact h5M
    have h53 : ¬ (5 : ℕ) ∣ 3 ^ M.factorization 3 := by
      intro h
      have h35 : (5 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide) h
      exact (by decide : ¬ (5 : ℕ) ∣ 3) h35
    rcases (Nat.prime_five.dvd_mul).mp h5Mm with h | h
    · exact absurd h h53
    · exact h
  have hm1 : 1 < m := by
    by_contra h
    have hle : m ≤ 1 := by omega
    have hm01 : m = 1 := by
      have hmpos := Nat.pos_of_ne_zero hm0
      omega
    rw [hm01] at h5m
    exact (by decide : ¬ (5 : ℕ) ∣ 1) h5m
  obtain ⟨R, hmR, h5R, hR0⟩ :=
    exists_eq_prime_pow_mul (Nat.pos_of_ne_zero hm0) Nat.prime_five
  have hg : 1 ≤ m.factorization 5 := by
    have h51 : (5 : ℕ) ^ 1 ∣ m := by
      rw [pow_one]
      exact h5m
    exact (Nat.prime_five.pow_dvd_iff_le_factorization hm0).mp h51
  have hmM : m ∣ M := ⟨3 ^ M.factorization 3, hMm.trans (mul_comm _ _)⟩
  have hRM : R ∣ m := ⟨5 ^ m.factorization 5, hmR.trans (mul_comm _ _)⟩
  have h2R : ¬ 2 ∣ R := fun h => h2M ((h.trans hRM).trans hmM)
  have h3R : ¬ 3 ∣ R := fun h => h3m (h.trans hRM)
  have hR1 : R = 1 := by
    by_contra hRne
    have hRgt1 : 1 < R := by
      have hRpos := Nat.pos_of_ne_zero hR0
      omega
    have hσM : sigmaBiunitary M =
        sigmaBiunitary (3 ^ M.factorization 3) * sigmaBiunitary m := by
      conv_lhs => rw [hMm]
      exact sigmaBiunitary_mul_of_coprime
        (((Nat.prime_three.coprime_iff_not_dvd).mpr h3m).pow_left _)
    have hσm : sigmaBiunitary m =
        sigmaBiunitary (5 ^ m.factorization 5) * sigmaBiunitary R := by
      conv_lhs => rw [hmR]
      exact sigmaBiunitary_mul_of_coprime
        (((Nat.prime_five.coprime_iff_not_dvd).mpr h5R).pow_left _)
    have he3 : Even (sigmaBiunitary (3 ^ M.factorization 3)) := by
      apply even_sigmaBiunitary_of_odd_pos
      · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2
        have h23 : (2 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
        exact (by decide : ¬ (2 : ℕ) ∣ 3) h23
      · exact Nat.one_lt_pow (by omega : M.factorization 3 ≠ 0) (by decide)
    have he5 : Even (sigmaBiunitary (5 ^ m.factorization 5)) := by
      apply even_sigmaBiunitary_of_odd_pos
      · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2
        have h25 : (2 : ℕ) ∣ 5 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
        exact (by decide : ¬ (2 : ℕ) ∣ 5) h25
      · exact Nat.one_lt_pow (by omega : m.factorization 5 ≠ 0) (by decide)
    have heR : Even (sigmaBiunitary R) := by
      apply even_sigmaBiunitary_of_odd_pos _ hRgt1
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact h2R
    have hdvd8 : 8 ∣ sigmaBiunitary N := by
      have e3 : (2 : ℕ) ∣ sigmaBiunitary (3 ^ M.factorization 3) :=
        even_iff_two_dvd.mp he3
      have e5 : (2 : ℕ) ∣ sigmaBiunitary (5 ^ m.factorization 5) :=
        even_iff_two_dvd.mp he5
      have eR : (2 : ℕ) ∣ sigmaBiunitary R := even_iff_two_dvd.mp heR
      have h8 : (8 : ℕ) ∣ sigmaBiunitary (3 ^ M.factorization 3) *
          (sigmaBiunitary (5 ^ m.factorization 5) * sigmaBiunitary R) := by
        have h8eq : (8 : ℕ) = 2 * 2 * 2 := rfl
        rw [h8eq, mul_assoc]
        exact mul_dvd_mul e3 (mul_dvd_mul e5 eR)
      have hσN' : sigmaBiunitary N = sigmaBiunitary 4 *
          (sigmaBiunitary (3 ^ M.factorization 3) *
            (sigmaBiunitary (5 ^ m.factorization 5) * sigmaBiunitary R)) := by
        conv_lhs => rw [hNM]
        rw [sigmaBiunitary_mul_of_coprime hcop4M, hσM, hσm]
      rw [hσN']
      exact dvd_mul_of_dvd_right h8 _
    rw [hσ] at hdvd8
    rw [hNM] at hdvd8
    have h2M' : 2 ∣ M := by omega
    exact h2M h2M'
  have hf'3 : 3 ≤ M.factorization 3 := by
    have h3pow : (3 : ℕ) ^ 3 ∣ N :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hN.ne').mpr hf
    have h27 : (3 : ℕ) ^ 3 = 27 := rfl
    rw [h27, hNM] at h3pow
    have h27M : (27 : ℕ) ∣ M := (by decide : Nat.Coprime 27 4).dvd_of_dvd_mul_left h3pow
    have h33M : (3 : ℕ) ^ 3 ∣ M := by
      have h273 : (27 : ℕ) = 3 ^ 3 := rfl
      rw [h273] at h27M
      exact h27M
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hM0).mp h33M
  have hNK : N = 3 ^ M.factorization 3 * (4 * 5 ^ m.factorization 5) := by
    conv_lhs => rw [hNM]
    conv_lhs => rw [hMm]
    conv_lhs => rw [hmR]
    rw [hR1, mul_one]
    ring
  have hcop3K : Nat.Coprime (3 ^ M.factorization 3) (4 * 5 ^ m.factorization 5) := by
    have hbase : Nat.Coprime 3 (4 * 5 ^ m.factorization 5) := by
      rw [Nat.prime_three.coprime_iff_not_dvd]
      intro h3
      rcases (Nat.prime_three.dvd_mul).mp h3 with h | h
      · exact (by decide : ¬ (3 : ℕ) ∣ 4) h
      · have h35 : (3 : ℕ) ∣ 5 := Nat.Prime.dvd_of_dvd_pow (by decide) h
        exact (by decide : ¬ (3 : ℕ) ∣ 5) h35
    exact hbase.pow_left _
  have hσ3dvd : sigmaBiunitary (3 ^ M.factorization 3) ∣ 3 * N := by
    have h := dvd_sigmaBiunitary_of_exact hcop3K
    rw [← hNK, hσ] at h
    exact h
  have hn3σ3 : ¬ (3 : ℕ) ∣ sigmaBiunitary (3 ^ M.factorization 3) := by
    intro h
    have hmod := sigmaBiunitary_prime_pow_mod Nat.prime_three hf'M
    omega
  have hcopσ3 : Nat.Coprime (sigmaBiunitary (3 ^ M.factorization 3)) 3 :=
    ((Nat.prime_three.coprime_iff_not_dvd).mpr hn3σ3).symm
  have hσ3dvd2 : sigmaBiunitary (3 ^ M.factorization 3) ∣ 4 * 5 ^ m.factorization 5 := by
    have h1 : sigmaBiunitary (3 ^ M.factorization 3) ∣ N :=
      hcopσ3.dvd_of_dvd_mul_left hσ3dvd
    rw [hNK] at h1
    have hcopσ3pow :
        Nat.Coprime (sigmaBiunitary (3 ^ M.factorization 3)) (3 ^ M.factorization 3) :=
      hcopσ3.pow_right _
    exact hcopσ3pow.dvd_of_dvd_mul_left h1
  have hf'eq3 : M.factorization 3 = 3 := by
    by_contra hne
    have hf4 : 4 ≤ M.factorization 3 := by omega
    obtain ⟨q, hqprime, hqdvd, hq7⟩ :=
      exists_prime_ge_seven_dvd_sigmaBiunitary_prime_pow_aux Nat.prime_three
        (by decide) hf4
    have hqdvd2 : q ∣ 4 * 5 ^ m.factorization 5 := hqdvd.trans hσ3dvd2
    rcases (hqprime.dvd_mul).mp hqdvd2 with h | h
    · have hq2 : q ∣ 2 := by
        have h4 : (4 : ℕ) = 2 ^ 2 := rfl
        rw [h4] at h
        exact Nat.Prime.dvd_of_dvd_pow hqprime h
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hq2
      have hq2' := hqprime.two_le
      omega
    · have hq5 : q ∣ 5 := Nat.Prime.dvd_of_dvd_pow hqprime h
      have hle := Nat.le_of_dvd (by decide : 0 < 5) hq5
      omega
  have hN108 : N = 108 * 5 ^ m.factorization 5 := by
    conv_lhs => rw [hNM]
    conv_lhs => rw [hMm]
    rw [hf'eq3]
    conv_lhs => rw [hmR]
    rw [hR1, mul_one]
    have h323 : (3 : ℕ) ^ 3 = 27 := rfl
    rw [h323]
    ring
  have hσ108 : sigmaBiunitary 108 = 200 := by
    have h108 : (108 : ℕ) = 4 * 27 := rfl
    rw [h108, sigmaBiunitary_mul_of_coprime
      (by decide : Nat.Coprime 4 27), sigmaBiunitary_four, sigmaBiunitary_twentySeven]
  have h200dvd : (200 : ℕ) ∣ 3 * N := by
    have hcop108 : Nat.Coprime 108 (5 ^ m.factorization 5) :=
      (((by decide : Nat.Coprime 5 108).pow_left _).symm)
    have h := dvd_sigmaBiunitary_of_exact hcop108
    rw [← hN108, hσ108, hσ] at h
    exact h
  have hg2 : 2 ≤ m.factorization 5 := by
    have h25 : (25 : ℕ) ∣ 3 * N := (by decide : (25 : ℕ) ∣ 200).trans h200dvd
    rw [hN108] at h25
    have h25a : (25 : ℕ) ∣ 108 * 5 ^ m.factorization 5 :=
      (by decide : Nat.Coprime 25 3).dvd_of_dvd_mul_left h25
    have h25b : (25 : ℕ) ∣ 5 ^ m.factorization 5 :=
      (by decide : Nat.Coprime 25 108).dvd_of_dvd_mul_left h25a
    have h52 : (5 : ℕ) ^ 2 ∣ 5 ^ m.factorization 5 := by
      have h252 : (25 : ℕ) = 5 ^ 2 := rfl
      rw [h252] at h25b
      exact h25b
    have hle := (Nat.prime_five.pow_dvd_iff_le_factorization
      (pow_ne_zero _ (by decide))).mp h52
    have hfac5 : (5 ^ m.factorization 5).factorization 5 = m.factorization 5 := by
      rw [Nat.prime_five.factorization_pow]
      simp
    rw [hfac5] at hle
    exact hle
  obtain ⟨q, hqprime, hqdvd, hqgt5⟩ :=
    exists_prime_gt_five_dvd_sigmaBiunitary_five_pow hg2
  have hσ5dvd : sigmaBiunitary (5 ^ m.factorization 5) ∣ 3 * N := by
    have hN5 : N = 5 ^ m.factorization 5 * 108 := by
      rw [hN108, mul_comm]
    have hcop5 : Nat.Coprime (5 ^ m.factorization 5) 108 :=
      (by decide : Nat.Coprime 5 108).pow_left _
    have h := dvd_sigmaBiunitary_of_exact hcop5
    rw [← hN5, hσ] at h
    exact h
  have hq3N : q ∣ 3 * N := hqdvd.trans hσ5dvd
  rw [hN108] at hq3N
  rcases (hqprime.dvd_mul).mp hq3N with h | h
  · have hle := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  · rcases (hqprime.dvd_mul).mp h with h | h
    · have h108eq : (108 : ℕ) = 4 * 27 := rfl
      rw [h108eq] at h
      rcases (hqprime.dvd_mul).mp h with h | h
      · have hq2 : q ∣ 2 := by
          have h4 : (4 : ℕ) = 2 ^ 2 := rfl
          rw [h4] at h
          exact Nat.Prime.dvd_of_dvd_pow hqprime h
        have hle := Nat.le_of_dvd (by decide : 0 < 2) hq2
        omega
      · have hq3 : q ∣ 3 := by
          have h27 : (27 : ℕ) = 3 ^ 3 := rfl
          rw [h27] at h
          exact Nat.Prime.dvd_of_dvd_pow hqprime h
        have hle := Nat.le_of_dvd (by decide : 0 < 3) hq3
        omega
    · have hq5 : q ∣ 5 := Nat.Prime.dvd_of_dvd_pow hqprime h
      have hle := Nat.le_of_dvd (by decide : 0 < 5) hq5
      omega

private theorem aux_e3 {N : ℕ} (hN : 0 < N) (hσ : sigmaBiunitary N = 3 * N)
    (hf : 3 ≤ N.factorization 3) (he : N.factorization 2 = 3) : False := by
  obtain ⟨M, hNM, h2M, hM0⟩ := exists_eq_prime_pow_mul hN Nat.prime_two
  rw [he] at hNM
  have h8 : (2 : ℕ) ^ 3 = 8 := rfl
  rw [h8] at hNM
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
  have hcop8M : Nat.Coprime 8 M := by
    have hbase : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr h2M
    have h8eq : (8 : ℕ) = 2 ^ 3 := rfl
    rw [h8eq]
    exact hbase.pow_left 3
  have hσN : sigmaBiunitary N = 15 * sigmaBiunitary M := by
    conv_lhs => rw [hNM]
    rw [sigmaBiunitary_mul_of_coprime hcop8M, sigmaBiunitary_eight]
  have h5M : 5 ∣ M := by
    have heq : 15 * sigmaBiunitary M = 3 * N := by rw [← hσN, hσ]
    have h5N : (5 : ℕ) ∣ 3 * N := ⟨3 * sigmaBiunitary M, by omega⟩
    have h5N' : (5 : ℕ) ∣ N := (by decide : Nat.Coprime 5 3).dvd_of_dvd_mul_left h5N
    rw [hNM] at h5N'
    exact (by decide : Nat.Coprime 5 8).dvd_of_dvd_mul_left h5N'
  obtain ⟨m, hMm, h3m, hm0⟩ := exists_eq_prime_pow_mul hMpos Nat.prime_three
  have h3M : 3 ∣ M := by
    have h3pow : (3 : ℕ) ^ 3 ∣ N :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hN.ne').mpr hf
    have h27 : (3 : ℕ) ^ 3 = 27 := rfl
    rw [h27, hNM] at h3pow
    exact (by decide : Nat.Coprime 3 8).dvd_of_dvd_mul_left
      ((by decide : (3 : ℕ) ∣ 27).trans h3pow)
  have hf'M : 1 ≤ M.factorization 3 := by
    have h31 : (3 : ℕ) ^ 1 ∣ M := by
      rw [pow_one]
      exact h3M
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hM0).mp h31
  have hf'3 : 3 ≤ M.factorization 3 := by
    have h3pow : (3 : ℕ) ^ 3 ∣ N :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hN.ne').mpr hf
    have h27 : (3 : ℕ) ^ 3 = 27 := rfl
    rw [h27, hNM] at h3pow
    have h27M : (27 : ℕ) ∣ M := (by decide : Nat.Coprime 27 8).dvd_of_dvd_mul_left h3pow
    have h33M : (3 : ℕ) ^ 3 ∣ M := by
      have h273 : (27 : ℕ) = 3 ^ 3 := rfl
      rw [h273] at h27M
      exact h27M
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hM0).mp h33M
  have h5m : 5 ∣ m := by
    have h5Mm : (5 : ℕ) ∣ 3 ^ M.factorization 3 * m := by
      rw [← hMm]
      exact h5M
    have h53 : ¬ (5 : ℕ) ∣ 3 ^ M.factorization 3 := by
      intro h
      have h35 : (5 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide) h
      exact (by decide : ¬ (5 : ℕ) ∣ 3) h35
    rcases (Nat.prime_five.dvd_mul).mp h5Mm with h | h
    · exact absurd h h53
    · exact h
  obtain ⟨R, hmR, h5R, hR0⟩ :=
    exists_eq_prime_pow_mul (Nat.pos_of_ne_zero hm0) Nat.prime_five
  have hg : 1 ≤ m.factorization 5 := by
    have h51 : (5 : ℕ) ^ 1 ∣ m := by
      rw [pow_one]
      exact h5m
    exact (Nat.prime_five.pow_dvd_iff_le_factorization hm0).mp h51
  have hmM : m ∣ M := ⟨3 ^ M.factorization 3, hMm.trans (mul_comm _ _)⟩
  have hRM : R ∣ m := ⟨5 ^ m.factorization 5, hmR.trans (mul_comm _ _)⟩
  have h2R : ¬ 2 ∣ R := fun h => h2M ((h.trans hRM).trans hmM)
  have h3R : ¬ 3 ∣ R := fun h => h3m (h.trans hRM)
  have hσM : sigmaBiunitary M =
      sigmaBiunitary (3 ^ M.factorization 3) * sigmaBiunitary m := by
    conv_lhs => rw [hMm]
    exact sigmaBiunitary_mul_of_coprime
      (((Nat.prime_three.coprime_iff_not_dvd).mpr h3m).pow_left _)
  have hσm : sigmaBiunitary m =
      sigmaBiunitary (5 ^ m.factorization 5) * sigmaBiunitary R := by
    conv_lhs => rw [hmR]
    exact sigmaBiunitary_mul_of_coprime
      (((Nat.prime_five.coprime_iff_not_dvd).mpr h5R).pow_left _)
  have hσN' : sigmaBiunitary N = 15 * (sigmaBiunitary (3 ^ M.factorization 3) *
      (sigmaBiunitary (5 ^ m.factorization 5) * sigmaBiunitary R)) := by
    conv_lhs => rw [hNM]
    rw [sigmaBiunitary_mul_of_coprime hcop8M, sigmaBiunitary_eight, hσM, hσm]
  have hNeqFull : N = 8 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R)) := by
    rw [hNM]
    congr 1
    conv_lhs => rw [hMm]
    exact congrArg _ hmR
  have hRge : R ≤ sigmaBiunitary R := sigmaBiunitary_ge_self (Nat.pos_of_ne_zero hR0)
  by_cases hg2 : m.factorization 5 = 2
  · have hσ25 : sigmaBiunitary (5 ^ m.factorization 5) = 26 := by
      rw [hg2]
      have h52 : (5 : ℕ) ^ 2 = 25 := rfl
      rw [h52]
      exact sigmaBiunitary_twentyFive
    have hN5 : N = 5 ^ m.factorization 5 * (8 * (3 ^ M.factorization 3 * R)) := by
      rw [hNeqFull]
      ring
    have hcop5K : Nat.Coprime (5 ^ m.factorization 5) (8 * (3 ^ M.factorization 3 * R)) := by
      have hbase : Nat.Coprime 5 (8 * (3 ^ M.factorization 3 * R)) := by
        rw [Nat.prime_five.coprime_iff_not_dvd]
        intro h5
        rcases (Nat.prime_five.dvd_mul).mp h5 with h | h
        · exact (by decide : ¬ (5 : ℕ) ∣ 8) h
        · rcases (Nat.prime_five.dvd_mul).mp h with h | h
          · have h53 : (5 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide) h
            exact (by decide : ¬ (5 : ℕ) ∣ 3) h53
          · exact h5R h
      exact hbase.pow_left _
    have hσ5dvd : sigmaBiunitary (5 ^ m.factorization 5) ∣ 3 * N := by
      have h := dvd_sigmaBiunitary_of_exact hcop5K
      rw [← hN5, hσ] at h
      exact h
    rw [hσ25] at hσ5dvd
    have h13N : 13 ∣ N := by
      have h13 : (13 : ℕ) ∣ 3 * N := (by decide : (13 : ℕ) ∣ 26).trans hσ5dvd
      exact (by decide : Nat.Coprime 13 3).dvd_of_dvd_mul_left h13
    have h13R : 13 ∣ R := by
      have h13Neq : (13 : ℕ) ∣ 8 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R)) := by
        rw [← hNeqFull]
        exact h13N
      have h138 : ¬ (13 : ℕ) ∣ 8 := by decide
      have h133 : ¬ (13 : ℕ) ∣ 3 ^ M.factorization 3 := by
        intro h
        have h313 : (13 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide) h
        exact (by decide : ¬ (13 : ℕ) ∣ 3) h313
      have h135 : ¬ (13 : ℕ) ∣ 5 ^ m.factorization 5 := by
        intro h
        have h515 : (13 : ℕ) ∣ 5 := Nat.Prime.dvd_of_dvd_pow (by decide) h
        exact (by decide : ¬ (13 : ℕ) ∣ 5) h515
      have hp13 : Nat.Prime 13 := by decide
      rcases (hp13.dvd_mul).mp h13Neq with h | h
      · exact absurd h h138
      · rcases (hp13.dvd_mul).mp h with h | h
        · exact absurd h h133
        · rcases (hp13.dvd_mul).mp h with h | h
          · exact absurd h h135
          · exact h
    obtain ⟨R', hRR', h13R', hR'0⟩ :=
      exists_eq_prime_pow_mul (Nat.pos_of_ne_zero hR0) (by decide : Nat.Prime 13)
    have he2 : 1 ≤ R.factorization 13 := by
      have h131 : (13 : ℕ) ^ 1 ∣ R := by
        rw [pow_one]
        exact h13R
      exact ((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization hR0).mp h131
    obtain ⟨p3, hp3prime, hp3dvd, hp3out⟩ :=
      exists_prime_dvd_sigmaBiunitary_thirteen_pow he2
    have hp3ne : p3 ≠ 2 ∧ p3 ≠ 3 ∧ p3 ≠ 5 ∧ p3 ≠ 13 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hp3out
    have hσ13dvd : sigmaBiunitary (13 ^ R.factorization 13) ∣ 3 * N := by
      have hN13 : N = 13 ^ R.factorization 13 *
          (8 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R'))) := by
        rw [hNeqFull]
        conv_lhs => rw [hRR']
        ring
      have hcop13 : Nat.Coprime (13 ^ R.factorization 13)
          (8 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R'))) := by
        have hbase : Nat.Coprime 13
            (8 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R'))) := by
          rw [(by decide : Nat.Prime 13).coprime_iff_not_dvd]
          intro h13
          have h138 : ¬ (13 : ℕ) ∣ 8 := by decide
          have h133 : ¬ (13 : ℕ) ∣ 3 ^ M.factorization 3 := by
            intro h
            have h313 : (13 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide) h
            exact (by decide : ¬ (13 : ℕ) ∣ 3) h313
          have h135 : ¬ (13 : ℕ) ∣ 5 ^ m.factorization 5 := by
            intro h
            have h515 : (13 : ℕ) ∣ 5 := Nat.Prime.dvd_of_dvd_pow (by decide) h
            exact (by decide : ¬ (13 : ℕ) ∣ 5) h515
          have hp13 : Nat.Prime 13 := by decide
          rcases (hp13.dvd_mul).mp h13 with h | h
          · exact absurd h h138
          · rcases (hp13.dvd_mul).mp h with h | h
            · exact absurd h h133
            · rcases (hp13.dvd_mul).mp h with h | h
              · exact absurd h h135
              · exact absurd h h13R'
        exact hbase.pow_left _
      have h := dvd_sigmaBiunitary_of_exact hcop13
      rw [← hN13, hσ] at h
      exact h
    have hp33N : p3 ∣ 3 * N := hp3dvd.trans hσ13dvd
    have hp3N : p3 ∣ N := by
      have hcop : Nat.Coprime p3 3 := by
        rw [hp3prime.coprime_iff_not_dvd]
        intro hdiv
        have hle := Nat.le_of_dvd (by decide : 0 < 3) hdiv
        have h2le := hp3prime.two_le
        omega
      exact hcop.dvd_of_dvd_mul_left hp33N
    have hp3R' : p3 ∣ R' := by
      have hNeqFull2 : N = 8 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 *
          (13 ^ R.factorization 13 * R'))) := by
        rw [hNeqFull]
        exact congrArg
          (fun X => 8 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * X))) hRR'
      have hp3Neq : p3 ∣ 8 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 *
          (13 ^ R.factorization 13 * R'))) := by
        rw [← hNeqFull2]
        exact hp3N
      have hp3n8 : ¬ p3 ∣ 8 := by
        intro h
        have h8 : (8 : ℕ) = 2 ^ 3 := rfl
        rw [h8] at h
        have h2 : p3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow hp3prime h
        rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | heq
        · have h2le := hp3prime.two_le
          omega
        · exact hp3ne.1 heq
      have hp3n3 : ¬ p3 ∣ 3 ^ M.factorization 3 := by
        intro h
        have h3 : p3 ∣ 3 := Nat.Prime.dvd_of_dvd_pow hp3prime h
        rcases (Nat.dvd_prime Nat.prime_three).mp h3 with h1 | heq
        · have h2le := hp3prime.two_le
          omega
        · exact hp3ne.2.1 heq
      have hp3n5 : ¬ p3 ∣ 5 ^ m.factorization 5 := by
        intro h
        have h5 : p3 ∣ 5 := Nat.Prime.dvd_of_dvd_pow hp3prime h
        rcases (Nat.dvd_prime Nat.prime_five).mp h5 with h1 | heq
        · have h2le := hp3prime.two_le
          omega
        · exact hp3ne.2.2.1 heq
      have hp3n13 : ¬ p3 ∣ 13 ^ R.factorization 13 := by
        intro h
        have h13 : p3 ∣ 13 := Nat.Prime.dvd_of_dvd_pow hp3prime h
        rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13 with h1 | heq
        · have h2le := hp3prime.two_le
          omega
        · exact hp3ne.2.2.2 heq
      rcases (hp3prime.dvd_mul).mp hp3Neq with h | h
      · exact absurd h hp3n8
      · rcases (hp3prime.dvd_mul).mp h with h | h
        · exact absurd h hp3n3
        · rcases (hp3prime.dvd_mul).mp h with h | h
          · exact absurd h hp3n5
          · rcases (hp3prime.dvd_mul).mp h with h | h
            · exact absurd h hp3n13
            · exact h
    obtain ⟨R'', hR'R'', hp3R'', hR''0⟩ :=
      exists_eq_prime_pow_mul (Nat.pos_of_ne_zero hR'0) hp3prime
    have he3 : 1 ≤ R'.factorization p3 := by
      have h1 : p3 ^ 1 ∣ R' := by
        rw [pow_one]
        exact hp3R'
      exact (hp3prime.pow_dvd_iff_le_factorization hR'0).mp h1
    have hσR : sigmaBiunitary R =
        sigmaBiunitary (13 ^ R.factorization 13) * sigmaBiunitary R' := by
      conv_lhs => rw [hRR']
      exact sigmaBiunitary_mul_of_coprime
        ((((by decide : Nat.Prime 13).coprime_iff_not_dvd).mpr h13R').pow_left _)
    have hσR' : sigmaBiunitary R' =
        sigmaBiunitary (p3 ^ R'.factorization p3) * sigmaBiunitary R'' := by
      conv_lhs => rw [hR'R'']
      exact sigmaBiunitary_mul_of_coprime
        (((hp3prime.coprime_iff_not_dvd).mpr hp3R'').pow_left _)
    have he13 : Even (sigmaBiunitary (13 ^ R.factorization 13)) := by
      apply even_sigmaBiunitary_of_odd_pos
      · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2
        have h213 : (2 : ℕ) ∣ 13 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
        exact (by decide : ¬ (2 : ℕ) ∣ 13) h213
      · exact Nat.one_lt_pow (by omega : R.factorization 13 ≠ 0)
          ((by decide : Nat.Prime 13).one_lt)
    have hep3 : Even (sigmaBiunitary (p3 ^ R'.factorization p3)) := by
      apply even_sigmaBiunitary_of_odd_pos
      · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2
        have h2p3 : (2 : ℕ) ∣ p3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
        rcases (Nat.dvd_prime hp3prime).mp h2p3 with h1 | heq
        · exact (by decide : (2 : ℕ) ≠ 1) h1
        · exact hp3ne.1 heq.symm
      · exact Nat.one_lt_pow (by omega : R'.factorization p3 ≠ 0) hp3prime.one_lt
    have he3' : Even (sigmaBiunitary (3 ^ M.factorization 3)) := by
      apply even_sigmaBiunitary_of_odd_pos
      · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2
        have h23 : (2 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
        exact (by decide : ¬ (2 : ℕ) ∣ 3) h23
      · exact Nat.one_lt_pow (by omega : M.factorization 3 ≠ 0) (by decide)
    have he5' : Even (sigmaBiunitary (5 ^ m.factorization 5)) := by
      apply even_sigmaBiunitary_of_odd_pos
      · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2
        have h25 : (2 : ℕ) ∣ 5 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
        exact (by decide : ¬ (2 : ℕ) ∣ 5) h25
      · exact Nat.one_lt_pow (by omega : m.factorization 5 ≠ 0) (by decide)
    have hσNfull : sigmaBiunitary N = sigmaBiunitary 8 *
        (sigmaBiunitary (3 ^ M.factorization 3) * (sigmaBiunitary (5 ^ m.factorization 5) *
          (sigmaBiunitary (13 ^ R.factorization 13) *
            (sigmaBiunitary (p3 ^ R'.factorization p3) * sigmaBiunitary R'')))) := by
      conv_lhs => rw [hNM]
      rw [sigmaBiunitary_mul_of_coprime hcop8M, hσM, hσm, hσR, hσR']
    have h16N : (16 : ℕ) ∣ sigmaBiunitary N := by
      have e3 : (2 : ℕ) ∣ sigmaBiunitary (3 ^ M.factorization 3) :=
        even_iff_two_dvd.mp he3'
      have e5 : (2 : ℕ) ∣ sigmaBiunitary (5 ^ m.factorization 5) :=
        even_iff_two_dvd.mp he5'
      have e13 : (2 : ℕ) ∣ sigmaBiunitary (13 ^ R.factorization 13) :=
        even_iff_two_dvd.mp he13
      have ep3 : (2 : ℕ) ∣ sigmaBiunitary (p3 ^ R'.factorization p3) :=
        even_iff_two_dvd.mp hep3
      have h16sub : (16 : ℕ) ∣ sigmaBiunitary (3 ^ M.factorization 3) *
          (sigmaBiunitary (5 ^ m.factorization 5) *
            (sigmaBiunitary (13 ^ R.factorization 13) *
              sigmaBiunitary (p3 ^ R'.factorization p3))) := by
        have h4a : (2 : ℕ) * 2 ∣ sigmaBiunitary (3 ^ M.factorization 3) *
            sigmaBiunitary (5 ^ m.factorization 5) := mul_dvd_mul e3 e5
        have h4b : (2 : ℕ) * 2 ∣ sigmaBiunitary (13 ^ R.factorization 13) *
            sigmaBiunitary (p3 ^ R'.factorization p3) := mul_dvd_mul e13 ep3
        have h16 : (2 * 2) * (2 * 2) ∣ (sigmaBiunitary (3 ^ M.factorization 3) *
            sigmaBiunitary (5 ^ m.factorization 5)) *
            (sigmaBiunitary (13 ^ R.factorization 13) *
              sigmaBiunitary (p3 ^ R'.factorization p3)) := mul_dvd_mul h4a h4b
        have e16 : ((2 : ℕ) * 2) * (2 * 2) = 16 := rfl
        have eS : (sigmaBiunitary (3 ^ M.factorization 3) *
            sigmaBiunitary (5 ^ m.factorization 5)) *
            (sigmaBiunitary (13 ^ R.factorization 13) *
              sigmaBiunitary (p3 ^ R'.factorization p3)) =
            sigmaBiunitary (3 ^ M.factorization 3) * (sigmaBiunitary (5 ^ m.factorization 5) *
              (sigmaBiunitary (13 ^ R.factorization 13) *
                sigmaBiunitary (p3 ^ R'.factorization p3))) := by ring
        rw [e16, eS] at h16
        exact h16
      have hform : sigmaBiunitary (3 ^ M.factorization 3) *
          (sigmaBiunitary (5 ^ m.factorization 5) * (sigmaBiunitary (13 ^ R.factorization 13) *
            (sigmaBiunitary (p3 ^ R'.factorization p3) * sigmaBiunitary R''))) =
          (sigmaBiunitary (3 ^ M.factorization 3) * (sigmaBiunitary (5 ^ m.factorization 5) *
            (sigmaBiunitary (13 ^ R.factorization 13) *
              sigmaBiunitary (p3 ^ R'.factorization p3)))) * sigmaBiunitary R'' := by
        ring
      rw [hσNfull, hform]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h16sub _) _
    have h16dvd : (16 : ℕ) ∣ 3 * N := by
      rw [← hσ]
      exact h16N
    have h16N' : (16 : ℕ) ∣ N := (by decide : Nat.Coprime 16 3).dvd_of_dvd_mul_left h16dvd
    have h24 : (2 : ℕ) ^ 4 ∣ N := by
      have h216 : (2 : ℕ) ^ 4 = 16 := rfl
      rw [h216]
      exact h16N'
    have h4le := (Nat.prime_two.pow_dvd_iff_le_factorization hN.ne').mp h24
    omega
  · have h81 : 112 * 3 ^ M.factorization 3 ≤
        81 * sigmaBiunitary (3 ^ M.factorization 3) := by
      have h := (sigmaBiunitary_prime_pow_div_ge 3 (M.factorization 3)
        Nat.prime_three (by omega : 0 < M.factorization 3)).2.2 hf'3
      have h112eq : (1 + 1 / ((3 : ℕ) : ℚ)) * (1 + 1 / ((3 : ℕ) : ℚ) ^ 3) = 112 / 81 := by
        norm_num
      rw [h112eq] at h
      have hpos81 : (0 : ℚ) < 81 := by norm_num
      have hpos3 : (0 : ℚ) < ((3 : ℕ) : ℚ) ^ M.factorization 3 := by positivity
      rw [div_le_div_iff₀ hpos81 hpos3] at h
      have h' : (112 : ℚ) * (3 : ℚ) ^ M.factorization 3 ≤
          81 * (sigmaBiunitary (3 ^ M.factorization 3) : ℚ) := by
        rw [mul_comm _ (81 : ℚ)] at h
        exact h
      exact_mod_cast h'
    have h6 : 6 * 5 ^ m.factorization 5 ≤
        5 * sigmaBiunitary (5 ^ m.factorization 5) := by
      have h := (sigmaBiunitary_prime_pow_div_ge 5 (m.factorization 5)
        Nat.prime_five (by omega : 0 < m.factorization 5)).2.1 hg2
      have h65eq : (1 : ℚ) + 1 / ((5 : ℕ) : ℚ) = 6 / 5 := by norm_num
      rw [h65eq] at h
      have hpos5 : (0 : ℚ) < 5 := by norm_num
      have hpos5p : (0 : ℚ) < ((5 : ℕ) : ℚ) ^ m.factorization 5 := by positivity
      rw [div_le_div_iff₀ hpos5 hpos5p] at h
      have h' : (6 : ℚ) * (5 : ℚ) ^ m.factorization 5 ≤
          5 * (sigmaBiunitary (5 ^ m.factorization 5) : ℚ) := by
        rw [mul_comm _ (5 : ℚ)] at h
        exact h
      exact_mod_cast h'
    have step1 : (112 * 3 ^ M.factorization 3) * (6 * 5 ^ m.factorization 5) * R ≤
        (81 * sigmaBiunitary (3 ^ M.factorization 3)) *
          (5 * sigmaBiunitary (5 ^ m.factorization 5)) * sigmaBiunitary R := by
      apply mul_le_mul _ hRge (by positivity) (by positivity)
      apply mul_le_mul h81 h6 (by positivity) (by positivity)
    have hfin : 405 * (24 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R))) <
        405 * (15 * (sigmaBiunitary (3 ^ M.factorization 3) *
          (sigmaBiunitary (5 ^ m.factorization 5) * sigmaBiunitary R))) := by
      have hpos : 0 < 3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R) := by
        positivity
      have h10080 : (9720 : ℕ) * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R)) <
          10080 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R)) := by
        have h360 : 0 < 360 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R)) := by
          positivity
        omega
      calc 405 * (24 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R)))
          = 9720 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R)) := by ring
        _ < 10080 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R)) := h10080
        _ = 15 * ((112 * 3 ^ M.factorization 3) * (6 * 5 ^ m.factorization 5) * R) := by
            ring
        _ ≤ 15 * ((81 * sigmaBiunitary (3 ^ M.factorization 3)) *
            (5 * sigmaBiunitary (5 ^ m.factorization 5)) * sigmaBiunitary R) :=
            Nat.mul_le_mul_left 15 step1
        _ = 405 * (15 * (sigmaBiunitary (3 ^ M.factorization 3) *
            (sigmaBiunitary (5 ^ m.factorization 5) * sigmaBiunitary R))) := by ring
    have hcancel : 24 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R)) <
        15 * (sigmaBiunitary (3 ^ M.factorization 3) *
          (sigmaBiunitary (5 ^ m.factorization 5) * sigmaBiunitary R)) :=
      lt_of_mul_lt_mul_left hfin (by decide)
    have hcontra : 3 * N < sigmaBiunitary N := by
      rw [hσN', hNeqFull]
      have heq : 3 * (8 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R))) =
          24 * (3 ^ M.factorization 3 * (5 ^ m.factorization 5 * R)) := by ring
      rw [heq]
      exact hcancel
    rw [hσ] at hcontra
    omega

/-- **Biunitary triperfect numbers divisible by $27$ are divisible by $16$.** Let $N$ be a
biunitary triperfect number, that is, a positive integer with $\sigma^{**}(N) = 3N$, where
$\sigma^{**}$ is the biunitary divisor sum. If $3^3$ divides $N$, then $2^4$ divides $N$.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 9 (`jis-2025-25.4.5-lem-9`). -/
public theorem four_le_factorization_two_of_biunitaryTriperfect (N : ℕ) (hN : 0 < N)
    (hσ : sigmaBiunitary N = 3 * N) (hf : 3 ≤ N.factorization 3) :
    4 ≤ N.factorization 2 := by
  by_contra h
  have hle : N.factorization 2 ≤ 3 := by omega
  rcases (by omega : N.factorization 2 = 0 ∨ N.factorization 2 = 1 ∨
    N.factorization 2 = 2 ∨ N.factorization 2 = 3) with h0 | h1 | h2 | h3
  · exact aux_e0 hN hσ hf h0
  · exact aux_e1 hN hσ hf h1
  · exact aux_e2 hN hσ hf h2
  · exact aux_e3 hN hσ hf h3


-- Lemma 3 at `p = 5`: for `g ≥ 3`, `σ**(5 ^ g) / 5 ^ g ≥ (1 + 1/5)(1 + 1/125) > 6/5`.
private theorem five_mul_sigmaBiunitary_five_pow_gt {g : ℕ} (hg : 3 ≤ g) :
    6 * 5 ^ g < 5 * sigmaBiunitary (5 ^ g) := by
  have hb := (sigmaBiunitary_prime_pow_div_ge 5 g (by decide) (by omega)).2.2 hg
  have hpos : (0 : ℚ) < (5 : ℚ) ^ g := by positivity
  push_cast at hb
  rw [le_div_iff₀ hpos] at hb
  have hlt : (6 : ℚ) * 5 ^ g < 5 * sigmaBiunitary (5 ^ g) := by linarith
  exact_mod_cast hlt

-- An odd `m` with `σ**(m) / m = 6/5` is `5`.
private theorem eq_five_of_sigmaBiunitary_ratio {m : ℕ} (hm : Odd m)
    (hs : 5 * sigmaBiunitary m = 6 * m) : m = 5 := by
  have hm0 : m ≠ 0 := fun h => Nat.not_odd_zero (h ▸ hm)
  have h5 : 5 ∣ m := (by decide : Nat.Coprime 5 6).dvd_of_dvd_mul_left
    (hs ▸ Nat.dvd_mul_right 5 (sigmaBiunitary m))
  let g := m.factorization 5
  let r := ordCompl[5] m
  have hg : 0 < g := (by decide : Nat.Prime 5).factorization_pos_of_dvd hm0 h5
  have hr0 : r ≠ 0 := (Nat.ordCompl_pos 5 hm0).ne'
  have hmr : 5 ^ g * r = m := Nat.ordProj_mul_ordCompl_eq_self m 5
  have hpr : (5 ^ g).Coprime r :=
    (Nat.coprime_ordCompl (by decide : Nat.Prime 5) hm0).pow_left g
  have hmul := sigmaBiunitary_mul_of_coprime hpr
  have hro : Odd r := Nat.Odd.of_mul_right (hmr ▸ hm)
  have hpo : Odd ((5 : ℕ) ^ g) := (by decide : Odd (5 : ℕ)).pow
  have hpe : Even (sigmaBiunitary (5 ^ g)) :=
    even_sigmaBiunitary_of_odd_pos hpo (Nat.one_lt_pow hg.ne' (by decide : 1 < (5 : ℕ)))
  have hr1 : r = 1 := by
    by_contra hr1
    have hre : Even (sigmaBiunitary r) := even_sigmaBiunitary_of_odd_pos hro
      (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hr0, hr1⟩)
    obtain ⟨a, ha⟩ := hpe
    obtain ⟨b, hb⟩ := hre
    have hmul' : sigmaBiunitary m = sigmaBiunitary (5 ^ g) * sigmaBiunitary r := by
      simpa only [hmr] using hmul
    have hme : Even (3 * m) := ⟨5 * a * b, by nlinarith [hmul']⟩
    exact (Nat.not_odd_iff_even.mpr
      ((Nat.even_mul.mp hme).resolve_left (by decide : ¬ Even (3 : ℕ)))) hm
  have hmp : m = 5 ^ g := by simpa only [hr1, mul_one] using hmr.symm
  have hsg : 5 * sigmaBiunitary (5 ^ g) = 6 * 5 ^ g := by simpa only [hmp] using hs
  have hgle : g ≤ 2 := by
    by_contra h
    have := five_mul_sigmaBiunitary_five_pow_gt (by omega : 3 ≤ g)
    omega
  have hg2 : g ≠ 2 := by
    intro h
    have h25 : 5 * sigmaBiunitary 25 = 6 * 25 := by
      simpa only [h, show (5 : ℕ) ^ 2 = 25 by decide] using hsg
    rw [sigmaBiunitary_twentyFive] at h25
    omega
  have hg1 : g = 1 := by omega
  simpa only [hg1, pow_one] using hmp

/-- **Biunitary triperfect numbers exactly divisible by $2^4$ and by $3^3$ or $3^4$.** Let $N$ be
a biunitary triperfect number, that is, a positive integer with $\sigma^{**}(N) = 3N$, where
$\sigma^{**}$ is the biunitary divisor sum. If the exact power of $2$ dividing $N$ is $2^4$ and the
exact power of $3$ dividing $N$ is $3^3$ or $3^4$, then $N = 2160$.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 14 (`jis-2025-25.4.5-lem-14`). -/
public theorem eq_2160_of_factorization_two_eq_four (N : ℕ) (hN : 0 < N)
    (hσ : sigmaBiunitary N = 3 * N) (hf : 3 ≤ N.factorization 3)
    (he : N.factorization 2 = 4) (hf4 : N.factorization 3 ≤ 4) : N = 2160 := by
  let a := ordCompl[2] N
  have ha0 : a ≠ 0 := (Nat.ordCompl_pos 2 hN.ne').ne'
  have hna : 16 * a = N := by
    simpa only [a, he, show (2 : ℕ) ^ 4 = 16 by decide] using
      Nat.ordProj_mul_ordCompl_eq_self N 2
  have ha2 : Nat.Coprime 16 a := by
    simpa only [show (2 : ℕ) ^ 4 = 16 by decide] using
      (Nat.coprime_ordCompl Nat.prime_two hN.ne').pow_left 4
  have hao : Odd a := Nat.not_even_iff_odd.mp
    (mt even_iff_two_dvd.mp (Nat.not_dvd_ordCompl Nat.prime_two hN.ne'))
  have ha3 : a.factorization 3 = N.factorization 3 := by
    dsimp only [a]
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (by decide : (3 : ℕ) ≠ 2)]
  have hsa := sigmaBiunitary_mul_of_coprime ha2
  rw [hna, sigmaBiunitary_sixteen, hσ] at hsa
  have hsa' : 27 * sigmaBiunitary a = 48 * a := by omega
  let m := ordCompl[3] a
  have hm0 : m ≠ 0 := (Nat.ordCompl_pos 3 ha0).ne'
  have ham : 3 ^ N.factorization 3 * m = a := by
    simpa only [m, ha3] using Nat.ordProj_mul_ordCompl_eq_self a 3
  have hmo : Odd m := Nat.Odd.of_mul_right (ham ▸ hao)
  have hm3 : (3 ^ N.factorization 3).Coprime m :=
    (Nat.coprime_ordCompl (by decide : Nat.Prime 3) ha0).pow_left _
  have hsm := sigmaBiunitary_mul_of_coprime hm3
  rw [ham] at hsm
  rw [hsm, ← ham] at hsa'
  have hcases : N.factorization 3 = 3 ∨ N.factorization 3 = 4 := by omega
  rcases hcases with h3 | h4
  · rw [h3, show (3 : ℕ) ^ 3 = 27 by decide, sigmaBiunitary_twentySeven] at hsa'
    have hm5 : m = 5 := eq_five_of_sigmaBiunitary_ratio hmo (by omega)
    rw [← hna, ← ham, h3, hm5]
    decide
  · rw [h4, show (3 : ℕ) ^ 4 = 81 by decide,
      show sigmaBiunitary 81 = 112 by decide] at hsa'
    have hratio : 7 * sigmaBiunitary m = 9 * m := by omega
    have hso : Odd (sigmaBiunitary m) := Nat.Odd.of_mul_right (by
      rw [hratio]
      exact (by decide : Odd (9 : ℕ)).mul hmo)
    have hm1 : m = 1 := by
      by_contra hm1
      exact Nat.not_even_iff_odd.mpr hso (even_sigmaBiunitary_of_odd_pos hmo (by omega))
    rw [hm1, sigmaBiunitary_one] at hratio
    omega

/-- **No biunitary triperfect number has $3$-exponent $4$ and $2$-exponent at least $7$.** Let
$N$ be a positive integer with $\sigma^{**}(N) = 3N$, where $\sigma^{**}$ is the biunitary divisor
sum, and let $e$ and $f$ be the exponents of $2$ and $3$ in the prime factorization of $N$. If
$f \ge 3$, then $e \ge 7$ and $f = 4$ do not both hold.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 13 (`jis-2025-25.4.5-lem-13`). -/
public theorem not_seven_le_and_factorization_three_eq_four (N : ℕ) (hN : 0 < N)
    (hσ : sigmaBiunitary N = 3 * N) (hf : 3 ≤ N.factorization 3) :
    ¬ (7 ≤ N.factorization 2 ∧ N.factorization 3 = 4) := by
  rintro ⟨he, hf4⟩
  have h2 : (495 / 256 : ℚ) ≤ (sigmaBiunitary (2 ^ N.factorization 2) : ℚ) /
      (2 : ℚ) ^ N.factorization 2 := by
    have h := (sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le 2 4 _
      Nat.prime_two (by decide) (by simpa using he)).1
    rw [sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_two _ (by decide)] at h
    norm_num [Finset.sum_range_succ] at h ⊢
    exact h
  have hσ3 : sigmaBiunitary (3 ^ N.factorization 3) = 112 := by
    have h := sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_three _
      (lt_of_lt_of_le (by decide : 0 < 3) hf)
    rw [hf4] at h ⊢
    norm_num [Finset.sum_range_succ] at h
    exact h
  have h3 : (sigmaBiunitary (3 ^ N.factorization 3) : ℚ) /
      (3 : ℚ) ^ N.factorization 3 = 112 / 81 := by
    rw [hσ3, hf4]
    norm_num
  have bound := sigmaBiunitary_ratio_list_bound N hN.ne' hσ
  have divides := sigmaBiunitary_divisibility_list N hN.ne'
  have hpos {p : ℕ} (hp : p.Prime) (hd : p ∣ N) : 0 < N.factorization p :=
    hp.factorization_pos_of_dvd hN.ne' hd
  have force {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
      (hd : q ∣ sigmaBiunitary (p ^ N.factorization p)) : q ∣ N :=
    prime_dvd_of_sigmaBiunitary_prime_pow N p q hN.ne' hσ hp hq hq3 hd
  have h7p : Nat.Prime 7 := by decide
  have h5p : Nat.Prime 5 := by decide
  have h13p : Nat.Prime 13 := by decide
  have he7 : N.factorization 7 = 2 := by
    by_contra hne
    have h7 := (sigmaBiunitary_prime_pow_div_ge 7 _ h7p
      (hpos h7p (force Nat.prime_three h7p (by decide) (by rw [hσ3]; decide)))).2.1 hne
    have h := bound [(2, 495 / 256), (3, 112 / 81), (7, 8 / 7)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact h2
        · exact h3.ge
        · convert h7 using 1; norm_num)
    norm_num at h
  have hσ7 : sigmaBiunitary (7 ^ N.factorization 7) = 50 := by
    rw [he7, sigmaBiunitary_prime_pow_eq_mul_sum h7p _ (by decide)]
    norm_num [Finset.sum_range_succ]
  have h7 : (sigmaBiunitary (7 ^ N.factorization 7) : ℚ) /
      (7 : ℚ) ^ N.factorization 7 = 50 / 49 := by
    rw [hσ7, he7]
    norm_num
  have he5 : N.factorization 5 = 2 := by
    by_contra hne
    have h5 := (sigmaBiunitary_prime_pow_div_ge 5 _ h5p
      (hpos h5p (force h7p h5p (by decide) (by rw [hσ7]; decide)))).2.1 hne
    have h := bound [(2, 495 / 256), (3, 112 / 81), (7, 50 / 49), (5, 6 / 5)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h2
        · exact h3.ge
        · exact h7.ge
        · convert h5 using 1; norm_num)
    norm_num at h
  have hσ5 : sigmaBiunitary (5 ^ N.factorization 5) = 26 := by
    rw [he5, show (5 : ℕ) ^ 2 = 25 by decide, sigmaBiunitary_twentyFive]
  have h5 : (sigmaBiunitary (5 ^ N.factorization 5) : ℚ) /
      (5 : ℚ) ^ N.factorization 5 = 26 / 25 := by
    rw [hσ5, he5]
    norm_num
  have he13 : N.factorization 13 = 2 := by
    by_contra hne
    have h13 := (sigmaBiunitary_prime_pow_div_ge 13 _ h13p
      (hpos h13p (force h5p h13p (by decide) (by rw [hσ5]; decide)))).2.1 hne
    have h := bound [(2, 495 / 256), (3, 112 / 81), (7, 50 / 49), (5, 26 / 25), (13, 14 / 13)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact h2
        · exact h3.ge
        · exact h7.ge
        · exact h5.ge
        · convert h13 using 1; norm_num)
    norm_num at h
  have hσ13 : sigmaBiunitary (13 ^ N.factorization 13) = 170 := by
    rw [he13, show (13 : ℕ) ^ 2 = 169 by decide, sigmaBiunitary_oneSixtyNine]
  have h : 125 ∣ sigmaBiunitary N := by
    simpa using divides [(7, 25), (13, 5)] (by decide) (by decide) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [hσ7]
        decide
      · rw [hσ13]
        decide)
  have hd : 125 ∣ N := (by decide : Nat.Coprime 125 3).dvd_of_dvd_mul_left (hσ ▸ h)
  have hle := (h5p.pow_dvd_iff_le_factorization (k := 3) hN.ne').mp hd
  omega

end MetaMathlibExt
