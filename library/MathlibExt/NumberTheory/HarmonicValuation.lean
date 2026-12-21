/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Positivity
import MathlibExt.Combinatorics.Enumerative.StirlingAscPochhammer
import MathlibExt.NumberTheory.Padics.PadicValRat

/-!
# The `2`-adic valuation of differences of harmonic numbers

Results from Tamás Lengyel, *On the 2-Adic Valuation of Differences of
Harmonic Numbers*, INTEGERS 24 (2024), Article A27, on `ν₂(H_n - H_m)`, where
`H_n = harmonic n`.

Everything rests on one formula, `padicValRat_two_harmonic_sub`: for `m ≤ n`,
`ν₂(H_n - H_m) = -max_{m < k ≤ n} ν₂(k)`, where the maximum is written
`(Finset.Ioc m n).sup (padicValNat 2)` and is `0` for `m = n`. As in
Mathlib's `padicValRat_two_harmonic`, it is proved by induction on `n`: for
`m < n` the maximum of `ν₂` over `(m, n]` is never `ν₂(n + 1)`
(`sup_Ioc_padicValNat_two_ne`), so at each step the valuation of the sum is
the minimum of the two valuations.

The maximum is then evaluated in two ways (for a prime `p`).

* `sup_Ioc_padicValNat_eq`: if `p ^ r * c` is the only multiple of `p ^ r` in
  `(m, n]`, then the maximum of `ν_p` over `(m, n]` is `r + ν_p(c)`. This
  gives Lemma 1, Corollary 1, Theorem 5 and both branches of Theorem 6.
* `le_sup_Ioc_padicValNat_iff`: for `m < n`, the maximum is at least `j`
  exactly when `⌊m / p^j⌋ < ⌊n / p^j⌋`. Two consecutive integers contain an
  even one, which gives Theorem 2. The maximum is `a` exactly when
  `p^(a+1) ⌊n / p^(a+1)⌋ ≤ m < p^a ⌊n / p^a⌋` (`sup_Ioc_padicValNat_eq_iff`),
  so for `p = 2` the number of `m < n` with maximum `a` is `2 ^ a` if bit `a`
  of `n` is set and `0` otherwise (`card_filter_sup_Ioc_padicValNat_two_eq`).
  This gives Theorem 3 and, summing over these fibers, Corollary 2.

Theorem 4, the recurrence for `weightedBinaryDigitSum`, is a computation with
binary digits (`Nat.testBit`).

For `1 ≤ k ≤ n`, the elementary symmetric sum of order `k` in `1, 1/2, …, 1/n`
is the coefficient of degree `k + 1` of the rising factorial of order `n + 1`, divided by `n!`.
Each product of `k` reciprocals has valuation at least `-k ⌊log₂ n⌋`, and the same lower bound
holds for the sum. Counting, for each power of `2`, how many selected denominators it can
divide gives the sharper lower bound in Lemma 2.

## Main results

* `padicValRat_two_harmonic_sub`: `ν₂(H_n - H_m) = -max_{m < k ≤ n} ν₂(k)`.
* `padicValRat_two_harmonic_sub_neg` (Theorem 2, Kürschák).
* `card_filter_padicValRat_two_harmonic_sub` (Theorem 3).
* `padicValRat_two_harmonic_two_mul_sub` (Lemma 1),
  `padicValRat_two_harmonic_pow_sub` (Corollary 1).
* `sum_padicValRat_two_harmonic_sub` (Corollary 2),
  `weightedBinaryDigitSum_recurrence` (Theorem 4).
* `padicValRat_two_harmonic_sub_pow` (Theorem 5),
  `padicValRat_two_harmonic_sub_piecewise` (Theorem 6, formula (3.1)).

* `harmonicElemSymm_self_eq_and_padicValRat_ge` (Section 4, preamble to Lemma 2 and (4.2)).
* `padicValRat_two_harmonicElemSymm_self_ge` (Lemma 2, equation (4.3)).

* `exists_padicValRat_two_harmonicElemSymm_self_eq` (Corollary 3): for every `k ≥ 1`,
  some `n ≥ k` attains equality in the logarithmic bound of Lemma 2.

## References

* Tamás Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
  Numbers*, INTEGERS 24 (2024), Article A27, pp. 1–10; for the elementary symmetric sums,
  Section 4, p. 7, the two displays before Lemma 2 (including (4.2)) and Lemma 2
  (equation (4.3)), and Corollary 3, p. 8.
  https://math.colgate.edu/~integers/y27/y27.pdf
* A. Z. Broder, *The r-Stirling numbers*, Discrete Mathematics 49 (1984), pp. 241–259,
  cited by Lengyel for the related r-Stirling numbers in Section 4.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics*, 2nd ed. (1994), §6.1,
  for the rising-factorial expansion used via `Nat.sum_stirlingFirst_mul_X_pow` in
  `MathlibExt.Combinatorics.Enumerative.StirlingAscPochhammer`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- The weighted binary digit sum `a(n) = ∑ aᵢ * 2^{aᵢ}`, summed over the
exponents `aᵢ` of the powers of `2` in the binary expansion of `n` (that is,
over the indices of the `1` bits of `n`).

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Corollary 2 and Theorem 4; the
first values `0, 0, 2, 2, 8, 8, 10, 10, 24, ...` are displayed there. -/
def weightedBinaryDigitSum (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (Nat.log 2 n + 1), if Nat.testBit n i then i * 2 ^ i else 0

/-- Characteristic value `a(2) = 2`.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Theorem 4 (displayed values). -/
theorem weightedBinaryDigitSum_two : weightedBinaryDigitSum 2 = 2 := by
  decide

/-- Characteristic value `a(4) = 8`.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Theorem 4 (displayed values). -/
theorem weightedBinaryDigitSum_four : weightedBinaryDigitSum 4 = 8 := by
  decide

/-! ### Binary digits -/

/-- A natural number `n < 2 ^ K` is the sum of the powers `2 ^ i`, `i < K`,
over its `1` bits. -/
theorem sum_range_testBit_two_pow {n K : ℕ} (h : n < 2 ^ K) :
    ∑ i ∈ Finset.range K, (if n.testBit i then 2 ^ i else 0) = n := by
  induction K generalizing n with
  | zero => simp_all
  | succ K ih =>
    have key : ∑ i ∈ Finset.range K,
        (if n.testBit (i + 1) then 2 ^ (i + 1) else 0) =
        2 * ∑ i ∈ Finset.range K, (if (n / 2).testBit i then 2 ^ i else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_add_one]
      split_ifs <;> ring
    rw [Finset.sum_range_succ', key, ih (by rw [pow_succ] at h; omega),
      Nat.testBit_zero]
    split_ifs with h0 <;> simp only [decide_eq_true_eq] at h0 <;> omega

/-- The sum defining `weightedBinaryDigitSum n` may be taken over the indices
below any `K` with `n < 2 ^ K`. -/
theorem weightedBinaryDigitSum_eq_sum_range {n K : ℕ} (h : n < 2 ^ K) :
    weightedBinaryDigitSum n =
      ∑ i ∈ Finset.range K, if n.testBit i then i * 2 ^ i else 0 := by
  have hext : ∀ {K K' : ℕ}, n < 2 ^ K → K ≤ K' →
      ∑ i ∈ Finset.range K', (if n.testBit i then i * 2 ^ i else 0) =
        ∑ i ∈ Finset.range K, (if n.testBit i then i * 2 ^ i else 0) := by
    intro K K' h hK
    refine (Finset.sum_subset (Finset.range_subset_range.2 hK)
      fun i _ hi => ?_).symm
    rw [Finset.mem_range, not_lt] at hi
    rw [Nat.testBit_eq_false_of_lt
      (h.trans_le (Nat.pow_le_pow_right two_pos hi))]
    rfl
  rw [weightedBinaryDigitSum,
    ← hext (Nat.lt_pow_succ_log_self one_lt_two n) (le_max_right K _),
    hext h (le_max_left K _)]

/-! ### The largest `p`-adic valuation in an interval -/

/-- The interval `(m, n]` contains a multiple of `d > 0` exactly when
`m / d < n / d`. -/
theorem exists_mem_Ioc_dvd_iff {d m n : ℕ} (hd : 0 < d) :
    (∃ k ∈ Finset.Ioc m n, d ∣ k) ↔ m / d < n / d := by
  constructor
  · rintro ⟨k, hk, c, rfl⟩
    rw [Finset.mem_Ioc] at hk
    have h1 : m / d < c :=
      (Nat.div_lt_iff_lt_mul hd).2 (by rw [mul_comm]; exact hk.1)
    have h2 : c ≤ n / d :=
      (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; exact hk.2)
    omega
  · intro h
    refine ⟨d * (n / d), Finset.mem_Ioc.2 ⟨?_, Nat.mul_div_le n d⟩,
      dvd_mul_right _ _⟩
    calc m < d * (m / d + 1) := Nat.lt_mul_div_succ m hd
      _ ≤ d * (n / d) := Nat.mul_le_mul_left _ h

/-- For a prime `p` and `m < n`, the largest `p`-adic valuation of an element
of `(m, n]` is at least `j` exactly when `m / p ^ j < n / p ^ j`, that is,
when `(m, n]` contains a multiple of `p ^ j`. -/
theorem le_sup_Ioc_padicValNat_iff {p m n j : ℕ} (hp : p.Prime) (h : m < n) :
    j ≤ (Finset.Ioc m n).sup (padicValNat p) ↔ m / p ^ j < n / p ^ j := by
  have := Fact.mk hp
  rw [← exists_mem_Ioc_dvd_iff (pow_pos hp.pos j),
    show padicValNat p = multiplicity p from funext fun _ => Nat.padicValNat_def]
  constructor
  · intro hj
    obtain ⟨k, hk, hsup⟩ :=
      Finset.exists_mem_eq_sup _ (Finset.nonempty_Ioc.2 h) (multiplicity p)
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ioc.1 hk).1; omega
    exact ⟨k, hk, (multiplicity_dvd_iff_le hk0).2 (hsup ▸ hj)⟩
  · rintro ⟨k, hk, hdvd⟩
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ioc.1 hk).1; omega
    exact ((multiplicity_dvd_iff_le hk0).1 hdvd).trans (Finset.le_sup hk)

/-- For a prime `p` and `m < n`, the largest `p`-adic valuation of an element
of `(m, n]` is `a` exactly when `p ^ (a + 1) * ⌊n / p ^ (a + 1)⌋ ≤ m` and
`m < p ^ a * ⌊n / p ^ a⌋`. -/
theorem sup_Ioc_padicValNat_eq_iff {p m n a : ℕ} (hp : p.Prime) (h : m < n) :
    (Finset.Ioc m n).sup (padicValNat p) = a ↔
      p ^ (a + 1) * (n / p ^ (a + 1)) ≤ m ∧ m < p ^ a * (n / p ^ a) := by
  rw [le_antisymm_iff, ← not_lt, Nat.lt_iff_add_one_le,
    le_sup_Ioc_padicValNat_iff hp h, le_sup_Ioc_padicValNat_iff hp h, not_lt,
    Nat.le_div_iff_mul_le (pow_pos hp.pos _),
    Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), mul_comm, mul_comm (n / p ^ a)]

/-- If `p ^ r * c` is the only multiple of `p ^ r` in `(m, n]` (that is,
`p ^ r * (c - 1) ≤ m < p ^ r * c ≤ n < p ^ r * (c + 1)`), then the largest
`p`-adic valuation of an element of `(m, n]` is `r + ν_p(c)`. -/
theorem sup_Ioc_padicValNat_eq {p m n r c : ℕ} (hp : p.Prime)
    (hlo : p ^ r * c ≤ m + p ^ r) (hm : m < p ^ r * c) (hn : p ^ r * c ≤ n)
    (hhi : n < p ^ r * c + p ^ r) :
    (Finset.Ioc m n).sup (padicValNat p) = r + padicValNat p c := by
  have := Fact.mk hp
  rw [show padicValNat p = multiplicity p from funext fun _ => Nat.padicValNat_def]
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  have hc : c ≠ 0 := by rintro rfl; simp at hm
  have hval : multiplicity p (p ^ r * c) = r + multiplicity p c := by
    rw [Nat.multiplicity_mul hpr.ne' hc, Nat.multiplicity_prime_pow]
  refine le_antisymm (Finset.sup_le fun k hk => ?_)
    (hval ▸ Finset.le_sup (Finset.mem_Ioc.2 ⟨hm, hn⟩))
  rw [Finset.mem_Ioc] at hk
  by_cases hkr : multiplicity p k < r
  · omega
  · obtain ⟨c', rfl⟩ := (multiplicity_dvd_iff_le (by omega)).2 (not_lt.1 hkr)
    have h1 : c < c' + 1 := by
      rw [← Nat.mul_lt_mul_left hpr, mul_add, mul_one]; omega
    have h2 : c' < c + 1 := by
      rw [← Nat.mul_lt_mul_left hpr, mul_add, mul_one]; omega
    rw [show c' = c by omega, hval]

/-- For `m < n`, the largest `2`-adic valuation of an element of `(m, n]` is
not `ν₂(n + 1)`: otherwise `(m, n + 1]` would contain two odd multiples of
`2 ^ ν₂(n + 1)` and hence a multiple of `2 ^ (ν₂(n + 1) + 1)` in `(m, n]`. -/
theorem sup_Ioc_padicValNat_two_ne {m n : ℕ} (h : m < n) :
    (Finset.Ioc m n).sup (padicValNat 2) ≠ padicValNat 2 (n + 1) := by
  rw [Nat.padicValNat_def]
  intro heq
  set j := multiplicity 2 (n + 1)
  have h1 := (le_sup_Ioc_padicValNat_iff Nat.prime_two h (j := j)).1 heq.ge
  have h2 := mt (le_sup_Ioc_padicValNat_iff Nat.prime_two h (j := j + 1)).2
    (by omega)
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h2
  have hd : 2 ^ j ∣ n + 1 := pow_multiplicity_dvd 2 (n + 1)
  have hnd : ¬ 2 ^ (j + 1) ∣ n + 1 :=
    pow_succ_multiplicity_not_dvd n.succ_ne_zero
  have hq := Nat.succ_div_of_dvd hd
  obtain ⟨t, ht⟩ := hd
  have ht' : (n + 1) / 2 ^ j = t := by
    rw [ht, Nat.mul_div_cancel_left _ (by positivity)]
  have hodd : t % 2 = 1 := by
    by_contra hc
    apply hnd
    rw [ht, pow_succ]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero (by omega))
  omega

/-- The number of `m < n` for which the largest `2`-adic valuation of an
element of `(m, n]` is `a` equals `2 ^ a` times bit `a` of `n`. -/
theorem card_filter_sup_Ioc_padicValNat_two_eq (n a : ℕ) :
    ((Finset.range n).filter
      (fun m => (Finset.Ioc m n).sup (padicValNat 2) = a)).card =
      2 ^ a * (n / 2 ^ a % 2) := by
  have hfilter : (Finset.range n).filter
      (fun m => (Finset.Ioc m n).sup (padicValNat 2) = a) =
      Finset.Ico (2 ^ (a + 1) * (n / 2 ^ (a + 1))) (2 ^ a * (n / 2 ^ a)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hmn, hsup⟩
      exact (sup_Ioc_padicValNat_eq_iff Nat.prime_two hmn).1 hsup
    · intro hm
      have hmn : m < n := hm.2.trans_le (Nat.mul_div_le n _)
      exact ⟨hmn, (sup_Ioc_padicValNat_eq_iff Nat.prime_two hmn).2 hm⟩
  rw [hfilter, Nat.card_Ico, pow_succ, ← Nat.div_div_eq_div_mul, mul_assoc,
    ← Nat.mul_sub]
  congr 1
  omega

/-- Summing the largest `2`-adic valuation of an element of `(m, n]` over
`m < n` gives the weighted binary digit sum of `n`. -/
theorem sum_range_sup_Ioc_padicValNat_two (n : ℕ) :
    ∑ m ∈ Finset.range n, (Finset.Ioc m n).sup (padicValNat 2) =
      weightedBinaryDigitSum n := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range (Nat.log 2 n + 1))
    (g := fun m => (Finset.Ioc m n).sup (padicValNat 2)),
    weightedBinaryDigitSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun m hm => (Finset.mem_filter.1 hm).2,
      Finset.sum_const, smul_eq_mul, card_filter_sup_Ioc_padicValNat_two_eq,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;>
      simp [h, mul_comm]
  · intro m _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.sup_le fun k hk =>
      (Nat.padicValNat_def.trans_le (multiplicity_le_nat_log k)).trans
        (Nat.log_mono_right (Finset.mem_Ioc.1 hk).2)

/-! ### The `2`-adic valuation of `H_n - H_m` -/

/-- The harmonic numbers are strictly increasing. -/
theorem harmonic_strictMono : StrictMono harmonic :=
  strictMono_nat_of_lt_succ fun n => by
    rw [harmonic_succ]
    exact lt_add_of_pos_right _ (by positivity)

/-- For `m ≤ n`, the `2`-adic valuation of `H_n - H_m` is minus the largest
`2`-adic valuation of an element of `(m, n]`. -/
theorem padicValRat_two_harmonic_sub (m n : ℕ) (h : m ≤ n) :
    padicValRat 2 (harmonic n - harmonic m) =
      -(((Finset.Ioc m n).sup (padicValNat 2) : ℕ) : ℤ) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [harmonic_succ, add_sub_right_comm,
      ← Finset.insert_Ioc_right_eq_Ioc_add_one hmn, Finset.sup_insert]
    rcases hmn.eq_or_lt with rfl | hlt
    · rw [sub_self, zero_add, padicValRat.inv, padicValRat.of_nat,
        Finset.Ioc_self, Finset.sup_empty]
      simp [Nat.padicValNat_def]
    have hx : 0 < harmonic n - harmonic m :=
      sub_pos.2 (harmonic_strictMono hlt)
    have hy : (0 : ℚ) < ((n + 1 : ℕ) : ℚ)⁻¹ := by positivity
    have hne : padicValRat 2 (harmonic n - harmonic m) ≠
        padicValRat 2 ((n + 1 : ℕ) : ℚ)⁻¹ := by
      rw [ih, padicValRat.inv, padicValRat.of_nat, ← Nat.padicValNat_def, Ne, neg_inj,
        Nat.cast_inj]
      exact sup_Ioc_padicValNat_two_ne hlt
    rw [padicValRat.add_eq_min (by positivity) hx.ne' hy.ne' hne, ih,
      padicValRat.inv, padicValRat.of_nat, ← Nat.padicValNat_def, min_neg_neg, ← Nat.cast_max,
      max_comm]

/-! ### Lengyel's results -/

/-- Kürschák's strengthening of Theisinger's theorem: for `0 ≤ m ≤ n - 2`
the difference `H_n - H_m` does not lie in the ring of `2`-adic integers.

For a rational number this is the statement that its `2`-adic valuation
`padicValRat 2` is negative; in particular `H_n - H_m ∉ ℤ`.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Theorem 2
(`integers-2024-A27-thm-2`).

Proves `Wanted` entry `padicValRat_two_harmonic_sub_neg`. -/
theorem padicValRat_two_harmonic_sub_neg (m n : ℕ)
    (h : m + 2 ≤ n) :
    padicValRat 2 (harmonic n - harmonic m) < 0 := by
  rw [padicValRat_two_harmonic_sub m n (by omega), neg_lt_zero, Nat.cast_pos,
    ← Nat.one_le_iff_ne_zero.trans Nat.pos_iff_ne_zero.symm,
    le_sup_Ioc_padicValNat_iff Nat.prime_two (by omega), pow_one]
  omega

/-- Fiber counts of the values `ν₂(H_n - H_m)`.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Theorem 3
(`integers-2024-A27-thm-3`): writing `n = ∑_{i=1}^{t} 2^{aᵢ}` in binary,
among the values `ν₂(H_n - H_m)` for `m = 0, 1, …, n - 1` exactly `2^{aᵢ}`
are equal to `-aᵢ`, for each exponent `aᵢ` occurring in the expansion.

The extracted statement truncates the refinement locating these values in
the intervals determined by the partial sums `Mⱼ`; only the fiber counts
stated in the first part are formalized here. Verified computationally with
exact rational arithmetic for `n < 40`.

Proves `Wanted` entry `card_filter_padicValRat_two_harmonic_sub`. -/
theorem card_filter_padicValRat_two_harmonic_sub (n a : ℕ)
    (ha : Nat.testBit n a = true) :
    ((Finset.range n).filter
      (fun m => padicValRat 2 (harmonic n - harmonic m) = -(a : ℤ))).card
      = 2 ^ a := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at ha
  rw [Finset.filter_congr fun m hm => by
      rw [padicValRat_two_harmonic_sub m n (Finset.mem_range.1 hm).le,
        neg_inj, Nat.cast_inj],
    card_filter_sup_Ioc_padicValNat_two_eq, ha, mul_one]

/-- Valuation of the difference `H_{2n} - H_n`.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Lemma 1
(`integers-2024-A27-lem-1`): for `n ≥ 1`,
`ν₂(H_{2n} - H_n) = -⌊log₂(2n)⌋`.

Proves `Wanted` entry `padicValRat_two_harmonic_two_mul_sub`. -/
theorem padicValRat_two_harmonic_two_mul_sub (n : ℕ)
    (hn : 1 ≤ n) :
    padicValRat 2 (harmonic (2 * n) - harmonic n) =
      -(Nat.log 2 (2 * n) : ℤ) := by
  have h1 := Nat.pow_log_le_self 2 (show 2 * n ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self one_lt_two (2 * n)
  rw [Nat.succ_eq_add_one, pow_succ] at h2
  rw [padicValRat_two_harmonic_sub n (2 * n) (by omega),
    sup_Ioc_padicValNat_eq (r := Nat.log 2 (2 * n)) (c := 1) Nat.prime_two
      (by omega) (by omega) (by omega) (by omega), Nat.padicValNat_def,
      multiplicity_one_right,
    add_zero]

/-- Valuation at powers of two.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Corollary 1
(`integers-2024-A27-cor-1`): if `n = 2^a` is a power of `2` then
`ν₂(H_n - H_{n-m}) = -a` for every `1 ≤ m ≤ n`.

Proves `Wanted` entry `padicValRat_two_harmonic_pow_sub`. -/
theorem padicValRat_two_harmonic_pow_sub (a m : ℕ)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ a) :
    padicValRat 2 (harmonic (2 ^ a) - harmonic (2 ^ a - m)) = -(a : ℤ) := by
  rw [padicValRat_two_harmonic_sub _ _ (Nat.sub_le _ _),
    sup_Ioc_padicValNat_eq (r := a) (c := 1) Nat.prime_two
      (by omega) (by omega) (by omega) (by omega), Nat.padicValNat_def,
      multiplicity_one_right,
    add_zero]

/-- Sum of valuations over all `m < n`.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Corollary 2
(`integers-2024-A27-cor-2`): `∑_{m=0}^{n-1} ν₂(H_n - H_m) = -a(n)`, where
`a(n) = weightedBinaryDigitSum n`.

The extracted statement flattens the displayed aggregation over `m`; the sum
reading used here (rather than a product of valuations) was verified
computationally with exact rational arithmetic for `n ≤ 16`.

Proves `Wanted` entry `sum_padicValRat_two_harmonic_sub`. -/
theorem sum_padicValRat_two_harmonic_sub (n : ℕ) :
    ∑ m ∈ Finset.range n, padicValRat 2 (harmonic n - harmonic m)
      = -(weightedBinaryDigitSum n : ℤ) := by
  rw [Finset.sum_congr rfl fun m hm =>
      padicValRat_two_harmonic_sub m n (Finset.mem_range.1 hm).le,
    Finset.sum_neg_distrib, ← Nat.cast_sum, sum_range_sup_Ioc_padicValNat_two]

/-- Recurrence for the weighted binary digit sum.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Theorem 4
(`integers-2024-A27-thm-4`): the weighted binary digit sum satisfies
`a(2n) = 2a(n) + 2n` and `a(2n + 1) = a(2n)`, with `a(0) = a(1) = 0`.

The two-variable generating-function claim in the same theorem is garbled in
the extraction and is not formalized.

Proves `Wanted` entry `weightedBinaryDigitSum_recurrence`. -/
theorem weightedBinaryDigitSum_recurrence (n : ℕ) :
    weightedBinaryDigitSum (2 * n) = 2 * weightedBinaryDigitSum n + 2 * n ∧
    weightedBinaryDigitSum (2 * n + 1) = weightedBinaryDigitSum (2 * n) := by
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have h2n : 2 * n < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have h2n1 : 2 * n + 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
  -- The bits of `2 * n` and `2 * n + 1` above bit `0` are the bits of `n`.
  have hshift : ∀ x, x / 2 = n →
      ∑ i ∈ Finset.range (n + 1), (if x.testBit i then i * 2 ^ i else 0) =
        ∑ i ∈ Finset.range n,
          (if n.testBit i then (i + 1) * 2 ^ (i + 1) else 0) := by
    intro x hx
    rw [Finset.sum_range_succ']
    simp only [Nat.testBit_add_one, hx, zero_mul, ite_self, add_zero]
  rw [weightedBinaryDigitSum_eq_sum_range h2n,
    weightedBinaryDigitSum_eq_sum_range h2n1,
    weightedBinaryDigitSum_eq_sum_range hn, hshift _ (by omega),
    hshift _ (by omega)]
  refine ⟨?_, rfl⟩
  calc
    _ = 2 * (∑ i ∈ Finset.range n, if n.testBit i then i * 2 ^ i else 0) +
        2 * (∑ i ∈ Finset.range n, if n.testBit i then 2 ^ i else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    _ = _ := by rw [sum_range_testBit_two_pow hn]

/-- Valuation for shifts by powers of two.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Theorem 5
(`integers-2024-A27-thm-5`): for `m = 2^r` with `1 ≤ m ≤ n`,
`ν₂(H_n - H_{n-m}) = -r - ν₂(⌊n / m⌋)`.

Proves `Wanted` entry `padicValRat_two_harmonic_sub_pow`. -/
theorem padicValRat_two_harmonic_sub_pow (r n : ℕ)
    (h : 2 ^ r ≤ n) :
    padicValRat 2 (harmonic n - harmonic (n - 2 ^ r))
      = -(r : ℤ) - ((n / 2 ^ r).factorization 2 : ℤ) := by
  have h1 := Nat.mul_div_le n (2 ^ r)
  have h2 := Nat.lt_mul_div_succ n (pow_pos two_pos r)
  rw [mul_add, mul_one] at h2
  rw [padicValRat_two_harmonic_sub _ _ (Nat.sub_le _ _),
    sup_Ioc_padicValNat_eq (r := r) (c := n / 2 ^ r) Nat.prime_two
      (by omega) (by omega) h1 (by omega),
    Nat.factorization_def _ Nat.prime_two, ← Nat.padicValNat_def]
  push_cast
  ring

/-- Piecewise valuation formula.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Theorem 6, formula (3.1)
(`integers-2024-A27-thm-6`): let `M = ⌈log₂(m + 1)⌉` and
`j = ⌊(n - m) / 2^M⌋`, where `1 ≤ m ≤ n`. Then `ν₂(H_n - H_{n-m}) = -M + 1`
when `2^M * j + m ≤ n ≤ 2^M * (j + 1) - 1`, and
`ν₂(H_n - H_{n-m}) = -M - ν₂(j + 1)` when
`2^M * (j + 1) ≤ n ≤ 2^M * (j + 1) + m - 1`.

The accompanying lower bound (3.2) is garbled in the extraction and is not
formalized. Both branches were verified computationally with exact rational
arithmetic for `m < 20`, `n < 45`.

Proves `Wanted` entry `padicValRat_two_harmonic_sub_piecewise`. -/
theorem padicValRat_two_harmonic_sub_piecewise (m n : ℕ)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (2 ^ (Nat.clog 2 (m + 1)) * ((n - m) / 2 ^ (Nat.clog 2 (m + 1))) + m ≤ n ∧
        n + 1 ≤
          2 ^ (Nat.clog 2 (m + 1)) * ((n - m) / 2 ^ (Nat.clog 2 (m + 1)) + 1) →
      padicValRat 2 (harmonic n - harmonic (n - m))
        = -(Nat.clog 2 (m + 1) : ℤ) + 1) ∧
    (2 ^ (Nat.clog 2 (m + 1)) * ((n - m) / 2 ^ (Nat.clog 2 (m + 1)) + 1) ≤
          n ∧
        n + 1 ≤
          2 ^ (Nat.clog 2 (m + 1)) *
            ((n - m) / 2 ^ (Nat.clog 2 (m + 1)) + 1) + m →
      padicValRat 2 (harmonic n - harmonic (n - m))
        = -(Nat.clog 2 (m + 1) : ℤ)
          - (((n - m) / 2 ^ (Nat.clog 2 (m + 1)) + 1).factorization 2 : ℤ))
    := by
  have hM1 := Nat.le_pow_clog one_lt_two (m + 1)
  have hM0 := Nat.clog_pos one_lt_two (show 1 < m + 1 by omega)
  have hM2 := Nat.pow_pred_clog_lt_self 2 (show 1 < m + 1 by omega)
  generalize Nat.clog 2 (m + 1) = M at hM1 hM0 hM2 ⊢
  have hj := Nat.mul_div_le (n - m) (2 ^ M)
  generalize (n - m) / 2 ^ M = j at hj ⊢
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [Nat.pred_succ] at hM2
  -- With `E = 2 ^ M'`, the window `(n - m, n]` has length `m ∈ [E, 2E)`.
  have hE : 2 ^ (M' + 1) = 2 ^ M' * 2 := pow_succ 2 M'
  have e1 : 2 ^ M' * (2 * j + 1) = 2 ^ (M' + 1) * j + 2 ^ M' := by
    rw [hE]; ring
  have e2 : 2 ^ (M' + 1) * (j + 1) = 2 ^ (M' + 1) * j + 2 ^ (M' + 1) := by
    ring
  rw [padicValRat_two_harmonic_sub _ _ (Nat.sub_le _ _)]
  constructor
  · -- The only multiple of `2 ^ M'` in the window is `2 ^ M' * (2 * j + 1)`.
    rintro ⟨h1, h2⟩
    rw [e2] at h2
    rw [sup_Ioc_padicValNat_eq (r := M') (c := 2 * j + 1) Nat.prime_two
      (by omega) (by omega) (by omega) (by omega),
      Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by omega)]
    push_cast
    ring
  · -- The only multiple of `2 ^ (M' + 1)` in the window is
    -- `2 ^ (M' + 1) * (j + 1)`.
    rintro ⟨h1, h2⟩
    rw [e2] at h1 h2
    rw [sup_Ioc_padicValNat_eq (r := M' + 1) (c := j + 1) Nat.prime_two
      (by omega) (by omega) (by omega) (by omega),
      Nat.factorization_def _ Nat.prime_two, ← Nat.padicValNat_def]
    push_cast
    ring

/-! ### Elementary symmetric sums of reciprocals -/

/-- `E_k(n, N)`: the `k`-th elementary symmetric function of the reciprocals
`1/i` with `n - N < i ≤ n` (the paper's `E_k(n, am)` with `N = am`).
Subtraction is on natural numbers, so `N > n` uses all denominators from `1` to `n`,
whereas `N = 0` gives an empty interval.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Section 4, equation (4.1). -/
public def harmonicElemSymm (n N k : ℕ) : ℚ :=
  ∑ s ∈ (Finset.Ioc (n - N) n).powersetCard k, ∏ i ∈ s, (1 / i : ℚ)

/-- **First elementary symmetric sum as a harmonic difference.** For natural numbers `n` and `N`,
`E₁(n, N) = H_n - H_{n-N}`, with subtraction truncated at zero in the lower index.

Source: Tamás Lengyel, *On the 2-Adic Valuation of Differences of Harmonic Numbers*, INTEGERS
24 (2024), Article A27, Section 4, p. 7, immediately after equation (4.1). -/
theorem harmonicElemSymm_one_eq_harmonic_sub (n N : ℕ) :
    harmonicElemSymm n N 1 = harmonic n - harmonic (n - N) := by
  have hsum (m n : ℕ) (hmn : m ≤ n) :
      ∑ i ∈ Finset.Ioc m n, (1 / i : ℚ) = harmonic n - harmonic m := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [Finset.sum_Ioc_succ_top hmn, ih, harmonic_succ, add_sub_right_comm, one_div]
  simpa [harmonicElemSymm, Finset.powersetCard_one] using hsum (n - N) n (Nat.sub_le _ _)

/-- `E_1(2, 2) = H_2 = 3/2` and `E_2(2, 2) = 1/2`.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Section 4 (`E_1(n, am) = H_n - H_{n-am}`). -/
public theorem harmonicElemSymm_two_two :
    harmonicElemSymm 2 2 1 = 3 / 2 ∧ harmonicElemSymm 2 2 2 = 1 / 2 := by
  constructor <;> decide +kernel

-- A nonpositive lower bound for every reciprocal product also bounds the sum.
private theorem le_padicValRat_two_harmonicElemSymm_self {n k : ℕ} {c : ℤ}
    (hc : c ≤ 0) (hbound : ∀ s ⊆ Finset.Ioc 0 n, s.card = k →
      c ≤ -(∑ i ∈ s, (multiplicity 2 i : ℤ))) :
    c ≤ padicValRat 2 (harmonicElemSymm n n k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let term (s : Finset ℕ) : ℚ := ∏ i ∈ s, (1 / i : ℚ)
  have hpos {s : Finset ℕ} (hs : s ⊆ Finset.Ioc 0 n) {i : ℕ} (hi : i ∈ s) :
      (0 : ℚ) < 1 / (i : ℚ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Ioc.mp (hs hi)).1)
  have hterm {s : Finset ℕ} (hs : s ∈ (Finset.Ioc 0 n).powersetCard k) :
      c ≤ padicValRat 2 (term s) := by
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    change c ≤ padicValRat 2 (∏ i ∈ s, (1 / i : ℚ))
    rw [padicValRat_finset_prod 2 s _ fun _ hi => (hpos hsub hi).ne']
    simpa only [one_div, padicValRat.inv, padicValRat.of_nat, Finset.sum_neg_distrib]
      using hbound s hsub hcard
  have hsum (S : Finset (Finset ℕ)) (hS : S ⊆ (Finset.Ioc 0 n).powersetCard k) :
      c ≤ padicValRat 2 (∑ s ∈ S, term s) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, padicValRat.zero] using hc
    | @insert s S hs ih =>
      have hs' := hS (Finset.mem_insert_self s S)
      have hS' : S ⊆ (Finset.Ioc 0 n).powersetCard k :=
        fun t ht => hS (Finset.mem_insert_of_mem ht)
      have hterm_pos t (ht : t ∈ (Finset.Ioc 0 n).powersetCard k) : 0 < term t :=
        Finset.prod_pos fun _ hi => hpos (Finset.mem_powersetCard.mp ht).1 hi
      have hne : term s + ∑ t ∈ S, term t ≠ 0 :=
        (add_pos_of_pos_of_nonneg (hterm_pos s hs')
          (Finset.sum_nonneg fun t ht => (hterm_pos t (hS' ht)).le)).ne'
      rw [Finset.sum_insert hs]
      exact (le_min (hterm hs') (ih hS')).trans (padicValRat.min_le_padicValRat_add hne)
  simpa only [harmonicElemSymm, Nat.sub_self] using hsum _ (fun _ hs => hs)

open Finset Polynomial in
-- Take the coefficient of degree `k + 1` after expanding the rising factorial.
private theorem stirlingFirst_succ_eq_sum_complements (n k : ℕ) (hkn : k ≤ n) :
    (Nat.stirlingFirst (n + 1) (k + 1) : ℚ) =
      ∑ s ∈ (Ioc 0 n).powersetCard k, ∏ i ∈ Ioc 0 n \ s, (i : ℚ) := by
  have hpoch (m : ℕ) : ascPochhammer ℚ (m + 1) =
      X * ∏ i ∈ Ioc 0 m, (X + C (i : ℚ)) := by
    induction m with
    | zero => simp [ascPochhammer_succ_right]
    | succ m ih =>
      rw [ascPochhammer_succ_right, ih, prod_Ioc_succ_top m.zero_le, ← mul_assoc, C_eq_natCast]
  calc
    _ = (ascPochhammer ℚ (n + 1)).coeff (k + 1) := by
      rw [← Nat.sum_stirlingFirst_mul_X_pow, finsetSum_coeff]
      simp [coeff_X_pow, mul_ite, hkn]
    _ = ∑ s ∈ (Ioc 0 n).powerset, if k = s.card then ∏ i ∈ Ioc 0 n \ s, (i : ℚ) else 0 := by
      rw [hpoch, coeff_X_mul, Finset.prod_add, finsetSum_coeff]
      refine sum_congr rfl fun s _ => ?_
      rw [prod_const, ← map_prod (C : ℚ →+* ℚ[X]), mul_comm, coeff_C_mul_X_pow]
    _ = _ := by rw [powersetCard_eq_filter, sum_filter]; simp only [eq_comm]

/-- For `1 ≤ k ≤ n`: `E_k(n, n) = |s(n + 1, k + 1)| / n!` (unsigned Stirling
numbers of the first kind) and the trivial bound
`ν₂(E_k(n, n)) ≥ -k ⌊log₂ n⌋` (4.2).

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Section 4 preamble to Lemma 2 (the corpus record
labelled Theorem 7). -/
theorem harmonicElemSymm_self_eq_and_padicValRat_ge (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    harmonicElemSymm n n k = (Nat.stirlingFirst (n + 1) (k + 1) : ℚ) / (n.factorial : ℚ) ∧
      -((k : ℤ) * Nat.log 2 n) ≤ padicValRat 2 (harmonicElemSymm n n k) := by
  have hi_pos {i : ℕ} (hi : i ∈ Finset.Ioc 0 n) : 0 < (i : ℚ) :=
    Nat.cast_pos.mpr (Finset.mem_Ioc.1 hi).1
  constructor
  · have hI : Finset.Ioc 0 n = Finset.Ico 1 (n + 1) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    have hfac : ∏ i ∈ Finset.Ioc 0 n, (i : ℚ) = (n.factorial : ℚ) := by
      rw [hI, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
    rw [eq_div_iff_mul_eq (by positivity : (n.factorial : ℚ) ≠ 0),
      stirlingFirst_succ_eq_sum_complements n k hkn, harmonicElemSymm, Nat.sub_self, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsub := (Finset.mem_powersetCard.1 hs).1
    have hne : (∏ i ∈ s, (i : ℚ)) ≠ 0 := (Finset.prod_pos fun i hi => hi_pos (hsub hi)).ne'
    rw [Finset.prod_div_distrib, Finset.prod_const_one, one_div, mul_comm, ← div_eq_mul_inv]
    exact ((eq_div_iff_mul_eq hne).2 ((Finset.prod_sdiff hsub).trans hfac)).symm
  · apply le_padicValRat_two_harmonicElemSymm_self
    · exact neg_nonpos.mpr (by positivity)
    · intro s hs hcard
      rw [← Finset.sum_neg_distrib]
      calc
        _ = ∑ _ ∈ s, -(Nat.log 2 n : ℤ) := by simp [hcard]
        _ ≤ _ := Finset.sum_le_sum fun i hi => by
          have hlog := (multiplicity_le_nat_log (p := 2) i).trans
            (Nat.log_mono_right (Finset.mem_Ioc.mp (hs hi)).2)
          exact neg_le_neg (by exact_mod_cast hlog)

open Finset in
-- Count the pairs `(a, j)` with `a ∈ s` and `j < f a`, first by `a`, then by `j`.
private theorem sum_eq_sum_card_filter_lt {α : Type*} (s : Finset α) (f : α → ℕ)
    {L : ℕ} (hf : ∀ a ∈ s, f a ≤ L) :
    ∑ a ∈ s, f a = ∑ j ∈ range L, (s.filter fun a => j < f a).card := by
  calc
    _ = ∑ a ∈ s, ∑ j ∈ range L, (if j < f a then 1 else 0 : ℕ) := by
      refine sum_congr rfl fun a ha => ?_
      have hfilter : (range L).filter (fun j => j < f a) = range (f a) := by
        ext j
        simp only [mem_filter, mem_range]
        exact and_iff_right_of_imp (fun h => h.trans_le (hf a ha))
      rw [sum_boole, hfilter, card_range, Nat.cast_id]
    _ = _ := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id]

open Finset in
-- At each power of two, bound the layer by both the number of slots and the number of multiples.
private theorem sum_multiplicity_two_le {s : Finset ℕ} {n k : ℕ}
    (hs : s ⊆ Ioc 0 n) (hcard : s.card = k) :
    ∑ i ∈ s, multiplicity 2 i ≤ ∑ i ∈ Icc 1 k, (Nat.log 2 n - Nat.log 2 i) := by
  let L := Nat.log 2 n
  have hm i (hi : i ∈ s) : multiplicity 2 i ≤ L :=
    (multiplicity_le_nat_log i).trans (Nat.log_mono_right (mem_Ioc.mp (hs hi)).2)
  rw [sum_eq_sum_card_filter_lt s _ hm,
    sum_eq_sum_card_filter_lt (Icc 1 k) _ (L := L) (fun _ _ => Nat.sub_le ..)]
  refine sum_le_sum fun j hj => ?_
  have hjL := mem_range.mp hj
  have hdiv : n / 2 ^ (j + 1) < 2 ^ (L - j) := by
    apply (Nat.div_lt_iff_lt_mul (pow_pos two_pos _)).2
    rw [← pow_add, show L - j + (j + 1) = L + 1 by omega]
    exact Nat.lt_pow_succ_log_self one_lt_two n
  have hd : (s.filter fun i => j < multiplicity 2 i).card ≤ n / 2 ^ (j + 1) := by
    let d : ℕ := 2 ^ (j + 1)
    have hdvd i (hi : i ∈ s.filter fun i => j < multiplicity 2 i) : d ∣ i := by
      obtain ⟨hi, hj⟩ := mem_filter.mp hi
      exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (mem_Ioc.mp (hs hi)).1.ne').2 hj
    have h := card_le_card_of_injOn (s := s.filter fun i => j < multiplicity 2 i)
      (t := Ioc 0 (n / d)) (fun i => i / d)
      (fun i hi => by
        obtain ⟨hi', _⟩ := mem_filter.mp (show i ∈ s.filter _ from hi)
        exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp (hs hi')).1 (hdvd i hi))
          (pow_pos two_pos _), Nat.div_le_div_right (mem_Ioc.mp (hs hi')).2⟩)
      (fun a ha b hb hab => by
        change a / d = b / d at hab
        rw [← Nat.mul_div_cancel' (hdvd a ha), ← Nat.mul_div_cancel' (hdvd b hb), hab])
    simpa only [Nat.card_Ioc, Nat.sub_zero, d] using h
  have hslots : (s.filter fun i => j < multiplicity 2 i).card ≤ k :=
    (card_filter_le _ _).trans hcard.le
  have hincl : Ioc 0 (min k (n / 2 ^ (j + 1))) ⊆
      (Icc 1 k).filter (fun i => j < L - Nat.log 2 i) := by
    intro i hi
    obtain ⟨hi0, hi⟩ := mem_Ioc.mp hi
    obtain ⟨hik, hid⟩ := le_min_iff.mp hi
    have hlog := (Nat.log_lt_iff_lt_pow one_lt_two hi0.ne').2 (hid.trans_lt hdiv)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi0, hik⟩, by omega⟩
  exact (le_min hslots hd).trans (by
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hincl)

open Finset in
-- Each positive exponent `j + 1` contributes once for each `2 ^ (j + 1) ≤ i ≤ k`.
private theorem sum_Icc_log_two (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Icc 1 k, (Nat.log 2 i : ℤ) =
      ((k : ℤ) + 1) * Nat.log 2 k - 2 * (2 ^ Nat.log 2 k - 1) := by
  rw [← Nat.cast_sum, sum_eq_sum_card_filter_lt (Icc 1 k) (Nat.log 2)
    (fun _ hi => Nat.log_mono_right (mem_Icc.mp hi).2), Nat.cast_sum]
  calc
    _ = ∑ j ∈ range (Nat.log 2 k), ((k : ℤ) + 1 - 2 * 2 ^ j) := by
      refine sum_congr rfl fun j hj => ?_
      have hfilter : (Icc 1 k).filter (fun i => j < Nat.log 2 i) = Icc (2 ^ (j + 1)) k := by
        ext i
        simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨hi, hik⟩, hj'⟩
          exact ⟨(Nat.le_log_iff_pow_le one_lt_two (by omega)).1 hj', hik⟩
        · rintro ⟨hi, hik⟩
          exact ⟨⟨(Nat.one_le_pow _ _ (by decide)).trans hi, hik⟩,
            Nat.le_log_of_pow_le one_lt_two hi⟩
      have hpow : 2 ^ (j + 1) ≤ k :=
        (Nat.pow_le_pow_right two_pos (mem_range.mp hj)).trans
          (Nat.pow_log_le_self 2 (by omega))
      rw [hfilter, Nat.card_Icc, Nat.cast_sub (hpow.trans (Nat.le_succ _))]
      push_cast
      rw [pow_succ, mul_comm (2 : ℤ)]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum]
      have hgeom : ∑ j ∈ range (Nat.log 2 k), (2 : ℤ) ^ j = 2 ^ Nat.log 2 k - 1 := by
        simpa using geom_sum_mul (2 : ℤ) (Nat.log 2 k)
      rw [hgeom]
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring

/-- **Lemma 2**: for `1 ≤ k ≤ n`,
`ν₂(E_k(n, n)) ≥ ∑_{i=1}^k (-⌊log₂ n⌋ + ⌊log₂ i⌋)
= -k⌊log₂ n⌋ + (k + 1)⌊log₂ k⌋ - 2(2^{⌊log₂ k⌋} - 1)`.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Lemma 2. -/
public theorem padicValRat_two_harmonicElemSymm_self_ge (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc 1 k, (-(Nat.log 2 n : ℤ) + Nat.log 2 i) ≤
        padicValRat 2 (harmonicElemSymm n n k) ∧
      ∑ i ∈ Finset.Icc 1 k, (-(Nat.log 2 n : ℤ) + Nat.log 2 i) =
        -(k * Nat.log 2 n : ℤ) + ((k + 1) * Nat.log 2 k - 2 * (2 ^ Nat.log 2 k - 1)) := by
  constructor
  · apply le_padicValRat_two_harmonicElemSymm_self
    · exact Finset.sum_nonpos fun i hi => by
        have hlog := Nat.log_mono_right (b := 2) ((Finset.mem_Icc.mp hi).2.trans hkn)
        have hlog' : (Nat.log 2 i : ℤ) ≤ Nat.log 2 n := by exact_mod_cast hlog
        omega
    · intro s hs hcard
      have hlog i (hi : i ∈ Finset.Icc 1 k) : Nat.log 2 i ≤ Nat.log 2 n :=
        Nat.log_mono_right ((Finset.mem_Icc.mp hi).2.trans hkn)
      have h := sum_multiplicity_two_le hs hcard
      have h' : (∑ i ∈ s, (multiplicity 2 i : ℤ)) ≤
          ∑ i ∈ Finset.Icc 1 k, ((Nat.log 2 n : ℤ) - Nat.log 2 i) := by
        rw [← Nat.cast_sum]
        exact (Int.ofNat_le.mpr h).trans_eq (by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun i hi => Nat.cast_sub (hlog i hi))
      refine le_trans ?_ (neg_le_neg h')
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => le_of_eq (by ring)
  · rw [Finset.sum_add_distrib, sum_Icc_log_two k hk]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring

open Polynomial in
-- After the initial `X`, pair the factors with odd and even constant terms.
private theorem ascPochhammer_zmod_two_odd (m : ℕ) :
    ascPochhammer (ZMod 2) (2 * m + 1) = X ^ (m + 1) * (X + 1) ^ m := by
  induction m with
  | zero => simp [ascPochhammer_succ_right]
  | succ m ih =>
    have h (i : ℕ) : (↑(2 * i) : (ZMod 2)[X]) = 0 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, (CharTwo.two_eq_zero (R := (ZMod 2)[X])), zero_mul]
    change ascPochhammer (ZMod 2) (2 * (m + 1) + 1) = X ^ (m + 1 + 1) * (X + 1) ^ (m + 1)
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      ascPochhammer_succ_right, ascPochhammer_succ_right, ih,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega, h, add_zero, Nat.cast_add, h,
      zero_add, Nat.cast_one, pow_succ (X : (ZMod 2)[X]) (m + 1),
      pow_succ (X + 1 : (ZMod 2)[X]) m]
    ac_rfl

open Finset Polynomial in
-- When `m + 1` is a power of two, the coefficients in degrees `0` through `m` are all `1`.
private theorem stirlingFirst_natCast_zmod_two_eq_one {L m k : ℕ} (hm : m + 1 = 2 ^ L)
    (hk : m ≤ k) (hkn : k ≤ 2 * m) :
    (Nat.stirlingFirst (2 * m + 1) (k + 1) : ZMod 2) = 1 := by
  have hgeom : ((X : (ZMod 2)[X]) + 1) ^ m = ∑ i ∈ range (m + 1), X ^ i := by
    have hne : (X : (ZMod 2)[X]) + 1 ≠ 0 := by
      simpa only [map_one] using X_add_C_ne_zero (1 : ZMod 2)
    apply mul_right_cancel₀ hne
    rw [← pow_succ, hm, add_pow_char_pow _ _ 2, one_pow]
    simpa only [CharTwo.sub_eq_add] using (geom_sum_mul (X : (ZMod 2)[X]) (2 ^ L)).symm
  have hsum := congrArg (fun p : (ZMod 2)[X] => p.coeff (k + 1))
    (Nat.sum_stirlingFirst_mul_X_pow (ZMod 2) (2 * m + 1))
  simp only [finsetSum_coeff, coeff_natCast_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_range, ite_eq_left (show k + 1 < 2 * m + 1 + 1 by omega)] at hsum
  rw [hsum, ascPochhammer_zmod_two_odd, hgeom, coeff_X_pow_mul']
  simp [coeff_X_pow, Nat.succ_le_succ hk]
  omega

open Finset in
-- Increasing `L` by one adds `1` to each log deficit below `2^(L+1)`.
-- The factorial valuation increases by the same amount, by factoring `2` out of the even factors.
private theorem sum_Ico_log_two_sub_eq_neg_multiplicity_factorial (L : ℕ) :
    ∑ i ∈ Ico 1 (2 ^ L), (-(L : ℤ) + Nat.log 2 i) =
      -(multiplicity 2 (2 ^ (L + 1) - 1).factorial : ℤ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hlo : 1 ≤ (2 : ℕ) ^ L := Nat.succ_le_of_lt (pow_pos (by decide) _)
    have hhi : (2 : ℕ) ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hzero : ∑ i ∈ Ico (2 ^ L) (2 ^ (L + 1)), (-(L : ℤ) + Nat.log 2 i) = 0 :=
      sum_eq_zero fun i hi => by
        rw [mem_Ico] at hi
        rw [Nat.log_eq_of_pow_le_of_lt_pow hi.1 hi.2, neg_add_cancel]
    have hnext : (2 : ℕ) ^ (L + 1 + 1) - 1 = 2 * (2 ^ (L + 1) - 1) + 1 := by
      rw [pow_succ (2 : ℕ) (L + 1)]
      omega
    simp only [Nat.cast_succ, show ∀ i : ℕ, -(↑L + 1 : ℤ) + ↑(Nat.log 2 i) =
      (-↑L + ↑(Nat.log 2 i)) - 1 from fun _ => by ring, sum_sub_distrib,
      sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
    rw [← sum_Ico_consecutive _ hlo hhi, ih, hzero, add_zero, hnext,
      multiplicity_factorial_mul_add _ (by decide : 1 < 2), multiplicity_factorial_mul,
      Nat.cast_add, neg_add_rev]
    ring

/-- **Corollary 3**: for every `k ≥ 1` there is `n ≥ k` with
`ν₂(E_k(n, n)) = ∑_{i=1}^k (-⌊log₂ n⌋ + ⌊log₂ i⌋)` (equality in Lemma 2).

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Corollary 3. -/
theorem exists_padicValRat_two_harmonicElemSymm_self_eq (k : ℕ) (hk : 1 ≤ k) :
    ∃ n, k ≤ n ∧ padicValRat 2 (harmonicElemSymm n n k) =
      ∑ i ∈ Finset.Icc 1 k, (-(Nat.log 2 n : ℤ) + Nat.log 2 i) := by
  let L := Nat.log 2 k
  let m := 2 ^ L - 1
  have hm : m + 1 = 2 ^ L := Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide) _))
  have hklo : 2 ^ L ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hkhi : k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two k
  have hpow : (2 : ℕ) ^ (L + 1) = 2 * m + 2 := by rw [pow_succ, ← hm]; omega
  -- Use the even endpoint unless `k` is the very last index of its dyadic block.
  have hw : ∃ n, k ≤ n ∧ n < 2 ^ (L + 1) ∧
      multiplicity 2 n.factorial = multiplicity 2 (2 ^ (L + 1) - 1).factorial ∧
      (Nat.stirlingFirst (n + 1) (k + 1) : ZMod 2) = 1 := by
    have hlast : 2 ^ (L + 1) - 1 = 2 * m + 1 := by omega
    by_cases he : k = 2 * m + 1
    · refine ⟨k, le_rfl, hkhi, by rw [hlast, he], ?_⟩
      rw [Nat.stirlingFirst_self, Nat.cast_one]
    · have hkn : k ≤ 2 * m := by omega
      refine ⟨2 * m, hkn, by omega, ?_,
        stirlingFirst_natCast_zmod_two_eq_one hm (by omega) hkn⟩
      rw [hlast, multiplicity_factorial_mul_add _ (by decide : 1 < 2)]
  obtain ⟨n, hkn, hn, hfac, hodd⟩ := hw
  have hlog : Nat.log 2 n = L := Nat.log_eq_of_pow_le_of_lt_pow (hklo.trans hkn) hn
  have hdvd : ¬ 2 ∣ Nat.stirlingFirst (n + 1) (k + 1) := by
    rw [← ZMod.natCast_eq_zero_iff, hodd]
    exact one_ne_zero
  have hnum : Nat.stirlingFirst (n + 1) (k + 1) ≠ 0 := fun h => hdvd (h ▸ dvd_zero 2)
  refine ⟨n, hkn, ?_⟩
  rw [(harmonicElemSymm_self_eq_and_padicValRat_ge n k hk hkn).1,
    padicValRat.div (by exact_mod_cast hnum) (by positivity),
    padicValRat.of_nat, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hdvd,
    Nat.cast_zero, zero_sub, hfac, hlog, ← sum_Ico_log_two_sub_eq_neg_multiplicity_factorial]
  refine Finset.sum_subset (fun i hi => ?_) fun i hi hnot => ?_
  · rw [Finset.mem_Icc, Finset.mem_Ico] at *
    exact ⟨hi.1, hi.2.le.trans hklo⟩
  · rw [Finset.mem_Icc] at hi
    rw [Finset.mem_Ico, not_and_or] at hnot
    have hil : 2 ^ L ≤ i := by omega
    rw [Nat.log_eq_of_pow_le_of_lt_pow hil (hi.2.trans_lt hkhi), neg_add_cancel]

end

end MetaMathlibExt
