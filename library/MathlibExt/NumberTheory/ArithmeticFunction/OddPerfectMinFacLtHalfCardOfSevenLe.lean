/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectMinFac
import MathlibExt.NumberTheory.EulerPrime

/-!
# Zelinsky's bound for odd perfect numbers whose smallest prime divisor is at least seven

Let `N` be an odd perfect number with `m` distinct prime divisors and smallest prime divisor
`p ≥ 7`. We show `2 * p + 2 ≤ m`, which is the case `p ≥ 7` of Zelinsky's bound `p < (m - 1) / 2`.

* For `p ≥ 24` the bound follows from the linear bound `oddPerfect_minFac_lt`.
* For `11 ≤ p ≤ 23` we compare products of `1 - 1/q`: over the prime divisors of a perfect number
  the product is below `1/2`, while over the first `2 * p + 1` primes from `p` on it is not.
* For `p = 7` the exponent `a` of `7` in `N` is even and `3` does not divide `a + 1`, so the least
  prime factor `ℓ` of `a + 1` is at least `5` and `1 + 7 + ⋯ + 7 ^ (ℓ - 1)` divides `2 * N`. A
  kernel computation shows that this sum has a prime factor above `300`; with at most fifteen
  prime divisors the product of `1 - 1/q` would then be at least `1/2`.
-/

namespace MetaMathlibExt

open Finset

namespace oddPerfect_minFac_lt_card_sub_one_div_two_of_seven_le

/-! ### The product of `1 - 1/p` over the prime divisors of a perfect number -/

private lemma one_sub_inv_mul_geom_lt {p : ℕ} (hp : 1 < p) (a : ℕ) :
    (1 - 1 / (p : ℚ)) * ∑ j ∈ range (a + 1), (p : ℚ) ^ j < (p : ℚ) ^ a := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hgeom := geom_sum_mul (p : ℚ) (a + 1)
  have hrw : (1 - 1 / (p : ℚ)) * ∑ j ∈ range (a + 1), (p : ℚ) ^ j =
      ((p : ℚ) ^ (a + 1) - 1) / p := by
    rw [← hgeom]
    field_simp
  rw [hrw, div_lt_iff₀ hp0, pow_succ]
  linarith

private lemma prod_one_sub_inv_lt_half {N : ℕ} (hperf : N.Perfect) :
    ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℚ)) < 1 / 2 := by
  have hN : N ≠ 0 := hperf.2.ne'
  have hN1 : N ≠ 1 := by rintro rfl; simp [Nat.Perfect] at hperf
  have hne : N.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hsigma : (∑ d ∈ N.divisors, d : ℕ) =
      ∏ p ∈ N.primeFactors, ∑ j ∈ range (N.factorization p + 1), p ^ j := by
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hN, Finsupp.prod,
      Nat.support_factorization]
    exact prod_congr rfl fun p hp =>
      ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)
  have h2N : (2 * N : ℚ) =
      ∏ p ∈ N.primeFactors, ∑ j ∈ range (N.factorization p + 1), (p : ℚ) ^ j := by
    have h := (Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.pos_of_ne_zero hN)).mp hperf
    rw [hsigma] at h
    exact_mod_cast h.symm
  have hNq : (N : ℚ) = ∏ p ∈ N.primeFactors, (p : ℚ) ^ N.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hN
  have hlt : ∏ p ∈ N.primeFactors,
      ((1 - 1 / (p : ℚ)) * ∑ j ∈ range (N.factorization p + 1), (p : ℚ) ^ j) <
      ∏ p ∈ N.primeFactors, (p : ℚ) ^ N.factorization p := by
    refine prod_lt_prod_of_nonempty₀ (fun p hp => ?_) (fun p hp => ?_) hne
    · have hp1 : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      have hinv : 1 / (p : ℚ) < 1 := (div_lt_one (zero_lt_one.trans hp1)).mpr hp1
      exact mul_pos (by linarith)
        (sum_pos (fun j _ => pow_pos (zero_lt_one.trans hp1) j) nonempty_range_add_one)
    · exact one_sub_inv_mul_geom_lt (Nat.prime_of_mem_primeFactors hp).one_lt _
  rw [prod_mul_distrib, ← h2N, ← hNq] at hlt
  have hNpos : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  by_contra hcon
  push Not at hcon
  have := mul_le_mul_of_nonneg_right hcon (by positivity : (0 : ℚ) ≤ 2 * N)
  linarith

/-! ### Comparing with the product over an initial run of primes -/

/-- `true` when some `d` with `2 ≤ d < n` divides `n`. -/
private def hasProperDivisor (n : ℕ) : Bool :=
  (List.range' 2 (n - 2)).any fun d => n % d == 0

private lemma not_prime_of_hasProperDivisor {n : ℕ} (h : hasProperDivisor n = true) :
    ¬ n.Prime := by
  intro hn
  simp only [hasProperDivisor, List.any_eq_true, List.mem_range'_1, beq_iff_eq] at h
  obtain ⟨d, ⟨hd2, hdn⟩, hmod⟩ := h
  rcases hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1 <;> omega

/-- No eligible prime is skipped between successive entries of the increasing list. -/
private def gapFreeFor (allowed : ℕ → Bool) : List ℕ → Bool
  | a :: b :: l =>
    decide (a < b) && ((List.range' (a + 1) (b - a - 1)).all fun q =>
      !allowed q || hasProperDivisor q) && gapFreeFor allowed (b :: l)
  | _ => true

private abbrev gapFree := gapFreeFor (fun _ => true)

private lemma prod_map_nonneg_le_one (L : List ℕ) (hL : ∀ l ∈ L, 1 ≤ l) :
    0 ≤ (L.map fun l : ℕ => 1 - 1 / (l : ℚ)).prod ∧
      (L.map fun l : ℕ => 1 - 1 / (l : ℚ)).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    obtain ⟨h0, h1⟩ := ih fun l hl => hL l (List.mem_cons_of_mem a hl)
    have ha : (1 : ℚ) ≤ a := by exact_mod_cast hL a List.mem_cons_self
    have ha' : 1 / (a : ℚ) ≤ 1 := (div_le_one (zero_lt_one.trans_le ha)).mpr ha
    have ha0 : 0 ≤ 1 / (a : ℚ) := by positivity
    exact ⟨mul_nonneg (by linarith) h0, by nlinarith⟩

/-- If `L` lists primes with no eligible prime between consecutive entries, any set of at
most `L.length` eligible primes, all at least the first entry of `L`, has product of `1 - 1/q`
at least the product over `L`. -/
private lemma restricted_prod (allowed : ℕ → Bool) (L : List ℕ)
    (hL : gapFreeFor allowed L = true) (h1 : ∀ l ∈ L, 1 ≤ l)
    (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ L.headD 0 ≤ q) (hcard : T.card ≤ L.length)
    (hall : ∀ q ∈ T, allowed q = true) :
    (L.map fun l : ℕ => 1 - 1 / (l : ℚ)).prod ≤ ∏ q ∈ T, (1 - 1 / (q : ℚ)) := by
  induction L generalizing T with
  | nil =>
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    simp [hT0]
  | cons a L ih =>
    rcases T.eq_empty_or_nonempty with hT0 | hTne
    · subst hT0
      simpa using (prod_map_nonneg_le_one (a :: L) h1).2
    · have htT : T.min' hTne ∈ T := T.min'_mem hTne
      have hat : a ≤ T.min' hTne := (hT _ htT).2
      have ha1 : (1 : ℚ) ≤ a := by exact_mod_cast h1 a List.mem_cons_self
      have hL' : gapFreeFor allowed L = true := by
        cases L with
        | nil => rfl
        | cons b L =>
          simp only [gapFreeFor, Bool.and_eq_true] at hL
          exact hL.2
      have hT' : ∀ q ∈ T.erase (T.min' hTne), q.Prime ∧ L.headD 0 ≤ q := by
        intro q hq
        obtain ⟨hqt, hqT⟩ := Finset.mem_erase.mp hq
        have hqp := (hT q hqT).1
        have htq : T.min' hTne < q := lt_of_le_of_ne (T.min'_le q hqT) (Ne.symm hqt)
        refine ⟨hqp, ?_⟩
        cases L with
        | nil => simp
        | cons b L =>
          simp only [gapFreeFor, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hL
          obtain ⟨⟨hab, hgap⟩, -⟩ := hL
          by_contra hbq
          push Not at hbq
          have hmem : q ∈ List.range' (a + 1) (b - a - 1) :=
            List.mem_range'_1.mpr ⟨by simp at hbq; omega, by simp at hbq; omega⟩
          apply not_prime_of_hasProperDivisor _ hqp
          simpa only [hall q hqT, Bool.not_true, Bool.false_or] using hgap q hmem
      have hcard' : (T.erase (T.min' hTne)).card ≤ L.length := by
        rw [Finset.card_erase_of_mem htT]
        simp only [List.length_cons] at hcard
        omega
      have ih' := ih hL' (fun l hl => h1 l (List.mem_cons_of_mem a hl)) _ hT' hcard'
        (fun q hq => hall q (mem_of_mem_erase hq))
      rw [← Finset.mul_prod_erase T _ htT]
      simp only [List.map_cons, List.prod_cons]
      have hta : (a : ℚ) ≤ T.min' hTne := by exact_mod_cast hat
      have hfa : 1 - 1 / (a : ℚ) ≤ 1 - 1 / (T.min' hTne : ℚ) := by
        have := one_div_le_one_div_of_le (zero_lt_one.trans_le ha1) hta
        linarith
      have hft : 0 ≤ 1 - 1 / (T.min' hTne : ℚ) := by
        have h1t : (1 : ℚ) ≤ T.min' hTne := ha1.trans hta
        have : 1 / (T.min' hTne : ℚ) ≤ 1 := (div_le_one (zero_lt_one.trans_le h1t)).mpr h1t
        linarith
      exact mul_le_mul hfa ih'
        (prod_map_nonneg_le_one L fun l hl => h1 l (List.mem_cons_of_mem a hl)).1 hft

private lemma list_prod_le_prod (L : List ℕ) (hL : gapFree L = true) (h1 : ∀ l ∈ L, 1 ≤ l)
    (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ L.headD 0 ≤ q) (hcard : T.card ≤ L.length) :
    (L.map fun l : ℕ => 1 - 1 / (l : ℚ)).prod ≤ ∏ q ∈ T, (1 - 1 / (q : ℚ)) :=
  restricted_prod (fun _ => true) L hL h1 T hT hcard (fun _ _ => rfl)

/-- A perfect number whose least prime factor heads a gap-free list `L` with
`∏_{l ∈ L} (1 - 1/l) ≥ 1/2` has more than `L.length` distinct prime factors. -/
private lemma length_lt_card {N : ℕ} (hperf : N.Perfect) (L : List ℕ) (hL : gapFree L = true)
    (h1 : ∀ l ∈ L, 1 ≤ l) (hhead : L.headD 0 = N.minFac)
    (hnum : (1 : ℚ) / 2 ≤ (L.map fun l : ℕ => 1 - 1 / (l : ℚ)).prod) :
    L.length < N.primeFactors.card := by
  by_contra h
  push Not at h
  have hT : ∀ q ∈ N.primeFactors, q.Prime ∧ L.headD 0 ≤ q := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors hq, hhead ▸ Nat.minFac_le_of_dvd
      (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq)⟩
  have := list_prod_le_prod L hL h1 _ hT h
  have := prod_one_sub_inv_lt_half hperf
  linarith

/-! ### Least prime factor at least `11` -/

private lemma card_ge_of_eleven_le {N : ℕ} (hodd : Odd N) (hperf : N.Perfect)
    (hp11 : 11 ≤ N.minFac) : 2 * N.minFac + 2 ≤ N.primeFactors.card := by
  have hN1 : N ≠ 1 := by rintro rfl; simp [Nat.Perfect] at hperf
  have hpr : N.minFac.Prime := Nat.minFac_prime hN1
  by_cases h24 : 24 ≤ N.minFac
  · have h := oddPerfect_minFac_lt N hodd hperf
    have h24q : (24 : ℚ) ≤ N.minFac := by exact_mod_cast h24
    have hlt : ((2 * N.minFac + 1 : ℕ) : ℚ) < N.primeFactors.card := by
      push_cast
      linarith
    exact_mod_cast hlt
  · obtain ⟨p, hp⟩ : ∃ p, N.minFac = p := ⟨_, rfl⟩
    rw [hp] at hpr hp11 h24 ⊢
    interval_cases p <;> norm_num at hpr
    · exact length_lt_card hperf [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
        73, 79, 83, 89, 97, 101, 103] (by decide +kernel) (by decide) (by rw [hp]; rfl)
        (by norm_num)
    · exact length_lt_card hperf [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
        79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] (by decide +kernel) (by decide)
        (by rw [hp]; rfl) (by norm_num)
    · exact length_lt_card hperf [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
        83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
        179] (by decide +kernel) (by decide) (by rw [hp]; rfl) (by norm_num)
    · exact length_lt_card hperf [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
        89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
        181, 191, 193, 197, 199] (by decide +kernel) (by decide) (by rw [hp]; rfl) (by norm_num)
    · exact length_lt_card hperf [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
        97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
        191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] (by decide +kernel)
        (by decide) (by rw [hp]; rfl) (by norm_num)

/-! ### Least prime factor `7` -/

/-- Divide `c` by `r` as long as `r` divides it, at most `k` times. -/
private def stripFactor (r : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | k + 1, c => if c % r = 0 then stripFactor r k (c / r) else c

private lemma stripFactor_dvd (r : ℕ) : ∀ k c, stripFactor r k c ∣ c
  | 0, c => dvd_rfl
  | k + 1, c => by
    unfold stripFactor
    split_ifs with h
    · exact (stripFactor_dvd r k (c / r)).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h))
    · exact dvd_rfl

/-- Strip off factors up to `B`; the fuel limits only how many times we try each one. -/
private def roughPart (B c : ℕ) : ℕ :=
  (List.range' 2 (B - 1)).foldl (fun c r => stripFactor r 64 c) c

private lemma roughPart_dvd (B c : ℕ) : roughPart B c ∣ c := by
  suffices h : ∀ (l : List ℕ) (c₀ : ℕ), l.foldl (fun c r => stripFactor r 64 c) c₀ ∣ c₀ from
    h _ c
  intro l
  induction l with
  | nil => intro c₀; exact dvd_rfl
  | cons r l ih => intro c₀; exact (ih _).trans (stripFactor_dvd r 64 c₀)

/-- Check the geometric sums of prime length between `k` and `B`. -/
private def roughCheck (p k B : ℕ) : Bool :=
  (List.range' k (B + 1 - k)).all fun n => hasProperDivisor n ||
    (let c := roughPart B ((p ^ n - 1) / (p - 1))
     decide (1 < c) && (List.range' 2 (B - 1)).all fun r => c % r != 0)

private lemma roughCheck_seven : roughCheck 7 5 300 = true := by decide +kernel

private lemma geom_dvd {p ℓ d : ℕ} (hp : 1 < p) (h : ℓ ∣ d) :
    ∑ i ∈ range ℓ, p ^ i ∣ ∑ i ∈ range d, p ^ i := by
  obtain ⟨k, rfl⟩ := h
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.sub_pos_of_lt hp)
  have heq (m : ℕ) : (p - 1) * ∑ i ∈ range m, p ^ i = p ^ m - 1 := by
    rw [Nat.geomSum_eq hp]
    exact Nat.mul_div_cancel' (by simpa using Nat.sub_dvd_pow_sub_pow p 1 m)
  rw [heq, heq, pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (p ^ ℓ) 1 k

/-- Every prime factor of a geometric sum of prime length `ℓ` is at least `ℓ`. -/
private lemma length_le_of_dvd {p ℓ r : ℕ} (hℓ : ℓ.Prime) (hr : r.Prime)
    (hdvd : r ∣ ∑ i ∈ range ℓ, p ^ i) : ℓ ≤ r := by
  have := Fact.mk hr
  have hM : ((∑ i ∈ range ℓ, p ^ i : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hM
  by_cases hone : (p : ZMod r) = 1
  · rw [hone] at hM
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hM
    exact ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp ((ZMod.natCast_eq_zero_iff _ _).mp hM)).ge
  have hpow : (p : ZMod r) ^ ℓ = 1 := by
    have h := geom_sum_mul (p : ZMod r) ℓ
    rw [hM, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have hp0 : (p : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hℓ.ne_zero] at hpow
    exact zero_ne_one hpow
  have hord : orderOf (p : ZMod r) = ℓ := by
    rcases (Nat.dvd_prime hℓ).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hone
    · exact h
  have hℓr : ℓ ∣ r - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hp0
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hℓr).trans (Nat.sub_le _ _)

private lemma large_of_roughCheck {p k B ℓ : ℕ} (hp : 1 < p) (h : roughCheck p k B = true)
    (hℓ : ℓ.Prime) (hk : k ≤ ℓ) : ∃ r, r.Prime ∧ B < r ∧ r ∣ ∑ i ∈ range ℓ, p ^ i := by
  by_cases hB : ℓ ≤ B
  · simp only [roughCheck, List.all_eq_true] at h
    have hn := h ℓ (List.mem_range'_1.mpr ⟨hk, by omega⟩)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      bne_iff_ne, ne_eq] at hn
    obtain ⟨hbig, hall⟩ := hn.resolve_left fun hc => not_prime_of_hasProperDivisor hc hℓ
    rw [Nat.geomSum_eq hp]
    have hr := Nat.minFac_prime hbig.ne'
    refine ⟨_, hr, ?_, (Nat.minFac_dvd _).trans (roughPart_dvd _ _)⟩
    by_contra! hle
    exact hall _ (List.mem_range'_1.mpr ⟨hr.two_le, by omega⟩)
      (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))
  · have hM1 : ∑ i ∈ range ℓ, p ^ i ≠ 1 := by
      have hle := single_le_sum (f := fun i => p ^ i) (fun i _ => Nat.zero_le _)
        (mem_range.mpr hℓ.one_lt)
      rw [pow_one] at hle
      exact (hp.trans_le hle).ne'
    have hr := Nat.minFac_prime hM1
    exact ⟨_, hr, (not_le.mp hB).trans_le (length_le_of_dvd hℓ hr (Nat.minFac_dvd _)),
      Nat.minFac_dvd _⟩

private lemma geom_dvd_twice {N p d : ℕ} (hperf : N.Perfect) (hp : p ∈ N.primeFactors)
    (hd : d ∣ N.factorization p + 1) : ∑ i ∈ range d, p ^ i ∣ 2 * N := by
  have h := (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hperf.2.ne'] at h
  rw [← h]
  simp only [mul_one]
  exact (geom_dvd (Nat.prime_of_mem_primeFactors hp).one_lt hd).trans
    (dvd_prod_of_mem (fun q => ∑ i ∈ range (N.factorization q + 1), q ^ i) hp)

private lemma large_factor {N p k B : ℕ} (hperf : N.Perfect) (hp : p ∈ N.primeFactors)
    (hB : 2 ≤ B) (check : roughCheck p k B = true) (hk : k ≤ (N.factorization p + 1).minFac) :
    ∃ r ∈ N.primeFactors, B < r := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have ha := hpr.factorization_pos_of_dvd hperf.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨r, hr, hlarge, hd⟩ := large_of_roughCheck hpr.one_lt check
    (Nat.minFac_prime (by omega)) hk
  rcases hr.dvd_mul.mp (hd.trans (geom_dvd_twice hperf hp (Nat.minFac_dvd _))) with h | h
  · have := Nat.le_of_dvd (by norm_num) h
    omega
  · exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, h, hperf.2.ne'⟩, hlarge⟩

private lemma sixteen_le_card_of_minFac_eq_seven {N : ℕ} (hodd : Odd N) (hperf : N.Perfect)
    (h7 : N.minFac = 7) : 16 ≤ N.primeFactors.card := by
  have hN0 : N ≠ 0 := hperf.2.ne'
  have h7N : 7 ∣ N := h7 ▸ Nat.minFac_dvd N
  have h3N : ¬ 3 ∣ N := fun h => by
    have := Nat.minFac_le_of_dvd (by norm_num) h
    omega
  have h7mem : 7 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h7N, hN0⟩
  -- The exponent of `7` is even: `7` is not the Euler prime.
  obtain ⟨q, -, hq4, -, heven, -⟩ := euler_odd_perfect_factorization N hodd hperf
  have hq7 : (7 : ℕ) ≠ q := by
    rintro rfl
    norm_num at hq4
  have hae : Even (N.factorization 7) := heven 7 h7mem hq7
  have ha1 : 1 ≤ N.factorization 7 :=
    (Nat.Prime.factorization_pos_of_dvd (by norm_num) hN0 h7N)
  have hsig := geom_dvd_twice hperf h7mem (dvd_refl _)
  -- So `3 ∤ σ(7 ^ a)`, which forces `3 ∤ a + 1`.
  have h3sig : ¬ 3 ∣ ∑ i ∈ range (N.factorization 7 + 1), 7 ^ i := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (h.trans hsig) with h | h
    · norm_num at h
    · exact h3N h
  have hcast : ((∑ i ∈ range (N.factorization 7 + 1), 7 ^ i : ℕ) : ZMod 3) =
      ((N.factorization 7 + 1 : ℕ) : ZMod 3) := by
    have h71 : (7 : ZMod 3) = 1 := by decide
    push_cast
    simp [h71]
  have hmod3 : ¬ 3 ∣ N.factorization 7 + 1 := by
    intro h
    apply h3sig
    rw [← ZMod.natCast_eq_zero_iff] at h ⊢
    rw [hcast]
    exact h
  -- The least prime factor `ℓ` of `a + 1` is at least `5`.
  have hd1 : N.factorization 7 + 1 ≠ 1 := by omega
  have hℓ : (N.factorization 7 + 1).minFac.Prime := Nat.minFac_prime hd1
  have hℓd : (N.factorization 7 + 1).minFac ∣ N.factorization 7 + 1 := Nat.minFac_dvd _
  have hℓ5 : 5 ≤ (N.factorization 7 + 1).minFac := by
    obtain ⟨k, hk⟩ := hae
    have h2 : (N.factorization 7 + 1).minFac ≠ 2 := by
      intro h
      rw [h] at hℓd
      omega
    have h3 : (N.factorization 7 + 1).minFac ≠ 3 := fun h => hmod3 (h ▸ hℓd)
    have h4 : (N.factorization 7 + 1).minFac ≠ 4 := by
      intro h
      rw [h] at hℓ
      norm_num at hℓ
    have := hℓ.two_le
    omega
  obtain ⟨r, hrN, hr300⟩ := large_factor hperf h7mem (by norm_num : 2 ≤ 300) roughCheck_seven hℓ5
  -- With at most `15` prime factors, the product of `1 - 1/q` would be at least `1/2`.
  by_contra hcard
  push Not at hcard
  have hT : ∀ q ∈ N.primeFactors.erase r, q.Prime ∧
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59].headD 0 ≤ q := by
    intro q hq
    have hq' := Finset.mem_of_mem_erase hq
    have hqp := Nat.prime_of_mem_primeFactors hq'
    refine ⟨hqp, ?_⟩
    change 7 ≤ q
    rw [← h7]
    exact Nat.minFac_le_of_dvd hqp.two_le (Nat.dvd_of_mem_primeFactors hq')
  have hcardT : (N.primeFactors.erase r).card ≤
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59].length := by
    rw [Finset.card_erase_of_mem hrN]
    simp only [List.length_cons, List.length_nil]
    omega
  have hlist := list_prod_le_prod _ (by decide +kernel) (by decide) _ hT hcardT
  have hhalf := prod_one_sub_inv_lt_half hperf
  rw [← Finset.mul_prod_erase _ _ hrN] at hhalf
  have hr301 : (301 : ℚ) ≤ r := by exact_mod_cast (show 301 ≤ r by omega)
  have hfr : 1 - 1 / (301 : ℚ) ≤ 1 - 1 / (r : ℚ) := by
    have := one_div_le_one_div_of_le (by norm_num) hr301
    linarith
  have hfr0 : 0 ≤ 1 - 1 / (301 : ℚ) := by norm_num
  have hnum : (1 : ℚ) / 2 ≤ (1 - 1 / 301) *
      ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59].map
        fun l : ℕ => 1 - 1 / (l : ℚ)).prod := by
    norm_num
  have hnonneg := (prod_map_nonneg_le_one
    [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59] (by decide)).1
  have := mul_le_mul hfr hlist hnonneg (hfr0.trans hfr)
  linarith

end oddPerfect_minFac_lt_card_sub_one_div_two_of_seven_le

open oddPerfect_minFac_lt_card_sub_one_div_two_of_seven_le in
/-- **Zelinsky's bound on the smallest prime divisor of an odd perfect number, for a smallest prime
divisor of at least $7$.** If $N$ is an odd perfect number with $m$ distinct prime divisors and
the smallest prime divisor $p$ of $N$ satisfies $p \ge 7$, then $p < (m - 1)/2$.

This case of Zelinsky's bound is formalized here.

Source: Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24
(2024), Article A114, Lemma 1 (viii) (`integers-2024-A114-lem-1`). -/
public theorem oddPerfect_minFac_lt_card_sub_one_div_two_of_seven_le (N : ℕ) (hodd : Odd N)
    (hperf : N.Perfect) (h7 : 7 ≤ N.minFac) :
    (N.minFac : ℚ) < ((N.primeFactors.card : ℚ) - 1) / 2 := by
  have hN1 : N ≠ 1 := by rintro rfl; simp [Nat.Perfect] at hperf
  have hp := Nat.minFac_prime hN1
  suffices h : 2 * N.minFac + 2 ≤ N.primeFactors.card by
    have : ((2 * N.minFac + 2 : ℕ) : ℚ) ≤ N.primeFactors.card := by exact_mod_cast h
    push_cast at this
    linarith
  by_cases h11 : 11 ≤ N.minFac
  · exact card_ge_of_eleven_le hodd hperf h11
  · have hseven : N.minFac = 7 := by
      obtain ⟨p, hpN⟩ : ∃ p, N.minFac = p := ⟨_, rfl⟩
      rw [hpN] at hp h7 h11 ⊢
      interval_cases p <;> first | rfl | (exfalso; norm_num at hp)
    rw [hseven]
    exact sixteen_le_card_of_minFac_eq_seven hodd hperf hseven

end MetaMathlibExt
