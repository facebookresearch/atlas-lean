/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import MathlibExt.NumberTheory.ArithmeticFunction.BalazardBordelles.Tools
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The sieve certificate for the finite-range Mertens bounds (internal)

Definitions and soundness lemmas of the packed sieve that `MertensFunction.FiniteRange` checks:
`check` runs over strides of consecutive integers and `checked` turns a successful run into
`Certified`. The kernel runs themselves are in the `SieveSteps` modules.
-/

namespace MetaMathlibExt.MertensSieve.Internal

open Finset
open MetaMathlibExt.BalazardBordelles (mertensSum)
open scoped ArithmeticFunction.Moebius

/-- The primes below `39`, used to test the candidates of `primes`. -/
@[expose] public def tiny : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

/-- The primes below `1471`, as a list. -/
@[expose] public def primes := (List.range 1471).filter fun p =>
  2 ≤ p && tiny.all fun q => p == q || p % q != 0

private lemma mem_primes {p : ℕ} : p ∈ primes.toFinset ↔ p < 1471 ∧ p.Prime := by
  have ht : ∀ q ∈ tiny, q.Prime := by decide
  have hc : ∀ q : ℕ, q < 39 → q.Prime → q ∈ tiny := by decide
  simp only [primes, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hl, h2, hall⟩
    refine ⟨hl, ?_⟩
    by_contra hnp
    have hmin := Nat.minFac_prime (show p ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
    have hlt : p.minFac < 39 := by nlinarith
    have he := (hall _ (hc _ hlt hmin)).resolve_right
      (not_not.mpr (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)))
    exact hnp (he.symm ▸ hmin)
  · rintro ⟨hl, hp⟩
    refine ⟨hl, hp.two_le, fun q hq => or_iff_not_imp_left.mpr fun hne hd => ?_⟩
    exact (ht q hq).ne_one ((hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hd)).resolve_right
      (Ne.symm hne))

private lemma primes_nodup : primes.Nodup := List.nodup_range.filter _

private lemma primes_card : primes.toFinset.card = 232 := by
  rw [List.toFinset_card_of_nodup primes_nodup]
  decide +kernel

/-- The weight `2 ⌊log₂ p²⌋ + 1` of a prime `p` in the sieve score. -/
@[expose] public def weight (p : ℕ) := 2 * (p * p).log2 + 1

private lemma weight_bounds {p : ℕ} (hp : p.Prime) :
    p ^ 3 ≤ 2 ^ weight p ∧ 2 ^ weight p ≤ p ^ 5 := by
  have h := hp.two_le
  have hl := Nat.log2_self_le (Nat.mul_pos hp.pos hp.pos).ne'
  have hu := Nat.lt_log2_self (n := p * p)
  rw [weight, Nat.mul_comm, pow_succ 2, pow_mul]
  rw [pow_succ] at hu
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    calc 2 * p ^ 3 ≤ p * p ^ 3 := Nat.mul_le_mul_right _ h
      _ = (p * p) ^ 2 := by ring
      _ ≤ (2 ^ (p * p).log2 * 2) ^ 2 := Nat.pow_le_pow_left hu.le _
      _ = _ := by ring
  · calc (2 ^ (p * p).log2) ^ 2 * 2 ≤ (p * p) ^ 2 * p :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hl _) h
      _ = p ^ 5 := by ring

private def small (n : ℕ) := {p ∈ n.primeFactors | p < 1471}
private def large (n : ℕ) := {p ∈ n.primeFactors | ¬p < 1471}
private def squares (n : ℕ) := {p ∈ primes.toFinset | p * p ∣ n}
private def score (n : ℕ) := (∑ p ∈ small n, weight p) + 128 * (squares n).card

private lemma squarefree_iff {n : ℕ} (hn : 0 < n) (hb : n < 2160535) :
    Squarefree n ↔ (squares n).card = 0 := by
  rw [Nat.squarefree_iff_prime_squarefree, card_eq_zero, ← not_nonempty_iff_eq_empty]
  constructor
  · rintro h ⟨p, hp⟩
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact h p (mem_primes.mp hp).2 hd
  · intro h p hp hd
    have hlt : p < 1471 := by
      by_contra! hg
      have := Nat.mul_le_mul hg hg |>.trans (Nat.le_of_dvd hn hd)
      omega
    exact h ⟨p, mem_filter.mpr ⟨mem_primes.mpr ⟨hlt, hp⟩, hd⟩⟩

private lemma small_bounds (n : ℕ) :
    (∏ p ∈ small n, p) ^ 3 ≤ 2 ^ (∑ p ∈ small n, weight p) ∧
      2 ^ (∑ p ∈ small n, weight p) ≤ (∏ p ∈ small n, p) ^ 5 := by
  rw [← prod_pow_eq_pow_sum, ← prod_pow, ← prod_pow]
  exact ⟨prod_le_prod fun _ hp => (weight_bounds (Nat.prime_of_mem_primeFactors
    (mem_filter.mp hp).1)).1, prod_le_prod fun _ hp =>
      (weight_bounds (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).2⟩

private lemma score_bound {n : ℕ} (hn : 0 < n) (hb : n < 2160535) :
    (∑ p ∈ small n, weight p) < 110 := by
  have hs : (∏ p ∈ small n, p) ≤ n := Nat.le_of_dvd hn <|
    (prod_dvd_prod_of_subset _ n.primeFactors id (filter_subset _ _)).trans n.prod_primeFactors_dvd
  apply (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp
  exact lt_of_le_of_lt (small_bounds n).2 ((Nat.pow_lt_pow_left (hs.trans_lt hb)
    (show 5 ≠ 0 by decide)).trans (by decide))

private lemma large_card_le {n : ℕ} (hn : 0 < n) (hb : n < 2160535) :
    (large n).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  obtain ⟨hp, hpl⟩ := mem_filter.mp hp
  obtain ⟨hq, hql⟩ := mem_filter.mp hq
  by_contra hne
  have hd : p * q ∣ n := ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hne).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
  have := (Nat.mul_le_mul (not_lt.mp hpl) (not_lt.mp hql)).trans (Nat.le_of_dvd hn hd)
  omega

private lemma threshold {j n : ℕ} (hsq : Squarefree n) (hb : n < 2160535)
    (hl : 2 ^ j ≤ n) (hu : n < 2 ^ (j + 1)) (hj : j ≤ 21) :
    3 * j ≤ score n ↔ (large n).card = 0 := by
  have hprod : (∏ p ∈ small n, p) * (∏ p ∈ large n, p) = n :=
    (prod_filter_mul_prod_filter_not n.primeFactors (· < 1471) id).trans
      (Nat.prod_primeFactors_of_squarefree hsq)
  simp only [score, (squarefree_iff (Nat.pos_of_ne_zero hsq.ne_zero) hb).mp hsq,
    mul_zero, add_zero]
  constructor
  · intro hw
    by_contra hne
    obtain ⟨p, hp⟩ := card_eq_one.mp (show (large n).card = 1 by
      have := large_card_le (Nat.pos_of_ne_zero hsq.ne_zero) hb; omega)
    have hpl : 2 ^ 10 ≤ p := by
      have hmem : p ∈ large n := hp.symm ▸ mem_singleton_self _
      have := (mem_filter.mp hmem).2
      omega
    rw [hp, prod_singleton] at hprod
    have hcontr : 2 ^ (3 * j + 10 * 5) < 2 ^ ((j + 1) * 5) := by
      rw [pow_add, pow_mul 2 10, pow_mul 2 (j + 1)]
      calc _ ≤ (∏ p ∈ small n, p) ^ 5 * p ^ 5 :=
              Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) hw).trans (small_bounds n).2)
                (Nat.pow_le_pow_left hpl 5)
        _ = n ^ 5 := by rw [← mul_pow, hprod]
        _ < _ := Nat.pow_lt_pow_left hu (by decide)
    have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp hcontr
    omega
  · intro hzero
    rw [card_eq_zero.mp hzero, prod_empty, mul_one] at hprod
    apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (hl.trans_eq hprod.symm) 3).trans (small_bounds n).1

private lemma score_parity {n : ℕ} (hsq : Squarefree n) (hb : n < 2160535) :
    μ n = if (score n + (large n).card) % 2 = 0 then 1 else -1 := by
  have hcard : ArithmeticFunction.cardFactors n = (small n).card + (large n).card := by
    rw [ArithmeticFunction.cardFactors_apply, small, large, card_filter_add_card_filter_not]
    exact (List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hsq.ne_zero).mp hsq)).symm
  have he : score n % 2 = (small n).card % 2 := by
    simp only [score, (squarefree_iff (Nat.pos_of_ne_zero hsq.ne_zero) hb).mp hsq,
      mul_zero, add_zero]
    rw [sum_nat_mod]
    simp [weight]
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, hcard, neg_one_pow_eq_ite]
  simp only [Nat.even_iff]
  rw [Nat.add_mod, Nat.add_mod (score n), he]

private lemma score_lt {n : ℕ} (hn : 0 < n) (hb : n < 2160535) : score n < 32768 := by
  have hc : (squares n).card ≤ 232 := (card_le_card (filter_subset _ _)).trans_eq primes_card
  have := score_bound hn hb
  unfold score
  omega

private lemma decode {j n : ℕ} (hn : 0 < n) (hb : n < 2160535)
    (hl : 2 ^ j ≤ n) (hu : n < 2 ^ (j + 1)) (hj : j ≤ 21) :
    μ n = 2 * (if (!decide (128 ≤ score n) &&
      (decide (score n % 2 = 1) ^^ decide (3 * j ≤ score n))) then (1 : ℤ) else 0) +
      (if 128 ≤ score n then 1 else 0) - 1 := by
  by_cases hs : Squarefree n
  · have hlt : score n < 128 := by
      rw [score, (squarefree_iff hn hb).mp hs, mul_zero, add_zero]
      exact (score_bound hn hb).trans (by decide)
    rw [score_parity hs hb]
    have ht := threshold hs hb hl hu hj
    have hc := large_card_le hn hb
    rcases Nat.mod_two_eq_zero_or_one (score n) with he | he <;>
      by_cases hh : 3 * j ≤ score n <;>
      simp [he, hh, hlt.not_ge] <;> omega
  · have hge : 128 ≤ score n := by
      have := mt (squarefree_iff hn hb).mpr hs
      unfold score
      omega
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, hge]

/-- The multiples of `p` among `n + 1, …, n + len`, one 16-bit lane each. -/
@[expose] public def spray (n len p : ℕ) :=
  let r := n % p
  let k := (r + len) / p
  if k = 0 then 0 else
    let front := 65536 ^ (p - 1 - r)
    if k = 1 then front else front * ((65536 ^ (p * k) - 1) / (65536 ^ p - 1))

private lemma spray_geom (n len : ℕ) {p : ℕ} (hp : 0 < p) :
    spray n len p = 65536 ^ (p - 1 - n % p) *
      ∑ i ∈ range ((n % p + len) / p), (65536 ^ p) ^ i := by
  have h2 : 2 ≤ 65536 ^ p := (show 2 ≤ 65536 ^ 1 by decide).trans
    (Nat.pow_le_pow_right (by decide) hp)
  unfold spray
  dsimp only
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · rw [Nat.geomSum_eq h2, pow_mul]

private lemma spray_eq (n len : ℕ) {p : ℕ} (hp : 0 < p) :
    spray n len p = ∑ i ∈ range len, if p ∣ n + i + 1 then 65536 ^ i else 0 := by
  rw [spray_geom n len hp]
  induction len with
  | zero => simp [Nat.div_eq_of_lt (Nat.mod_lt n hp)]
  | succ k ih =>
    have hd : p ∣ n % p + k + 1 ↔ p ∣ n + k + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, add_assoc, add_assoc n,
        Nat.mod_add_mod]
    rw [sum_range_succ (fun i => if p ∣ n + i + 1 then 65536 ^ i else 0), ← ih,
      ← add_assoc, Nat.succ_div, if_congr hd rfl rfl]
    by_cases h : p ∣ n + k + 1
    · rw [ite_eq_left h, ite_eq_left h, sum_range_succ, mul_add, ← pow_mul, ← pow_add]
      have hm := Nat.mul_div_cancel' (hd.mpr h)
      rw [Nat.succ_div, ite_eq_left (hd.mpr h), mul_add, mul_one] at hm
      have hmod := Nat.mod_lt n hp
      rw [show p - 1 - n % p + p * ((n % p + k) / p) = k by omega]
    · simp [h]

/-- The sieve scores of `n + 1, …, n + len`, one 16-bit lane each. -/
@[expose] public def word (n len : ℕ) :=
  (primes.map fun p => weight p * spray n len p + 128 * spray n len (p * p)).sum

private lemma word_eq (n len : ℕ) :
    word n len = ∑ i ∈ range len, score (n + i + 1) * 65536 ^ i := by
  rw [word, ← List.sum_toFinset _ primes_nodup]
  have he : ∀ p ∈ primes.toFinset,
      weight p * spray n len p + 128 * spray n len (p * p) =
      ∑ i ∈ range len, ((if p ∣ n + i + 1 then weight p else 0) +
        (if p * p ∣ n + i + 1 then 128 else 0)) * 65536 ^ i := by
    intro p hp
    have hpos := (mem_primes.mp hp).2.pos
    rw [spray_eq n len hpos, spray_eq n len (Nat.mul_pos hpos hpos),
      mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp [add_mul, ite_mul, mul_ite]
  rw [sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hs : (primes.toFinset.filter (· ∣ n + i + 1)) = small (n + i + 1) := by
    ext p
    simp only [mem_filter, mem_primes, small, Nat.mem_primeFactors]
    tauto
  rw [← sum_mul, sum_add_distrib, ← sum_filter, ← sum_filter, hs, sum_const,
    smul_eq_mul, score, squares, mul_comm _ 128]

/-- The natural number with `len` 16-bit lanes, each equal to `1`. -/
@[expose] public def ones (len : ℕ) := (65536 ^ len - 1) / 65535

private lemma ones_eq (len : ℕ) : ones len = ∑ i ∈ range len, (65536 : ℕ) ^ i :=
  (Nat.geomSum_eq (show 2 ≤ 65536 by decide) len).symm

private lemma digit {len i : ℕ} (hi : i < len) (f : ℕ → ℕ) (hf : ∀ k < len, f k < 65536) :
    (∑ k ∈ range len, f k * 65536 ^ k) / 65536 ^ i % 65536 = f i := by
  induction len generalizing i f with
  | zero => omega
  | succ l ih =>
    rw [sum_range_succ', add_comm, pow_zero, mul_one]
    simp only [pow_succ, ← mul_assoc, ← sum_mul]
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hf _ (by omega))]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide),
        Nat.div_eq_of_lt (hf _ (by omega)), zero_add]
      exact ih (by omega) (fun k => f (k + 1)) (fun k hk => hf _ (by omega))

private lemma ones_digit {len i : ℕ} (hi : i < len) : ones len / 65536 ^ i % 65536 = 1 := by
  simpa only [ones_eq, one_mul] using digit hi (fun _ => 1) (by intros; decide)

private lemma digits_sum (x k : ℕ) :
    x % 65536 ^ k = ∑ i ∈ range k, x / 65536 ^ i % 65536 * 65536 ^ i := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [Nat.mod_pow_succ, ih, sum_range_succ, mul_comm (65536 ^ k)]

private lemma parity_bit {x d i : ℕ} (hd : x / 65536 ^ i % 65536 = d) :
    x.testBit (16 * i) = decide (d % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_mul, ← hd,
    Nat.mod_mod_of_dvd _ (show 2 ∣ 65536 by decide)]
  rfl

/-- For `len < 65535`: the number of the first `len` 16-bit lanes of `x` whose lowest bit is set. -/
@[expose] public def count (len x : ℕ) := (x &&& ones len) % 65535

private lemma count_eq {len : ℕ} (hl : len < 65535) (x : ℕ) :
    count len x = ∑ i ∈ range len, if x.testBit (16 * i) then 1 else 0 := by
  have hlt : x &&& ones len < 65536 ^ len := by
    refine Nat.and_le_right.trans_lt ((Nat.div_le_self _ _).trans_lt ?_)
    have : 0 < 65536 ^ len := by positivity
    omega
  have he : x &&& ones len = ∑ i ∈ range len,
      (if x.testBit (16 * i) then 1 else 0) * 65536 ^ i := by
    rw [← Nat.mod_eq_of_lt hlt, digits_sum]
    refine sum_congr rfl fun i hi => ?_
    have hand : (x &&& ones len) / 65536 ^ i % 65536 =
        (x / 65536 ^ i % 65536) &&& (ones len / 65536 ^ i % 65536) := by
      rw [show 65536 = 2 ^ 16 by decide, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]
    rw [hand, ones_digit (mem_range.mp hi), Nat.and_one_is_mod, parity_bit rfl]
    rcases Nat.mod_two_eq_zero_or_one (x / 65536 ^ i % 65536) with h | h <;> simp [h]
  have hsum : (∑ i ∈ range len, if x.testBit (16 * i) then 1 else 0) < 65535 := by
    refine lt_of_le_of_lt ?_ hl
    calc _ ≤ ∑ _i ∈ range len, 1 := sum_le_sum fun _ _ => by split <;> simp
      _ = len := by simp
  rw [count, he, sum_nat_mod]
  have hmod (i : ℕ) (_ : i ∈ range len) :
      ((if x.testBit (16 * i) then 1 else 0) * 65536 ^ i) % 65535 =
        (if x.testBit (16 * i) then 1 else 0) := by
    split
    · rw [one_mul, Nat.pow_mod, show 65536 % 65535 = 1 by decide, one_pow]; rfl
    · simp
  rw [sum_congr rfl hmod, Nat.mod_eq_of_lt hsum]

/-- For lanes below `2^15` and `c ≤ 2^15`: bit `16 i` is set exactly when lane `i` is `≥ c`. -/
@[expose] public def flags (len x c : ℕ) := (x + (32768 - c) * ones len) >>> 15

private lemma flags_bit {n len i c : ℕ} (hi : i < len) (hb : n + len < 2160535)
    (hc : c ≤ 32768) :
    (flags len (word n len) c).testBit (16 * i) = decide (c ≤ score (n + i + 1)) := by
  have hd : (word n len + (32768 - c) * ones len) / 65536 ^ i % 65536 =
      score (n + i + 1) + (32768 - c) := by
    rw [word_eq, ones_eq, mul_sum, ← sum_add_distrib]
    simp only [← add_mul]
    refine digit hi (fun k => score (n + k + 1) + (32768 - c)) ?_
    intro k hk
    have := score_lt (n := n + k + 1) (by omega) (by omega)
    omega
  rw [flags, Nat.testBit_shiftRight, ← Nat.testBit_div_two_pow,
    pow_mul, ← show 65536 = 2 ^ 16 by decide]
  rw [← show ((word n len + (32768 - c) * ones len) / 65536 ^ i % 65536).testBit 15 =
        ((word n len + (32768 - c) * ones len) / 65536 ^ i).testBit 15 by
        exact Nat.testBit_mod_two_pow _ 16 15, hd, Nat.testBit_eq_decide_div_mod_eq]
  have := score_lt (n := n + i + 1) (by omega) (by omega)
  exact decide_eq_decide.mpr (by omega)

/-- The packed-sieve value of `μ(n + 1) + ⋯ + μ(n + len)`, exact on the ranges `check` uses. -/
@[expose] public def block (j n len : ℕ) : ℤ :=
  let w := word n len
  let z := flags len w 128
  let s := flags len w (3 * j)
  2 * (count len ((z ^^^ ones len) &&& (w ^^^ s)) : ℤ) + count len z - len

private lemma block_eq {j n len : ℕ} (hl : len < 65535) (hb : n + len < 2160535)
    (hlo : 2 ^ j ≤ n + 1) (hhi : n + len < 2 ^ (j + 1)) (hj : j ≤ 21) :
    block j n len = ∑ i ∈ range len, μ (n + i + 1) := by
  simp only [block, count_eq hl, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
  rw [← sum_add_distrib, ← show (∑ _i ∈ range len, (1 : ℤ)) = len by simp, ← sum_sub_distrib]
  refine sum_congr rfl fun i h => ?_
  have hi := mem_range.mp h
  have hd : word n len / 65536 ^ i % 65536 = score (n + i + 1) := by
    rw [word_eq]
    refine digit hi (fun k => score (n + k + 1)) fun k hk => ?_
    exact (score_lt (by omega) (by omega)).trans (by decide)
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
    flags_bit hi hb (by decide), flags_bit hi hb (by omega),
    parity_bit (ones_digit hi), parity_bit hd,
    decode (n := n + i + 1) (by omega) (by omega) (by omega) (by omega) hj]
  simp

/-- `M n = ∑_{i < n} μ(i + 1)`, the Mertens function at a natural number. -/
@[expose] public def M (n : ℕ) : ℤ := ∑ i ∈ range n, μ (i + 1)

private lemma M_sub {a b : ℕ} (hab : a ≤ b) :
    M b - M a ≤ (b : ℤ) - a ∧ (a : ℤ) - b ≤ M b - M a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [M, sum_range_add, ← M, add_sub_cancel_left]
  have h : |∑ i ∈ range d, μ (a + i + 1)| ≤ (d : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i ∈ range d, (1 : ℤ) := sum_le_sum fun _ _ => ArithmeticFunction.abs_moebius_le_one
      _ = (d : ℤ) := by simp
  rw [abs_le] at h
  omega

/-- A bound for `2 |M m|` inside a stride, from the values of `M` at its two ends. -/
@[expose] public def budget (a b : ℤ) (len : ℕ) :=
  if len = 1 then 2 * b.natAbs else (a + b).natAbs + len

private lemma budget_bound {n m len : ℕ} (hn : n < m) (hm : m ≤ n + len) :
    2 * (M m).natAbs ≤ budget (M n) (M (n + len)) len := by
  rw [budget]
  split
  · rw [show m = n + len by omega]
  · have := M_sub hn.le
    have := M_sub hm
    omega

/-- The test that a budget `w` from `l` on gives the bound `0.10917 u / log u`. -/
@[expose] public def fits (j l w : ℕ) : Prop :=
  2 ≤ j ∧ w * 5000 * ((7 * j - 10) * 2 ^ j + 10 * l) ≤ 10917 * l * 2 ^ j

/-- `fits` is decidable. -/
public instance instDecidableFits (j l w : ℕ) : Decidable (fits j l w) := by
  unfold fits
  infer_instance

/-- `M n = a`, and every `m ≤ n` with `685 ≤ m` passes the budget tests. -/
@[expose] public def Certified (n : ℕ) (a : ℤ) : Prop :=
  M n = a ∧ ∀ m, m ≤ n → 685 ≤ m →
    ∃ j l w, 0 < l ∧ l ≤ m ∧ 2 * (M m).natAbs ≤ w ∧ fits j l w ∧ (8192 ≤ m → 200 * w ≤ 3 * l)

/-- The length of the next stride of the certificate check. -/
@[expose] public def stride (j n b : ℕ) :=
  let denom := if j ≤ 12 then 128 else if j = 13 then 160 else if j ≤ 15 then 112 else 80
  let limit := if n < 684 then 684 - n else if n < 700 then 1
    else min 8192 ((n + 1) / denom)
  min limit (min (b - n) (2 ^ (j + 1) - 1 - n))

/-- The certificate check: `fuel` strides from `n` with `M n = a`, ending at `b` with `M b = v`. -/
@[expose] public def check : ℕ → ℕ → ℤ → ℕ → ℤ → Bool
  | 0, n, a, b, v => n == b && a == v
  | fuel + 1, n, a, b, v =>
    if n = b then a == v else
      let j := (n + 1).log2
      let len := stride j n b
      let a' := a + block j n len
      decide (len < 65535 ∧ n + len < 2160535 ∧ 2 ^ j ≤ n + 1 ∧ n + len < 2 ^ (j + 1) ∧
        j ≤ 21 ∧ (n + len < 685 ∨ fits j (n + 1) (budget a a' len)) ∧
        (n + len < 8192 ∨ 200 * budget a a' len ≤ 3 * (n + 1))) &&
        check fuel (n + len) a' b v

/-- A successful `check` carries `Certified` from its start to its end. -/
public lemma checked {fuel n b : ℕ} {a v : ℤ}
    (h : check fuel n a b v = true) (hc : Certified n a) : Certified b v := by
  induction fuel generalizing n a with
  | zero =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1 ▸ h.2 ▸ hc
  | succ fuel ih =>
    rw [check] at h
    split at h
    · simp only [beq_iff_eq] at h
      subst_vars
      exact hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hl, hb, hlo, hhi, hj, hs⟩, h⟩ := h
      apply ih h
      have he : M (n + stride (n + 1).log2 n b) =
          a + block (n + 1).log2 n (stride (n + 1).log2 n b) := by
        rw [block_eq hl hb hlo hhi hj, ← hc.1, M, M, sum_range_add]
      refine ⟨he, fun m hm hm' => ?_⟩
      rcases le_or_gt m n with hmn | hmn
      · exact hc.2 m hmn hm'
      · refine ⟨(n + 1).log2, n + 1, _, Nat.succ_pos _, hmn, budget_bound hmn hm, ?_⟩
        rw [he, hc.1]
        exact ⟨hs.1.resolve_left (by omega), fun _ => hs.2.resolve_left (by omega)⟩

/-- The certificate holds at `0`. -/
public lemma start : Certified 0 0 := by
  exact ⟨by simp [M], fun m hm hm' => by omega⟩

/-- A budget that passes `fits` bounds `w log u` by `0.21834 u`. -/
public lemma fits_log {j l w : ℕ} {u : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hu : 1 < u)
    (hfit : fits j l w) : (w : ℝ) * Real.log u ≤ 0.21834 * u := by
  obtain ⟨hj, h⟩ := hfit
  have hB : 0 < (2 : ℝ) ^ j := by positivity
  have hL : 0 < (l : ℝ) := by exact_mod_cast hl
  have hu0 : 0 < u := by linarith
  have hJ : 0 ≤ 7 * (j : ℝ) - 10 := by
    have : 2 ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hlog : Real.log u * 2 ^ j ≤ (7 * j - 10) / 10 * 2 ^ j + u := by
    have ht := Real.log_le_sub_one_of_pos (div_pos hu0 hB)
    rw [Real.log_div hu0.ne' hB.ne', Real.log_pow] at ht
    have hj2 : (j : ℝ) * Real.log 2 ≤ j * (7 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
    have hb : Real.log u - (7 * j - 10) / 10 ≤ u / 2 ^ j := by linarith
    linarith only [(le_div_iff₀ hB).mp hb]
  have hr := (Nat.cast_le (α := ℝ)).mpr h
  push_cast [Nat.cast_sub (show 10 ≤ 7 * j by omega)] at hr
  have hgap := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) w) hJ) hB.le)
    (sub_nonneg.mpr hlu)
  apply le_of_mul_le_mul_right _ (mul_pos hB hL)
  linarith only [mul_le_mul_of_nonneg_right hr hu0.le, hgap,
    mul_le_mul_of_nonneg_left hlog (mul_nonneg (Nat.cast_nonneg (α := ℝ) w) hL.le)]

/-- `mertensSum u = M ⌊u⌋₊`. -/
public lemma M_eq (u : ℝ) : mertensSum u = (M ⌊u⌋₊ : ℝ) := by
  have hc : Icc 1 ⌊u⌋₊ = Ico 1 (⌊u⌋₊ + 1) := by
    ext i
    simp only [mem_Icc, mem_Ico, Nat.lt_succ_iff]
  rw [mertensSum, hc, sum_Ico_eq_sum_range, M, Int.cast_sum]
  simp [add_comm]

end MetaMathlibExt.MertensSieve.Internal
