/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic

/-!
# Primes for which two has small odd order

For positive `x`, fewer than `0.00754 x^(4/5)` primes `2 < p ≤ x` have odd order of `2`
strictly greater than `1` and at most `p^(2/5)`.

## References

* [X. Cheng, P. Kinlaw and D. Nguyen, *The Reciprocal Sum of Even Pseudoprimes*
  (Lemma 10)][chengKinlawNguyen2026].
-/

namespace MetaMathlibExt

open Finset

-- Distinct primes in a single order class divide the same Mersenne number.
private theorem dvd_mersenne_iff {p j : ℕ} : p ∣ 2 ^ j - 1 ↔ orderOf (2 : ZMod p) ∣ j := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_two_pow : 1 ≤ 2 ^ j),
    ← ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

private theorem card_le_log_of_prime_dvd {s : Finset ℕ} {n b : ℕ} (hn : n ≠ 0) (hb : 1 < b)
    (h : ∀ p ∈ s, p.Prime ∧ p ∣ n ∧ b ≤ p) : s.card ≤ Nat.log b n := by
  apply (Nat.le_log_iff_pow_le hb hn).2
  calc
    b ^ s.card = ∏ _p ∈ s, b := by simp
    _ ≤ ∏ p ∈ s, p := prod_le_prod fun p hp => (h p hp).2.2
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) <|
      (prod_dvd_prod_of_subset _ _ _ fun p hp =>
        Nat.mem_primeFactors.mpr ⟨(h p hp).1, (h p hp).2.1, hn⟩).trans n.prod_primeFactors_dvd

-- Strip factors coming from proper divisors of the order. None contains a prime of exact order m.
private def strip (m : ℕ) (qs : List ℕ) (v : ℕ) : ℕ :=
  qs.foldl (fun n q => if 1 < q ∧ q ∣ m then n / n.gcd (2 ^ (m / q) - 1) else n) v

private def corePart (m : ℕ) := strip m [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] (2 ^ m - 1)

private theorem dvd_strip {p m v : ℕ} (hp : p.Prime) (hm : 0 < m)
    (ho : orderOf (2 : ZMod p) = m) (hv : p ∣ v) (qs : List ℕ) : p ∣ strip m qs v := by
  induction qs generalizing v with
  | nil => exact hv
  | cons q qs ih =>
    apply ih
    dsimp only
    split
    · rename_i h
      have hnd : ¬ p ∣ v.gcd (2 ^ (m / q) - 1) := by
        intro h'
        have hd := dvd_mersenne_iff.mp (h'.trans (Nat.gcd_dvd_right ..))
        rw [ho] at hd
        exact (Nat.div_lt_self hm h.1).not_ge (Nat.le_of_dvd (Nat.div_pos
          (Nat.le_of_dvd hm h.2) (by omega)) hd)
      exact (hp.dvd_mul.mp (show p ∣ v / v.gcd (2 ^ (m / q) - 1) * _ by
        rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left ..)])).resolve_right hnd
    · exact hv

private theorem strip_pos {v : ℕ} (hv : 0 < v) (m : ℕ) (qs : List ℕ) : 0 < strip m qs v := by
  induction qs generalizing v with
  | nil => exact hv
  | cons q qs ih =>
    apply ih
    dsimp only
    split
    · exact Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ hv)
    · exact hv

-- Evaluate the product of a short arithmetic progression by reduction of its polynomial
-- at a fixed large integer B modulo B - t. This batches thirty-two trial divisors at a time.
private def lineProd (d t : ℕ) : ℕ → ℕ
  | 0 => 1
  | w + 1 => (t + w * d) * lineProd d t w

private theorem lineProd_congr {d a b z : ℕ} (h : a ≡ b [MOD z]) (w : ℕ) :
    lineProd d a w ≡ lineProd d b w [MOD z] := by
  induction w with
  | zero => rfl
  | succ w ih => exact (h.add_right (w * d)).mul ih

private theorem lineProd_le {d t u : ℕ} (w : ℕ) (h : t + w * d ≤ u) :
    lineProd d t w ≤ u ^ w := by
  induction w with
  | zero => simp [lineProd]
  | succ w ih =>
    rw [Nat.succ_mul] at h
    rw [lineProd, pow_succ']
    exact Nat.mul_le_mul (by omega) (ih (by omega))

private theorem dvd_lineProd {d t i w : ℕ} (hi : i < w) : t + i * d ∣ lineProd d t w := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [lineProd]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact dvd_mul_of_dvd_right (ih h) _
    · exact dvd_mul_right ..

private def blocks (v d B P : ℕ) : ℕ → ℕ → ℕ
  | 0, t => P % (B - t)
  | h + 1, t => (blocks v d B P h t * blocks v d B P h (t + 2 ^ h * 32 * d)) % v

private theorem dvd_blocks {v d U t i h p : ℕ} (hp : p ∣ v) (he : p = t + i * d)
    (hi : i < 2 ^ h * 32) (ht : t + 2 ^ h * 32 * d < U) :
    p ∣ blocks v d (U ^ 32 + U) (lineProd d (U ^ 32 + U) 32) h t := by
  induction h generalizing t i with
  | zero =>
    simp only [pow_zero, one_mul] at hi ht
    let B := U ^ 32 + U
    have hB : t ≤ B := by dsimp [B]; omega
    have hc : t ≡ B [MOD B - t] := (Nat.modEq_iff_dvd' hB).2 dvd_rfl
    have hlt : lineProd d t 32 < B - t := by
      have := lineProd_le 32 ht.le; dsimp [B]; omega
    have hmod : lineProd d B 32 % (B - t) = lineProd d t 32 % (B - t) :=
      (lineProd_congr (d := d) hc 32).symm
    rw [Nat.mod_eq_of_lt hlt] at hmod
    change p ∣ lineProd d B 32 % (B - t)
    rw [hmod, he]
    exact dvd_lineProd hi
  | succ h ih =>
    rw [blocks, Nat.dvd_mod_iff hp]
    rw [pow_succ, show 2 ^ h * 2 * 32 = 2 ^ h * 32 + 2 ^ h * 32 by ring] at hi ht
    rw [Nat.add_mul] at ht
    by_cases j : i < 2 ^ h * 32
    · exact dvd_mul_of_dvd_left (ih he j (by omega)) _
    · refine dvd_mul_of_dvd_right (ih (i := i - 2 ^ h * 32) ?_ (by omega) (by omega)) _
      rw [he, add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]

private def sieveGcd (v d hi : ℕ) : ℕ :=
  let h := (hi / 32).log2 + 1
  let U := 2 + 2 ^ h * 32 * d
  let B := U ^ 32 + U
  v.gcd (blocks v d B (lineProd d B 32) h 1)

private theorem dvd_sieveGcd {p v d k hi : ℕ} (hv : p ∣ v) (hp : p = 1 + k * d) (hk : k ≤ hi) :
    p ∣ sieveGcd v d hi := by
  apply Nat.dvd_gcd hv
  apply dvd_blocks hv hp _ (by omega)
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).1
    ((Nat.div_le_div_right hk).trans_lt (Nat.lt_log2_self (n := hi / 32)))

private def inClass (m p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ orderOf (2 : ZMod p) = m ∧ m ^ 5 ≤ p ^ 2

-- An order-m prime is a divisor of v and is at least b. The logarithmic bound is cheap;
-- near the desired budget, tighten it using p ≡ 1 (mod 2m) and the upper bound on p.
-- The 745 threshold only chooses when to sieve; checkBand checks the actual constant 754.
private def countBound (Y low m acc : ℕ) : ℕ :=
  if m ≤ 1 then 0 else
    let v := corePart m
    let b := (m ^ 5).sqrt
    let c := Nat.log b v
    if Y ≠ 0 ∧ 745 * max low m * max m (low / 2) ≤ 100000 * (acc + c) then
      let hi := ((Y ^ 5).sqrt - 1) / (2 * m)
      min c (if Y ≤ 128 then ((range (hi + 1)).filter fun k =>
        b ≤ 2 * m * k + 1 ∧ v % (2 * m * k + 1) = 0).card
      else Nat.log b (sieveGcd v (2 * m) hi))
    else c

private theorem class_bound {s : Finset ℕ} {Y low m : ℕ} (acc : ℕ) (hm : 1 < m) (hodd : Odd m)
    (hs : ∀ p ∈ s, inClass m p) (hY : Y ≠ 0 → ∀ p ∈ s, p ^ 2 ≤ Y ^ 5) :
    s.card ≤ countBound Y low m acc := by
  classical
  let b := (m ^ 5).sqrt
  let v := corePart m
  have hv : 0 < v := strip_pos (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))) _ _
  have hb : 1 < b := Nat.le_sqrt'.2 <|
    (show 2 ^ 2 ≤ 2 ^ 5 by decide).trans (Nat.pow_le_pow_left hm 5)
  have data (p : ℕ) (hp : p ∈ s) : p.Prime ∧ p ∣ v ∧ b ≤ p := by
    obtain ⟨hpr, _, ho, hpow⟩ := hs p hp
    refine ⟨hpr, dvd_strip hpr (by omega) ho (dvd_mersenne_iff.mpr (ho ▸ dvd_rfl)) _, ?_⟩
    exact (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp ((Nat.sqrt_le' _).trans hpow)
  have hlog := card_le_log_of_prime_dvd hv.ne' hb data
  unfold countBound
  simp only [show ¬ m ≤ 1 by omega, ite_false]
  split
  · rename_i hcheck
    refine le_min hlog ?_
    let d := 2 * m
    let f := fun p : ℕ => (p - 1) / d
    have repr (p : ℕ) (hp : p ∈ s) : d * f p + 1 = p := by
      obtain ⟨hpr, h2, ho, _⟩ := hs p hp
      let primeFact : Fact p.Prime := ⟨hpr⟩
      have hpodd := hpr.eq_two_or_odd'.resolve_left (by omega)
      have hne : (2 : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime 2 p).mpr
        (Nat.coprime_two_left.mpr hpodd)).ne_zero
      have hdiv := ZMod.orderOf_dvd_card_sub_one hne
      rw [ho] at hdiv
      have heven : 2 ∣ p - 1 := by have := Nat.odd_iff.mp hpodd; omega
      have hboth := (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd heven hdiv
      dsimp [d, f]
      rw [Nat.mul_div_cancel' hboth]; omega
    have hinj : Set.InjOn f s := fun i hi j hj he => by rw [← repr i hi, ← repr j hj, he]
    have upper (p : ℕ) (hp : p ∈ s) : f p ≤ ((Y ^ 5).sqrt - 1) / d :=
      Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.le_sqrt'.2 (hY hcheck.1 p hp)) 1)
    split
    · apply card_le_card_of_injOn f _ hinj
      intro p hp
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (upper p hp)), ?_⟩
      rw [show 2 * m * f p + 1 = p from repr p hp]
      exact ⟨(data p hp).2.2, Nat.mod_eq_zero_of_dvd (data p hp).2.1⟩
    · apply card_le_log_of_prime_dvd (Nat.gcd_ne_zero_left hv.ne') hb
      intro p hp
      exact ⟨(data p hp).1, dvd_sieveGcd (data p hp).2.1
        (by change p = 1 + f p * d; rw [Nat.mul_comm (f p), Nat.add_comm 1, repr p hp])
        (upper p hp), (data p hp).2.2⟩
  · exact hlog

-- Check every odd endpoint in the band, carrying a bound for the preceding classes.
private def checkBand (Y low : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | r + 1, m, a =>
    let b := a + countBound Y low m a
    (decide (m < low ∨ 100000 * b < 754 * m ^ 2)) && checkBand Y low r (m + 2) b

private theorem checkBand_sound {Y low r m a n : ℕ} {s : Finset ℕ}
    (hc : checkBand Y low r m a = true) (hm : Odd m) (hn : Odd n) (hl : low ≤ n)
    (hmn : m ≤ n) (hr : n < m + 2 * r)
    (hs : ∀ p ∈ s, let j := orderOf (2 : ZMod p)
      inClass j p ∧ Odd j ∧ 1 < j ∧ m ≤ j ∧ j ≤ n)
    (hY : Y ≠ 0 → ∀ p ∈ s, p ^ 2 ≤ Y ^ 5) : 100000 * (a + s.card) < 754 * n ^ 2 := by
  classical
  induction r generalizing m a s with
  | zero => omega
  | succ r ih =>
    simp only [checkBand, Bool.and_eq_true, decide_eq_true_eq] at hc
    let t := s.filter fun p => orderOf (2 : ZMod p) = m
    let u := s.filter fun p => ¬ orderOf (2 : ZMod p) = m
    have ht : t.card ≤ countBound Y low m a := by
      by_cases h : 1 < m
      · apply class_bound a h hm
        · intro p hp
          obtain ⟨hp, he⟩ := mem_filter.mp hp
          exact he ▸ (hs p hp).1
        · exact fun hY' p hp => hY hY' p (mem_filter.mp hp).1
      · suffices t = ∅ by simp [this]
        exact eq_empty_iff_forall_notMem.mpr fun p hp => by
          obtain ⟨hp, he⟩ := mem_filter.mp hp
          have := (hs p hp).2.2.1; omega
    have hcard : t.card + u.card = s.card := card_filter_add_card_filter_not _
    by_cases he : m = n
    · subst n
      have hu : u = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
        obtain ⟨hp, hne⟩ := mem_filter.mp hp
        exact hne ((hs p hp).2.2.2.1.antisymm (hs p hp).2.2.2.2).symm
      simp [hu] at hcard
      have := hc.1.resolve_left (by omega)
      omega
    · have ho' : Odd (m + 2) := hm.add_even (by decide)
      have step (j : ℕ) (hj : Odd j) (h₁ : m ≤ j) (h₂ : j ≠ m) : m + 2 ≤ j := by
        have := Nat.odd_iff.mp hm; have := Nat.odd_iff.mp hj; omega
      have H := ih hc.2 ho' (step n hn hmn (Ne.symm he)) (by omega) (s := u) (by
        intro p hp
        obtain ⟨hp, hne⟩ := mem_filter.mp hp
        obtain ⟨hc', ho, h1, h2, h3⟩ := hs p hp
        exact ⟨hc', ho, h1, step _ ho h2 hne, h3⟩) (fun h p hp => hY h p (mem_filter.mp hp).1)
      omega

private def bands : List (ℕ × ℕ) :=
  [(8, 1), (16, 7), (32, 15), (64, 31), (128, 63), (256, 127), (512, 255),
    (1024, 511), (2048, 1023), (3072, 2047)]

private def Checked : Prop :=
  (∀ b ∈ bands, checkBand b.1 b.2 (b.1 / 2) 1 0 = true) ∧ checkBand 0 3071 8192 1 0 = true

-- Above the last checked order every prime in the class is at least 2^34.
private theorem large_count (cert : Checked) {n : ℕ} (hn : Odd n) (hn₀ : 3071 ≤ n)
    (s : Finset ℕ) (hs : ∀ p ∈ s, let j := orderOf (2 : ZMod p)
      inClass j p ∧ Odd j ∧ 1 < j ∧ j ≤ n) : 100000 * s.card < 754 * n ^ 2 := by
  classical
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hshort : n < 16385
    · rw [← Nat.zero_add s.card]
      apply checkBand_sound cert.2 (by decide) hn hn₀ (by omega) hshort (s := s) _ (by simp)
      intro p hp
      obtain ⟨hc, ho, h1, hle⟩ := hs p hp
      exact ⟨hc, ho, h1, h1.le, hle⟩
    let t := s.filter fun p => orderOf (2 : ZMod p) = n
    let u := s.filter fun p => ¬ orderOf (2 : ZMod p) = n
    have hprev : 100000 * u.card < 754 * (n - 2) ^ 2 := by
      apply ih (n - 2) (by omega) (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hn; omega))
        (by omega) u
      intro p hp
      obtain ⟨hp, hne⟩ := mem_filter.mp hp
      obtain ⟨hc, ho, h1, hle⟩ := hs p hp
      exact ⟨hc, ho, h1, by have := Nat.odd_iff.mp ho; have := Nat.odd_iff.mp hn; omega⟩
    have hv : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
    have hc : t.card ≤ Nat.log (2 ^ 34) (2 ^ n - 1) := by
      apply card_le_log_of_prime_dvd hv.ne' (by decide)
      intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      obtain ⟨hpr, _, _, hpow⟩ := (hs p hp).1
      rw [he] at hpow
      refine ⟨hpr, dvd_mersenne_iff.mpr (he ▸ dvd_rfl), (Nat.pow_le_pow_iff_left
        (by decide : (2 : ℕ) ≠ 0)).mp ?_⟩
      calc (2 ^ 34) ^ 2 ≤ 16385 ^ 5 := by decide
           _ ≤ n ^ 5 := Nat.pow_le_pow_left (by omega) 5
           _ ≤ p ^ 2 := hpow
    have hp := (Nat.le_log_iff_pow_le (by decide : 1 < 2 ^ 34) hv.ne').1 hc
    rw [← Nat.pow_mul] at hp
    have ht := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (hp.trans_lt (Nat.sub_lt (by positivity) (by decide)))
    have hcard : t.card + u.card = s.card := card_filter_add_card_filter_not _
    obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [hk, Nat.add_sub_cancel] at hprev
    rw [hk] at ht ⊢
    nlinarith only [hprev, ht, hcard]

private theorem integer_count (cert : Checked) {n : ℕ} (hn : Odd n) (s : Finset ℕ)
    (hs : ∀ p ∈ s, let j := orderOf (2 : ZMod p)
      inClass j p ∧ Odd j ∧ 1 < j ∧ j ≤ n) (hu : ∀ p ∈ s, p ^ 2 ≤ (n + 2) ^ 5) :
    100000 * s.card < 754 * n ^ 2 := by
  by_cases h : 3071 ≤ n
  · exact large_count cert hn h s hs
  have hpos := Nat.odd_iff.mp hn
  obtain ⟨b, hb, hlow, hhi⟩ : ∃ b ∈ bands, b.2 ≤ n ∧ n + 2 ≤ b.1 := by
    simp [bands]; omega
  rw [← Nat.zero_add s.card]
  apply checkBand_sound (cert.1 b hb) (by decide) hn hlow (by omega) (by omega) (s := s)
  · intro p hp
    obtain ⟨hc, ho, h1, hj⟩ := hs p hp
    exact ⟨hc, ho, h1, h1.le, hj⟩
  · exact fun _ p hp => (hu p hp).trans (Nat.pow_le_pow_left hhi 5)

-- The finite checks use only kernel arithmetic. The final band needs no size cutoff on p.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks all odd endpoints through 16383 and the bounded divisor sieves.
private theorem checked : Checked := by
  constructor
  · intro b hb
    simp only [bands, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      as_aux_lemma => decide +kernel
  · decide +kernel

open scoped Classical in
/-- **Primes with odd order of 2 of small size.** Write $\ell_2(p)$ for the multiplicative
order of $2$ modulo a prime $p$. For every real $x > 0$, the number of primes $p$ with
$2 < p \le x$ such that $\ell_2(p)$ is odd and $1 < \ell_2(p) \le p^{2/5}$ is less than
$0.00754\, x^{4/5}$.

The hypothesis $x > 0$ cannot be dropped: at $x = 0$ both sides are $0$, so the strict
inequality fails.

Source: Cheng, Kinlaw and Nguyen, *The Reciprocal Sum of Even Pseudoprimes*, Journal of
Integer Sequences 29 (2026), Article 26.1.3, Lemma 10 (`jis-2026-26.1.3-lem-10`). -/
public theorem orderOfTwo_odd_small_count_lt {x : ℝ} (hx : 0 < x) :
    ((((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ 2 < p ∧
        Odd (orderOf (2 : ZMod p)) ∧ (1 : ℝ) < orderOf (2 : ZMod p) ∧
        (orderOf (2 : ZMod p) : ℝ) ≤ (p : ℝ) ^ (2 / 5 : ℝ)).card : ℕ) : ℝ) <
      754 / 100000 * x ^ (4 / 5 : ℝ) := by
  classical
  let y := x ^ (2 / 5 : ℝ)
  let s := (Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ 2 < p ∧
    Odd (orderOf (2 : ZMod p)) ∧ (1 : ℝ) < orderOf (2 : ZMod p) ∧
    (orderOf (2 : ZMod p) : ℝ) ≤ (p : ℝ) ^ (2 / 5 : ℝ)
  change (s.card : ℝ) < _
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  have hy₂ : y ^ 2 = x ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_mul_natCast hx.le]; norm_num
  rw [← hy₂]
  rcases s.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, card_empty, Nat.cast_zero]; positivity
  have prime_data (p : ℕ) (hp : p ∈ s) :
      inClass (orderOf (2 : ZMod p)) p ∧ Odd (orderOf (2 : ZMod p)) ∧
      1 < orderOf (2 : ZMod p) ∧ (orderOf (2 : ZMod p) : ℝ) ≤ y ∧ (p : ℝ) ≤ x := by
    obtain ⟨hwin, hpr, hp₂, ho, h₁, hsize⟩ := mem_filter.mp hp
    have hpx := (Nat.le_floor_iff hx.le).mp (mem_Icc.mp hwin).2
    have hpow := pow_le_pow_left₀ (by positivity) hsize 5
    rw [← Real.rpow_mul_natCast (by positivity)] at hpow
    norm_num at hpow
    exact ⟨⟨hpr, hp₂, rfl, by exact_mod_cast hpow⟩, ho, by exact_mod_cast h₁,
      hsize.trans (Real.rpow_le_rpow (by positivity) hpx (by norm_num)), hpx⟩
  obtain ⟨p, hp⟩ := hne
  have hfloor := Nat.le_floor (prime_data p hp).2.2.2.1
  -- The largest odd integer not exceeding y indexes the last order class.
  let n := 2 * ((⌊y⌋₊ - 1) / 2) + 1
  have h₁ := (prime_data p hp).2.2.1
  have hn : Odd n := ⟨_, rfl⟩
  have hnf : n ≤ ⌊y⌋₊ := by dsimp [n]; omega
  have hny := (Nat.le_floor_iff hy.le).mp hnf
  have hyn : y < (n : ℝ) + 2 := by
    have h := Nat.lt_floor_add_one y
    have h' : ⌊y⌋₊ + 1 ≤ n + 2 := by dsimp [n]; omega
    exact h.trans_le (by exact_mod_cast h')
  have hcount := integer_count checked hn s (by
    intro q hq
    obtain ⟨hc, ho, h1, hle, _⟩ := prime_data q hq
    have := Nat.le_floor hle; have := Nat.odd_iff.mp ho
    exact ⟨hc, ho, h1, by dsimp [n]; omega⟩) (by
    intro q hq
    have hsq := pow_le_pow_left₀ (by positivity) (prime_data q hq).2.2.2.2 2
    have hy₅ : y ^ 5 = x ^ 2 := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
    rw [← hy₅] at hsq
    exact_mod_cast hsq.trans (pow_le_pow_left₀ hy.le hyn.le 5))
  have hreal : (100000 : ℝ) * s.card < 754 * (n : ℝ) ^ 2 := by exact_mod_cast hcount
  linarith [pow_le_pow_left₀ (show (0 : ℝ) ≤ n by positivity) hny 2]

end MetaMathlibExt
