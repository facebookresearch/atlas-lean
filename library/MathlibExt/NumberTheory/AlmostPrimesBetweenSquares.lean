/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.AlmostPrime
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.DyadicPrimeReciprocal

/-!
# A finite sieve for almost primes between consecutive squares

A wheel removes several small primes by inclusion-exclusion. In the initial range we
sieve out every prime smaller than the fourth root of the upper endpoint. To go further,
count hits by primes and their squares up to a cube-root cutoff: an integer with four
prime factors must have at least two hits. Beyond 2048 we group the primes into dyadic
blocks and use smaller wheels on the shorter progressions. Each certificate covers a
range of square intervals, independent of the left endpoint modulo the wheel.

## References

* [P. J. Campbell, *On the Existence of Integers with at Most 3 Prime Factors Between
  Every Pair of Consecutive Squares* (Theorem 1.1)][campbell2026squares].
-/

namespace Nat.SquareInterval

open Finset

private def survivors (a h D d : ℕ) : Finset ℕ :=
  (Ioc a (a + h)).filter fun m => d ∣ m ∧ D.Coprime m

private lemma count_one (a h d : ℕ) :
    #(survivors a h 1 d) + a / d = (a + h) / d := by
  have he := Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) (Nat.le_add_right a h)
  have hd : Disjoint (Ioc 0 a) (Ioc a (a + h)) := Ioc_disjoint_Ioc_of_le le_rfl
  have hs : survivors a h 1 d = (Ioc a (a + h)).filter (d ∣ ·) := by
    ext m
    simp [survivors]
  rw [hs, ← Nat.Ioc_filter_dvd_card_eq_div a d, ← Nat.Ioc_filter_dvd_card_eq_div (a + h) d,
    ← he, filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
    add_comm]

private lemma count_split (a h D d p : ℕ) (hp : p.Prime) (hpd : p.Coprime d) :
    #(survivors a h D (p * d)) + #(survivors a h (p * D) d) = #(survivors a h D d) := by
  have h₁ : (survivors a h D d).filter (p ∣ ·) = survivors a h D (p * d) := by
    ext m
    simp only [survivors, mem_filter]
    exact ⟨fun ⟨⟨hi, hd, hc⟩, hm⟩ => ⟨hi, hpd.mul_dvd_of_dvd_of_dvd hm hd, hc⟩,
      fun ⟨hi, hm, hc⟩ => ⟨⟨hi, dvd_trans (dvd_mul_left d p) hm, hc⟩,
        dvd_trans (dvd_mul_right p d) hm⟩⟩
  have h₂ : (survivors a h D d).filter (fun m => ¬ p ∣ m) = survivors a h (p * D) d := by
    ext m
    simp only [survivors, mem_filter, coprime_mul_iff_left, hp.coprime_iff_not_dvd]
    tauto
  rw [← h₁, ← h₂, card_filter_add_card_filter_not]

private def mainTerm (h : ℕ) (s : List ℕ) := h * (s.map (· - 1)).prod

private def err (s : List ℕ) := s.prod * 2 ^ s.length

-- Scale by d times the wheel modulus so all bounds are integral.
private lemma count_bounds (a h : ℕ) (s : List ℕ) (hs : s.Nodup) (hp : ∀ p ∈ s, p.Prime)
    (d : ℕ) (hd : 0 < d) (hc : s.prod.Coprime d) :
    mainTerm h s ≤ d * s.prod * #(survivors a h s.prod d) + d * err s ∧
    d * s.prod * #(survivors a h s.prod d) ≤ mainTerm h s + d * err s := by
  induction s generalizing d with
  | nil =>
    simp only [mainTerm, err, List.map_nil, List.prod_nil, List.length_nil, pow_zero, mul_one]
    have he := congrArg (d * ·) (count_one a h d)
    rw [mul_add] at he
    constructor <;> linarith [Nat.mul_div_le a d, Nat.mul_div_le (a + h) d,
      Nat.lt_mul_div_succ a hd, Nat.lt_mul_div_succ (a + h) hd]
  | cons p s ih =>
    obtain ⟨hnot, hs⟩ := List.nodup_cons.mp hs
    obtain ⟨hpr, hp⟩ := List.forall_mem_cons.mp hp
    obtain ⟨hpd, hsd⟩ := coprime_mul_iff_left.mp (show (p * s.prod).Coprime d from hc)
    have hsp : s.prod.Coprime p := coprime_list_prod_left_iff.mpr fun q hq =>
      (coprime_primes (hp q hq) hpr).mpr (by rintro rfl; exact hnot hq)
    obtain ⟨hl, hu⟩ := ih hs hp d hd hsd
    obtain ⟨hl', hu'⟩ := ih hs hp (p * d) (Nat.mul_pos hpr.pos hd) (hsp.mul_right hsd)
    have hm : mainTerm h (p :: s) + mainTerm h s = p * mainTerm h s := by
      simp only [mainTerm, List.map_cons, List.prod_cons]
      conv_rhs =>
        lhs
        rw [← Nat.sub_add_cancel hpr.one_le]
      ring
    have he : err (p :: s) = 2 * p * err s := by
      simp only [err, List.prod_cons, List.length_cons, pow_succ]
      ring
    have hc' := congrArg (p * d * s.prod * ·) (count_split a h s.prod d p hpr hpd)
    rw [he, List.prod_cons]
    constructor
    · linarith only [hm, hc', Nat.mul_le_mul_left p hl, hu']
    · linarith only [hm, hc', Nat.mul_le_mul_left p hu, hl']

-- For d > 110, a gcd with 110! cheaply excludes many composite candidates.
private def candidate (D d : ℕ) : Bool :=
  decide (2 ≤ d ∧ D.Coprime d ∧ (d ≤ 110 ∨ d.Coprime (Nat.factorial 110)))

private def cost (D M E : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => cost D M E b + if candidate D b then M / b + E else 0

private lemma exists_rough (a h B : ℕ) (s : List ℕ) (hs : s.Nodup) (hp : ∀ p ∈ s, p.Prime)
    (hc : cost s.prod (mainTerm h s) (err s) B + err s < mainTerm h s) :
    ∃ m ∈ Ioc a (a + h), ∀ d : ℕ, d.Prime → d ∣ m → B ≤ d := by
  let t := (range B).filter (fun d => candidate s.prod d)
  have he : ∀ b, cost s.prod (mainTerm h s) (err s) b =
      ∑ d ∈ (range b).filter (fun d => candidate s.prod d), (mainTerm h s / d + err s) := by
    intro b
    rw [sum_filter]
    induction b with
    | zero => simp [cost]
    | succ b ih => rw [cost, sum_range_succ, ih]
  by_contra! hn
  have sub : survivors a h s.prod 1 ⊆ t.biUnion (survivors a h s.prod) := by
    intro m hm
    obtain ⟨hi, _, hg⟩ := mem_filter.mp hm
    obtain ⟨d, hd, hdv, hlt⟩ := hn m hi
    have hcan : candidate s.prod d := by
      exact decide_eq_true ⟨hd.two_le, hg.of_dvd_right hdv,
        (le_or_gt d 110).imp_right hd.coprime_factorial_of_lt⟩
    exact mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_range.mpr hlt, hcan⟩,
      mem_filter.mpr ⟨hi, hdv, hg⟩⟩
  have hle := Nat.mul_le_mul_left s.prod ((card_le_card sub).trans card_biUnion_le)
  rw [Finset.mul_sum] at hle
  have hbound : s.prod * #(survivors a h s.prod 1) ≤ cost s.prod (mainTerm h s) (err s) B := by
    rw [he]
    refine hle.trans (sum_le_sum fun d hmem => ?_)
    have hg' := (mem_filter.mp hmem).2
    simp only [candidate, decide_eq_true_eq] at hg'
    obtain ⟨hd, hg, _⟩ := hg'
    have hd' : 0 < d := by omega
    rw [← Nat.add_mul_div_left _ _ hd', Nat.le_div_iff_mul_le hd']
    simpa only [mul_assoc, mul_left_comm, mul_comm] using (count_bounds a h s hs hp d hd' hg).2
  have hl := (count_bounds a h s hs hp 1 (by decide) (coprime_one_right _)).1
  rw [one_mul, one_mul] at hl
  omega

/-- A number strictly between the squares of `n` and `n + 1` has at most three prime
factors, counted with multiplicity, if the square of each prime divisor exceeds `n`. -/
public theorem isAtMostAlmostPrime_of_rough {n m : ℕ} (hl : n ^ 2 < m) (hu : m < (n + 1) ^ 2)
    (hr : ∀ p : ℕ, p.Prime → p ∣ m → n < p ^ 2) : IsAtMostAlmostPrime 3 m := by
  have hm := Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hl)
  refine ⟨hm, ?_⟩
  rw [ArithmeticFunction.cardFactors_apply]
  by_contra! h
  have hp : m.minFac.Prime := minFac_prime (by
    rintro rfl
    simp at h)
  have hs := hr _ hp (minFac_dvd m)
  apply hu.not_ge
  calc
    (n + 1) ^ 2 ≤ (m.minFac ^ 2) ^ 2 := Nat.pow_le_pow_left hs 2
    _ = m.minFac ^ 4 := by rw [← pow_mul]
    _ ≤ m.minFac ^ m.primeFactorsList.length := Nat.pow_le_pow_right hp.pos h
    _ ≤ m.primeFactorsList.prod := List.pow_length_le_prod _ _ fun p hmem =>
      minFac_le_of_dvd (prime_of_mem_primeFactorsList hmem).two_le
        (dvd_of_mem_primeFactorsList hmem)
    _ = m := prod_primeFactorsList hm

private lemma extend (l B : ℕ) (s : List ℕ)
    (cert : s.Nodup ∧ (∀ p ∈ s, p.Prime) ∧
      cost s.prod (mainTerm (2 * l) s) (err s) B + err s < mainTerm (2 * l) s)
    (prev : ∀ n : ℕ, 0 < n → n < l →
      ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m) :
    ∀ n : ℕ, 0 < n → n < B ^ 2 →
      ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m := by
  intro n hn hB
  by_cases h : n < l
  · exact prev n hn h
  obtain ⟨m, hm, hr⟩ := exists_rough (n ^ 2) (2 * l) B s cert.1 cert.2.1 cert.2.2
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hm
  have ht : m < (n + 1) ^ 2 := by nlinarith
  refine ⟨m, hl, ht, isAtMostAlmostPrime_of_rough hl ht fun p hp hd => ?_⟩
  exact hB.trans_le (Nat.pow_le_pow_left (hr p hp hd) 2)

-- The kernel evaluates the entire sequence of finite wheel bounds in this proof.
/-- For each positive integer `n < 10687²`, the open interval between `n²` and `(n + 1)²`
contains an integer with at most three prime factors counted with multiplicity. -/
private theorem initial_range :
    ∀ n : ℕ, 0 < n → n < 10687 ^ 2 →
      ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m := by
  refine extend 96805921 10687 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] (by decide +kernel) ?_
  refine extend 75151561 9839 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] (by decide +kernel) ?_
  refine extend 52113961 8669 [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide +kernel) ?_
  refine extend 27678121 7219 [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide +kernel) ?_
  refine extend 11580409 5261 [2, 3, 5, 7, 11, 13, 17, 19] (by decide +kernel) ?_
  refine extend 8567329 3403 [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide +kernel) ?_
  refine extend 5812921 2927 [2, 3, 5, 7, 11, 13, 17, 19] (by decide +kernel) ?_
  refine extend 3157729 2411 [2, 3, 5, 7, 11, 13, 17, 19] (by decide +kernel) ?_
  refine extend 1495729 1777 [2, 3, 5, 7, 11, 13, 17] (by decide +kernel) ?_
  refine extend 537289 1223 [2, 3, 5, 7, 11, 13, 17] (by decide +kernel) ?_
  refine extend 146689 733 [2, 3, 5, 7, 11, 13] (by decide +kernel) ?_
  refine extend 32761 383 [2, 3, 5, 7, 11] (by decide +kernel) ?_
  refine extend 6241 181 [2, 3, 5, 7] (by decide +kernel) ?_
  refine extend 1369 79 [2, 3, 5] (by decide +kernel) ?_
  refine extend 289 37 [2, 3, 5] (by decide +kernel) ?_
  refine extend 81 17 [2, 3] (by decide +kernel) ?_
  refine extend 25 9 [2] (by decide +kernel) ?_
  refine extend 9 5 [2] (by decide +kernel) ?_
  refine extend 3 3 [2] (by decide +kernel) ?_
  intro n hn h
  rcases show n = 1 ∨ n = 2 by omega with rfl | rfl
  · exact ⟨2, by decide, by decide, Nat.prime_two.isAlmostPrime_one.isAtMost (by decide)⟩
  · exact ⟨5, by decide, by decide, (show Nat.Prime 5 by decide).isAlmostPrime_one.isAtMost
      (by decide)⟩

private lemma multiples_le (a h d : ℕ) (hd : 0 < d) :
    #{m ∈ Ioc a (a + h) | d ∣ m} ≤ h / d + 1 := by
  have he := Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) (Nat.le_add_right a h)
  have hj : Disjoint (Ioc 0 a) (Ioc a (a + h)) := Ioc_disjoint_Ioc_of_le le_rfl
  have hx := Nat.Ioc_filter_dvd_card_eq_div (a + h) d
  rw [← he, filter_union, card_union_of_disjoint (hj.mono (filter_subset _ _)
    (filter_subset _ _)), Nat.Ioc_filter_dvd_card_eq_div] at hx
  have hlt : (a + h) / d < a / d + h / d + 2 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    linarith [Nat.lt_mul_div_succ a hd, Nat.lt_mul_div_succ h hd]
  omega

-- Telescoping the integer quotients gives a bound with no prime-counting input.
/-- The total number of hits of the squares of integers in `(b,t]` in any length-`h`
interval `(a,a+h]`, plus `⌊h/t⌋`, is bounded by `⌊h/b⌋ + t` when `0 < b ≤ t`. -/
public theorem sum_card_sq_dvd_le {a h b t : ℕ} (hb : 0 < b) (ht : b ≤ t) :
    (∑ p ∈ Ioc b t, #{m ∈ Ioc a (a + h) | p ^ 2 ∣ m}) + h / t ≤ h / b + t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have ht0 := hb.trans_le ht
    have hi : Ioc b (t + 1) = insert (t + 1) (Ioc b t) := by
      ext p
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hi, sum_insert (by simp)]
    let d := (t + 1) ^ 2
    have hd : 0 < d := by unfold d; positivity
    have hm := multiples_le a h d hd
    have hq : h / d + h / (t + 1) ≤ h / t := by
      rw [Nat.le_div_iff_mul_le ht0]
      apply Nat.le_of_mul_le_mul_left _ (show 0 < t + 1 by omega)
      have h₁ : (t + 1) * t * (h / d) ≤ h := by
        have hw : (t + 1) * t ≤ d := by unfold d; nlinarith
        exact (Nat.mul_le_mul_right _ hw).trans (Nat.mul_div_le h d)
      have h₂ := Nat.mul_le_mul_left t (Nat.mul_div_le h (t + 1))
      linarith only [h₁, h₂]
    exact (show #{m ∈ Ioc a (a + h) | d ∣ m} +
      (∑ p ∈ Ioc b t, #{m ∈ Ioc a (a + h) | p ^ 2 ∣ m}) + h / (t + 1) ≤ h / b + (t + 1)
      from by omega)

open scoped ArithmeticFunction.Omega

-- Removing a least prime factor leaves at least three factors. Its new least prime
-- factor is therefore at most B; the two primes need not be distinct.
private lemma two_hits {m B : ℕ} (hm : 0 < m) (hmB : m < B ^ 3) (ho : 4 ≤ Ω m) :
    2 ≤ #{p ∈ primesLE B | p ∣ m} + #{p ∈ primesLE B | p ^ 2 ∣ m} := by
  let p := m.minFac
  have hp : p.Prime := minFac_prime (by rintro rfl; simp at ho)
  obtain ⟨r, hr⟩ : p ∣ m := minFac_dvd m
  have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at hm
  have hl : 3 ≤ r.primeFactorsList.length := by
    rw [hr, ArithmeticFunction.cardFactors_mul hp.ne_zero hr0,
      ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply] at ho
    omega
  let q := r.minFac
  have hq : q.Prime := minFac_prime (by rintro rfl; simp at hl)
  have hqd : q ∣ m := dvd_trans (minFac_dvd r) (by rw [hr]; exact dvd_mul_left _ _)
  have hpq : p ≤ q := minFac_le_of_dvd hq.two_le hqd
  have hqB : q ≤ B := by
    have hs : q ^ 3 ≤ r := calc
      _ ≤ q ^ r.primeFactorsList.length := Nat.pow_le_pow_right hq.pos hl
      _ ≤ r.primeFactorsList.prod := List.pow_length_le_prod _ _ fun d hd =>
        minFac_le_of_dvd (prime_of_mem_primeFactorsList hd).two_le (dvd_of_mem_primeFactorsList hd)
      _ = r := prod_primeFactorsList hr0
    exact ((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
      ((hs.trans (Nat.le_of_dvd hm (by rw [hr]; exact dvd_mul_left _ _))).trans hmB.le))
  have hpm : p ∈ primesLE B := mem_primesLE.mpr ⟨hpq.trans hqB, hp⟩
  have h₁ : p ∈ (primesLE B).filter (· ∣ m) := mem_filter.mpr ⟨hpm, minFac_dvd m⟩
  by_cases he : p = q
  · have h₂ : p ∈ (primesLE B).filter (fun d => d ^ 2 ∣ m) := by
      refine mem_filter.mpr ⟨hpm, ?_⟩
      rw [hr, sq]
      exact Nat.mul_dvd_mul_left p (show p ∣ r from he.symm ▸ minFac_dvd r)
    exact Nat.add_le_add (Finset.card_pos.mpr ⟨p, h₁⟩) (Finset.card_pos.mpr ⟨p, h₂⟩)
  · have h₂ : q ∈ (primesLE B).filter (· ∣ m) :=
      mem_filter.mpr ⟨mem_primesLE.mpr ⟨hqB, hq⟩, hqd⟩
    exact le_trans (one_lt_card.mpr ⟨p, h₁, q, h₂, he⟩) (Nat.le_add_right _ _)

private lemma double_count (a h D B : ℕ)
    (bad : ∀ m ∈ survivors a h D 1, m < B ^ 3 ∧ 4 ≤ Ω m) :
    2 * #(survivors a h D 1) ≤
      ∑ p ∈ primesLE B, (#(survivors a h D p) + #(survivors a h D (p ^ 2))) := by
  let S := survivors a h D 1
  have he (d : ℕ) : survivors a h D d = S.filter (d ∣ ·) := by
    ext m
    simp only [S, survivors, mem_filter, one_dvd, true_and]
    tauto
  calc
    _ = ∑ _ ∈ S, 2 := by simp [S, mul_comm]
    _ ≤ ∑ m ∈ S, (#{p ∈ primesLE B | p ∣ m} + #{p ∈ primesLE B | p ^ 2 ∣ m}) := by
      refine sum_le_sum fun m hm => two_hits ?_ (bad m hm).1 (bad m hm).2
      exact (Nat.zero_le a).trans_lt (mem_Ioc.mp (mem_filter.mp hm).1).1
    _ = _ := by
      simp only [he, card_filter, ← sum_add_distrib]
      rw [sum_comm]

private def hits (h : ℕ) (s : List ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => hits h s d + if candidate s.prod d then
      (mainTerm h s / d + err s) / s.prod + (h / d ^ 2 + 1) else 0

private lemma small_hits (a h B : ℕ) (s : List ℕ) (hs : s.Nodup) (hp : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ primesLE B, (#(survivors a h s.prod p) + #(survivors a h s.prod (p ^ 2)))) ≤
      hits h s (B + 1) := by
  have he : ∀ b, hits h s b = ∑ d ∈ range b, if candidate s.prod d then
      (mainTerm h s / d + err s) / s.prod + (h / d ^ 2 + 1) else 0 := by
    intro b
    induction b with
    | zero => simp [hits]
    | succ b ih => rw [hits, sum_range_succ, ih]
  rw [he]
  have hsub : primesLE B ⊆ range (B + 1) := fun p h => mem_range.mpr
    (Nat.lt_succ_of_le (mem_primesLE.mp h).1)
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  apply sum_le_sum
  intro p hpm
  have hpr := prime_of_mem_primesLE hpm
  by_cases hc : s.prod.Coprime p
  · have hcan : candidate s.prod p := decide_eq_true ⟨hpr.two_le, hc,
      (le_or_gt p 110).imp_right hpr.coprime_factorial_of_lt⟩
    rw [ite_eq_left hcan]
    apply Nat.add_le_add
    · rw [Nat.le_div_iff_mul_le (List.prod_pos fun p h => (hp p h).pos),
        ← Nat.add_mul_div_left _ _ hpr.pos, Nat.le_div_iff_mul_le hpr.pos]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        (count_bounds a h s hs hp p hpr.pos hc).2
    · exact (card_le_card (fun _ hm => mem_filter.mpr ⟨(mem_filter.mp hm).1,
        (mem_filter.mp hm).2.1⟩)).trans (multiples_le a h _ (pow_pos hpr.pos 2))
  · have hem (d : ℕ) (hd : p ∣ d) : survivors a h s.prod d = ∅ := by
      apply eq_empty_of_forall_notMem
      intro m hm
      obtain ⟨_, hd', hco⟩ := mem_filter.mp hm
      exact hc (hco.of_dvd_right (hd.trans hd'))
    rw [hem p dvd_rfl, hem (p ^ 2) (dvd_pow_self p (by decide)), card_empty, zero_add]
    exact Nat.zero_le _

-- For the block 2^j < p ≤ 2^(j+1), reduce the wheel when the number of multiples
-- gets small. The free parameter c controls the tradeoff between density and error.
private def rate (h c : ℕ) (s : List ℕ) (i : ℕ) :=
  let j := 11 + i
  let w := s.take (c - j)
  (mainTerm h w + 2 ^ (j + 1) * err w) / (w.prod * j) + 1

private lemma large_hits (a h c J : ℕ) (s : List ℕ) (hs : s.Nodup) (hp : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ primesLE (2 ^ (11 + J)) \ primesLE (2 ^ 11), #(survivors a h s.prod p)) ≤
      dyadicCost (rate h c s) J 0 := by
  apply sum_le_dyadicCost 11 J
  intro i p hpr _ hle
  let j := 11 + i
  let w := s.take (c - j)
  have hw : w.Sublist s := List.take_sublist _ _
  have hwp : ∀ q ∈ w, q.Prime := fun q hq => hp q (hw.subset hq)
  have hw0 : 0 < w.prod := List.prod_pos fun q hq => (hwp q hq).pos
  by_cases hc : w.prod.Coprime p
  · have hsub : survivors a h s.prod p ⊆ survivors a h w.prod p := by
      intro m hm
      obtain ⟨hi, hd, hg⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hi, hd, hg.of_dvd_left hw.prod_dvd_prod⟩
    apply le_trans (Nat.mul_le_mul_left p (card_le_card hsub))
    apply Nat.le_of_mul_le_mul_left _ hw0
    have he := (count_bounds a h w (hs.sublist hw) hwp p hpr.pos hc).2
    have hj : 0 < j := by unfold j; omega
    have hu := Nat.lt_mul_div_succ (mainTerm h w + 2 ^ (j + 1) * err w) (Nat.mul_pos hw0 hj)
    change w.prod * _ ≤ w.prod * (j * ((mainTerm h w + 2 ^ (j + 1) * err w) /
      (w.prod * j) + 1))
    change p ≤ 2 ^ (j + 1) at hle
    linarith only [he, Nat.mul_le_mul_right (err w) hle, hu]
  · have hem : survivors a h s.prod p = ∅ := by
      apply eq_empty_of_forall_notMem
      intro m hm
      obtain ⟨_, hd, hg⟩ := mem_filter.mp hm
      exact hc ((hg.of_dvd_left hw.prod_dvd_prod).of_dvd_right hd)
    rw [hem, card_empty, mul_zero]
    exact Nat.zero_le _

private def budget (h J c : ℕ) (s : List ℕ) :=
  hits h s (2 ^ 11 + 1) + dyadicCost (rate h c s) J 0 + (h / 2 ^ 11 + 2 ^ (11 + J))

private lemma total_hits (a h J c : ℕ) (s : List ℕ) (hs : s.Nodup) (hp : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ primesLE (2 ^ (11 + J)),
      (#(survivors a h s.prod p) + #(survivors a h s.prod (p ^ 2)))) ≤ budget h J c s := by
  have he : 2 ^ 11 ≤ (2 : ℕ) ^ (11 + J) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsub : primesLE (2 ^ (11 + J)) \ primesLE (2 ^ 11) ⊆ Ioc (2 ^ 11) (2 ^ (11 + J)) := by
    intro p hmem
    obtain ⟨ha, hb⟩ := mem_sdiff.mp hmem
    obtain ⟨hl, hpr⟩ := mem_primesLE.mp ha
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun h => hb (mem_primesLE.mpr ⟨h, hpr⟩), hl⟩
  have hb : (∑ p ∈ primesLE (2 ^ (11 + J)) \ primesLE (2 ^ 11),
      #(survivors a h s.prod (p ^ 2))) ≤ h / 2 ^ 11 + 2 ^ (11 + J) := by
    have he' := sum_card_sq_dvd_le (a := a) (h := h) (by decide : 0 < 2 ^ 11) he
    refine (sum_le_sum_of_subset hsub).trans (le_trans ?_ ((Nat.le_add_right _ _).trans he'))
    exact sum_le_sum fun p _ => card_le_card fun _ hm => mem_filter.mpr
      ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.1⟩
  rw [← sum_sdiff (primesLE_mono he), sum_add_distrib]
  unfold budget
  rw [add_comm (_ + _) _, ← add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (small_hits a h _ s hs hp)
    (large_hits a h c J s hs hp)) hb

private def wheel (k : ℕ) :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
    43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101].take k

private lemma bridge (l u J c k : ℕ)
    (cert : let s := wheel k
            s.Nodup ∧ (∀ p ∈ s, p.Prime) ∧ u ^ 2 ≤ (2 ^ (11 + J)) ^ 3 ∧
            s.prod * budget (2 * l) J c s + 2 * err s < 2 * mainTerm (2 * l) s)
    (prev : ∀ n : ℕ, 0 < n → n < l →
      ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m) :
    ∀ n : ℕ, 0 < n → n < u →
      ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m := by
  intro n hn hnu
  by_cases h : n < l
  · exact prev n hn h
  let s := wheel k
  obtain ⟨hs, hp, hu, hcost⟩ := cert
  have hl := (count_bounds (n ^ 2) (2 * l) s hs hp 1 (by decide) (coprime_one_right _)).1
  rw [one_mul, one_mul] at hl
  by_contra! hnone
  have hd : 2 * #(survivors (n ^ 2) (2 * l) s.prod 1) ≤ budget (2 * l) J c s := by
    refine le_trans (double_count _ _ _ _ ?_) (total_hits _ _ _ _ _ hs hp)
    intro m hm
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    have h₃ : m < (n + 1) ^ 2 := by nlinarith
    refine ⟨h₃.trans_le ((Nat.pow_le_pow_left hnu 2).trans hu), ?_⟩
    by_contra! hc
    exact hnone m h₁ h₃ ⟨((Nat.zero_le _).trans_lt h₁).ne', by omega⟩
  change s.prod * budget (2 * l) J c s + 2 * err s < 2 * mainTerm (2 * l) s at hcost
  linarith only [hl, hcost, Nat.mul_le_mul_left s.prod hd]

-- Each application checks integer inequalities for an entire range by kernel reduction.
/-- For every positive `n < 6369051672525772`, some integer strictly between `n²` and
`(n + 1)²` has at most three prime factors with multiplicity. The proof uses a finite
sieve and does not require a table of prime gaps.

Source: A bounded case of [P. J. Campbell, *On the Existence of Integers with at Most 3
Prime Factors Between Every Pair of Consecutive Squares* (Theorem 1.1)][campbell2026squares]. -/
public theorem exists_isAtMostAlmostPrime_three_of_lt :
    ∀ n : ℕ, 0 < n → n < 6369051672525772 →
      ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m := by
  refine bridge 2251799813685248 6369051672525772 24 43 26 (by decide +kernel) ?_
  refine bridge 796131459065721 2251799813685248 23 42 25 (by decide +kernel) ?_
  refine bridge 281474976710656 796131459065721 22 40 24 (by decide +kernel) ?_
  refine bridge 35184372088832 281474976710656 21 38 21 (by decide +kernel) ?_
  refine bridge 4398046511104 35184372088832 19 35 19 (by decide +kernel) ?_
  refine bridge 549755813888 4398046511104 17 33 16 (by decide +kernel) ?_
  refine bridge 68719476736 549755813888 15 30 15 (by decide +kernel) ?_
  refine bridge 8589934592 68719476736 13 27 13 (by decide +kernel) ?_
  refine bridge 1073741824 8589934592 11 25 11 (by decide +kernel) ?_
  refine bridge 114211969 1073741824 9 22 9 (by decide +kernel) ?_
  exact initial_range

end Nat.SquareInterval
