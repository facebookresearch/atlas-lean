/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Equal prime multiples in dense sets (Erdős Problem 537)

[`MathlibExt.NumberTheory.PrimeMultipleTripleDenseSetErdosProblem537Wanted.denseSetHasPrimeMultipleTriple`](https://www.erdosproblems.com/537)
records the density assertion for three equal multiples by distinct primes.

## Main results

[`MathlibExt.NumberTheory.PrimeMultipleTripleDenseSetErdosProblem537Wanted.denseSetHasPrimeMultipleTriple_refuted`](https://www.erdosproblems.com/537)
refutes this assertion using dense intervals of integers with separated prime factors.
The proof first excludes multiples of close prime pairs using a finite reciprocal-sum
estimate and dyadic bounds obtained from binomial coefficients. For every positive integer $N$,
at least $N/100$ integers in $\{1,\ldots,N\}$ have this separation property. Strong induction
extracts arbitrarily large dense half intervals.
Coprimality of distinct primes and cross-multiplication then exclude a triple in each
such interval. Repeated prime factors are allowed in this larger construction.

Source: T. F. Bloom, Erdős Problems, Problem #537, https://www.erdosproblems.com/537; listed as
disproved on Erdős Problems #537 (consulted 9 December 2026). UnsolvedMath record UM-30006922
(`EP-537`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The `aᵢ` are automatically distinct (distinct primes). The claim quantifies over all `ε > 0`, so its
refutation needs one `ε`. Compared with the formal-conjectures statement `ErdosProblems/537.lean`
(equivalent; no code imported).

## Proof outline

The proof uses its own construction: the integers $a$ such that any two distinct primes $p < q$
dividing $a$ satisfy $q > 2p$ (prime powers allowed). For every positive integer $N$, at least
$N/100$ integers in $\{1, \ldots, N\}$ have this property, and there is $\varepsilon > 0$ such
that, for arbitrarily large $N$, at least $\varepsilon N$ of them lie in $(N/2, N]$; such
integers in $(N/2, N]$ contain no such triple.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeMultipleTripleDenseSetErdosProblem537Wanted

open scoped BigOperators

open Finset

/-- Erdős Problem 537: for every `ε > 0` and all large `N`, every `A ⊆ {1, …, N}` with
`|A| ≥ ε N` contains `a₁, a₂, a₃` with `a₁ p₁ = a₂ p₂ = a₃ p₃` for distinct primes
`p₁, p₂, p₃`. -/
def denseSetHasPrimeMultipleTriple : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    ε * N ≤ (A.card : ℝ) →
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ a₁ * p₁ = a₂ * p₂ ∧ a₂ * p₂ = a₃ * p₃

private theorem weighted_interval (n : ℕ) (hn : 0 < n) :
    ∑ p ∈ Nat.primesLE (2 * n) \ Nat.primesLE n, Real.log p / p ≤
      2 * Real.log 2 := by
  let S := Nat.primesLE (2 * n) \ Nat.primesLE n
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hgt (p : ℕ) (hp : p ∈ S) : n < p := by
    by_contra h
    exact (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨by omega, hprime p hp⟩)
  have hd : (∏ p ∈ S, p) ∣ (2 * n).choose n := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime p hp)
        (hprime q hq)).mpr hpq)
    · intro p hp
      simpa only [two_mul] using (hprime p hp).dvd_choose_add (hgt p hp) (hgt p hp)
        (by simpa only [two_mul] using (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1)
  have hchoose : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  have hprod : 0 < ∏ p ∈ S, (p : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (hprime p hp).pos
  have hprodle : (∏ p ∈ S, (p : ℝ)) ≤ ((2 * n).choose n : ℕ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hchoose hd
  have hlogs : ∑ p ∈ S, Real.log p ≤ (2 * n : ℕ) * Real.log 2 := by
    calc
      _ = Real.log (∏ p ∈ S, (p : ℝ)) :=
        (Real.log_prod (fun p hp => by exact_mod_cast (hprime p hp).ne_zero)).symm
      _ ≤ Real.log ((2 * n).choose n) := Real.log_le_log hprod hprodle
      _ ≤ Real.log ((2 : ℝ) ^ (2 * n)) := by
        apply Real.log_le_log (by exact_mod_cast hchoose)
        exact_mod_cast Nat.choose_le_two_pow (2 * n) n
      _ = _ := Real.log_pow 2 (2 * n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ∑ p ∈ S, Real.log p / n := by
      apply Finset.sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) hn'
        (by exact_mod_cast (hgt p hp).le)
    _ = (∑ p ∈ S, Real.log p) / n := Finset.sum_div .. |>.symm
    _ ≤ _ := by
      apply (div_le_iff₀ hn').mpr
      convert hlogs using 1
      push_cast
      ring

private theorem reciprocal_interval (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE (2 * n) \ Nat.primesLE n, (1 : ℝ) / p ≤
      2 * Real.log 2 / Real.log n := by
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  calc
    _ ≤ ∑ p ∈ Nat.primesLE (2 * n) \ Nat.primesLE n,
        (Real.log p / p) / Real.log n := by
      apply Finset.sum_le_sum
      intro p hp
      have hprime := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
      have hnp : n < p := by
        by_contra h
        exact (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨by omega, hprime⟩)
      have hlogle := Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
        (show (n : ℝ) ≤ p by exact_mod_cast hnp.le)
      rw [le_div_iff₀ hlog]
      have hp' : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp']
      simpa using hlogle
    _ = (∑ p ∈ Nat.primesLE (2 * n) \ Nat.primesLE n,
        Real.log p / p) / Real.log n := (Finset.sum_div ..).symm
    _ ≤ _ := div_le_div_of_nonneg_right (weighted_interval n (by omega)) hlog.le

private theorem reciprocal_log_block (k : ℕ) (hk : 0 < k) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 ^ k < p ∧ p ≤ 2 ^ (k + 1)) :
    ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * Real.log p) ≤
      2 / ((k : ℝ) ^ 2 * Real.log 2) := by
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hden : 0 < ((k : ℝ) * Real.log 2) ^ 2 := sq_pos_of_pos (mul_pos hk' hl₂)
  have hsub : P ⊆ Nat.primesLE (2 * 2 ^ k) \ Nat.primesLE (2 ^ k) := by
    intro p hp
    obtain ⟨hprime, hlo, hhi⟩ := hP p hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by simpa [pow_succ'] using hhi, hprime⟩,
      fun h => hlo.not_ge (Nat.mem_primesLE.mp h).1⟩
  have hlogsum : ∑ p ∈ P, Real.log p / p ≤ 2 * Real.log 2 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans
      (weighted_interval (2 ^ k) (by positivity))
    intro p _ _
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ p ∈ P, (Real.log p / p) / (((k : ℝ) * Real.log 2) ^ 2) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime, hlo, _⟩ := hP p hp
      have hp' : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hprime.one_lt)
      have hlog : (k : ℝ) * Real.log 2 ≤ Real.log p := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ k : ℕ))
          (show ((2 ^ k : ℕ) : ℝ) ≤ p by exact_mod_cast hlo.le)
        simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using h
      calc
        _ = (Real.log p / p) / (Real.log p) ^ 2 := by
          field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (div_nonneg hlp.le hp'.le) hden
          ((sq_le_sq₀ (mul_pos hk' hl₂).le hlp.le).mpr hlog)
    _ = (∑ p ∈ P, Real.log p / p) / (((k : ℝ) * Real.log 2) ^ 2) :=
      (Finset.sum_div ..).symm
    _ ≤ (2 * Real.log 2) / (((k : ℝ) * Real.log 2) ^ 2) :=
      div_le_div_of_nonneg_right hlogsum hden.le
    _ = _ := by
      field_simp

private theorem reciprocal_square_sum (n : ℕ) :
    ∑ i ∈ Finset.range n, (4 : ℝ) / ((i : ℝ) + 8) ^ 2 ≤ 4 / 7 := by
  have h (n : ℕ) : ∑ i ∈ Finset.range n, (4 : ℝ) / ((i : ℝ) + 8) ^ 2 ≤
      4 / 7 - 4 / ((n : ℝ) + 7) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hstep : (4 : ℝ) / ((n : ℝ) + 8) ^ 2 ≤
          4 / ((n : ℝ) + 7) - 4 / ((n : ℝ) + 8) := by
        calc
          _ ≤ 4 / (((n : ℝ) + 8) * ((n : ℝ) + 7)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          _ = _ := by
            field_simp
            ring
      norm_num only [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℝ) + 7 = 8 by norm_num]
      linarith
  exact (h n).trans (sub_le_self _ (by positivity))

private theorem reciprocal_log_tail (N : ℕ) :
    ∑ p ∈ (Nat.primesLE N).filter (fun p => 256 ≤ p),
      (2 * Real.log 2) / ((p : ℝ) * Real.log p) ≤ 4 / 7 := by
  let P := (Nat.primesLE N).filter (fun p => 256 ≤ p)
  let M := Nat.log 2 N + 1
  have hlog (p : ℕ) (hp : p ∈ P) : 8 ≤ Nat.log 2 p := by
    apply (Nat.le_log_iff_pow_le (by norm_num) (Nat.ne_zero_of_lt
      (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos)).mpr
    simpa using (mem_filter.mp hp).2
  have hmap : ∀ p ∈ P, Nat.log 2 p - 8 ∈ Finset.range M := by
    intro p hp
    have h := Nat.log_mono_right (b := 2) (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
    simp only [Finset.mem_range, M]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply le_trans (Finset.sum_le_sum fun i hi => ?_) (reciprocal_square_sum M)
  have hP : ∀ p ∈ P.filter (fun p => Nat.log 2 p - 8 = i),
      p.Prime ∧ 2 ^ (i + 8) < p ∧ p ≤ 2 ^ (i + 8 + 1) := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    have hlogp := hlog p hp
    have he' : Nat.log 2 p = i + 8 := by omega
    refine ⟨hp', ?_, ?_⟩
    · have hle := Nat.pow_log_le_self 2 hp'.ne_zero
      rw [he'] at hle
      apply lt_of_le_of_ne hle
      intro heq
      exact (Nat.Prime.not_prime_pow (x := 2) (by omega)) (heq ▸ hp')
    · simpa only [he', Nat.succ_eq_add_one] using
        (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p).le
  have hbound := reciprocal_log_block (i + 8) (by omega)
    (P.filter (fun p => Nat.log 2 p - 8 = i)) hP
  have hl₂ : 0 ≤ 2 * Real.log 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbound hl₂
  calc
    _ = (2 * Real.log 2) * ∑ p ∈ P.filter (fun p => Nat.log 2 p - 8 = i),
        (1 : ℝ) / ((p : ℝ) * Real.log p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ (2 * Real.log 2) * (2 / ((i + 8 : ℕ) : ℝ) ^ 2 / Real.log 2) := by
      simpa only [div_mul_eq_div_div] using hmul
    _ = (4 : ℝ) / ((i : ℝ) + 8) ^ 2 := by
      have hlogne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      push_cast
      field_simp
      norm_num

private def prime_pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Nat.primesLE N) ×ˢ (Nat.primesLE N)).filter
    (fun pq => pq.1 < pq.2 ∧ pq.2 ≤ 2 * pq.1)

private def small_pairs : Finset (ℕ × ℕ) :=
  ((Nat.primesLE 255) ×ˢ (Nat.primesLE 510)).filter
    (fun pq => pq.1 < pq.2 ∧ pq.2 ≤ 2 * pq.1)

private theorem small_prime_pair_sum :
    (∑ pq ∈ small_pairs, (1 : ℝ) / ((pq.1 : ℝ) * pq.2)) ≤ 41 / 100 := by
  have h : (∑ pq ∈ small_pairs, (1 : ℚ) / ((pq.1 : ℚ) * pq.2)) ≤ 41 / 100 := by
    decide +kernel
  have hcast : ((∑ pq ∈ small_pairs, (1 : ℚ) / ((pq.1 : ℚ) * pq.2)) : ℝ) ≤
      ((41 / 100 : ℚ) : ℝ) := by exact_mod_cast h
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one,
    Rat.cast_ofNat] using hcast

private theorem prime_pair_sum (N : ℕ) :
    ∑ pq ∈ prime_pairs N, (1 : ℝ) / ((pq.1 : ℝ) * pq.2) ≤ 99 / 100 := by
  have hsmall : ∑ pq ∈ (prime_pairs N).filter (fun pq => pq.1 < 256),
      (1 : ℝ) / ((pq.1 : ℝ) * pq.2) ≤ 41 / 100 := by
    have hsub : (prime_pairs N).filter (fun pq => pq.1 < 256) ⊆ small_pairs := by
      intro pq hpq
      simp only [small_pairs, mem_filter, mem_product, Nat.mem_primesLE]
      obtain ⟨hpq, hsmall⟩ := mem_filter.mp hpq
      obtain ⟨hm, hlt, hhi⟩ := mem_filter.mp hpq
      obtain ⟨hp, hq⟩ := mem_product.mp hm
      exact ⟨⟨⟨by omega, Nat.prime_of_mem_primesLE hp⟩,
        ⟨by omega, Nat.prime_of_mem_primesLE hq⟩⟩, hlt, hhi⟩
    have hs : ∑ pq ∈ (prime_pairs N).filter (fun pq => pq.1 < 256),
        (1 : ℝ) / ((pq.1 : ℝ) * pq.2) ≤
          ∑ pq ∈ small_pairs, (1 : ℝ) / ((pq.1 : ℝ) * pq.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    exact hs.trans small_prime_pair_sum
  have htail : ∑ pq ∈ (prime_pairs N).filter (fun pq => ¬pq.1 < 256),
      (1 : ℝ) / ((pq.1 : ℝ) * pq.2) ≤ 4 / 7 := by
    let T := (prime_pairs N).filter (fun pq => ¬pq.1 < 256)
    let P := (Nat.primesLE N).filter (fun p => 256 ≤ p)
    have hmap : ∀ pq ∈ T, pq.1 ∈ P := by
      intro pq hpq
      obtain ⟨hpq, hsmall⟩ := mem_filter.mp hpq
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hpq).1).1, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply le_trans (Finset.sum_le_sum fun p hp => ?_) (reciprocal_log_tail N)
    have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    calc
      _ ≤ ∑ q ∈ Nat.primesLE (2 * p) \ Nat.primesLE p,
          (1 : ℝ) / ((p : ℝ) * q) := by
        apply Finset.sum_le_sum_of_injOn (fun pq : ℕ × ℕ => pq.2)
        · intro x hx y hy he
          exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
        · intro q hq
          obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hq
          obtain ⟨hpq, he⟩ := mem_filter.mp hpq
          obtain ⟨hpq, _⟩ := mem_filter.mp hpq
          obtain ⟨hm, hlt, hhi⟩ := mem_filter.mp hpq
          have hq := Nat.prime_of_mem_primesLE (mem_product.mp hm).2
          apply mem_sdiff.mpr
          refine ⟨Nat.mem_primesLE.mpr ⟨by omega, hq⟩, ?_⟩
          intro h
          have hle := (Nat.mem_primesLE.mp h).1
          omega
        · intro pq hpq
          rw [(mem_filter.mp hpq).2]
        · intros
          positivity
      _ = (1 / (p : ℝ)) * ∑ q ∈ Nat.primesLE (2 * p) \ Nat.primesLE p,
          (1 : ℝ) / q := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        rw [div_mul_eq_div_div]
        ring
      _ ≤ (1 / (p : ℝ)) * (2 * Real.log 2 / Real.log p) :=
        mul_le_mul_of_nonneg_left (reciprocal_interval p hp'.two_le) (by positivity)
      _ = _ := by
        rw [div_mul_eq_div_div]
        ring
  have hs := Finset.sum_filter_add_sum_filter_not (prime_pairs N)
    (fun pq => pq.1 < 256) (fun pq => (1 : ℝ) / ((pq.1 : ℝ) * pq.2))
  linarith

private def Separated (a : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → p ∣ a → q ∣ a → 2 * p < q

open scoped Classical in
private theorem separated_count (N : ℕ) :
    (1 / 100 : ℝ) * N ≤ (((Finset.Icc 1 N).filter Separated).card : ℝ) := by
  classical
  let B := (Finset.Icc 1 N).filter (fun a => ¬Separated a)
  have hcover : B ⊆ (prime_pairs N).biUnion (fun pq =>
      (Finset.Icc 1 N).filter (fun a => pq.1 * pq.2 ∣ a)) := by
    intro a ha
    obtain ⟨ha, hbad⟩ := mem_filter.mp ha
    unfold Separated at hbad
    push Not at hbad
    obtain ⟨p, q, hp, hq, hlt, hdp, hdq, hgap⟩ := hbad
    have hpos := (mem_Icc.mp ha).1
    have hle := (mem_Icc.mp ha).2
    have hpair : (p, q) ∈ prime_pairs N := by
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, hp⟩,
        Nat.mem_primesLE.mpr ⟨?_, hq⟩⟩, hlt, hgap⟩
      · exact (Nat.le_of_dvd hpos hdp).trans hle
      · exact (Nat.le_of_dvd hpos hdq).trans hle
    exact mem_biUnion.mpr ⟨(p, q), hpair, mem_filter.mpr ⟨ha,
      Nat.Prime.dvd_mul_of_dvd_ne hlt.ne hp hq hdp hdq⟩⟩
  have hBcard : B.card ≤ ∑ pq ∈ prime_pairs N,
      ((Finset.Icc 1 N).filter (fun a => pq.1 * pq.2 ∣ a)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hmult (pq : ℕ × ℕ) (hpq : pq ∈ prime_pairs N) :
      (((Finset.Icc 1 N).filter (fun a => pq.1 * pq.2 ∣ a)).card : ℝ) ≤
        N * ((1 : ℝ) / ((pq.1 : ℝ) * pq.2)) := by
    have hcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
      ext a
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [hcc, Nat.Ioc_filter_dvd_card_eq_div]
    obtain ⟨hp, hq⟩ := mem_product.mp (mem_filter.mp hpq).1
    have hd : (0 : ℝ) < (pq.1 : ℝ) * pq.2 := by
      exact_mod_cast Nat.mul_pos (Nat.prime_of_mem_primesLE hp).pos
        (Nat.prime_of_mem_primesLE hq).pos
    have h : ((N / (pq.1 * pq.2) : ℕ) : ℝ) * ((pq.1 : ℝ) * pq.2) ≤ N := by
      exact_mod_cast Nat.div_mul_le_self N (pq.1 * pq.2)
    simpa only [mul_one_div] using (le_div_iff₀ hd).mpr h
  have hB : (B.card : ℝ) ≤ (N : ℝ) * (99 / 100) := by
    calc
      _ ≤ ∑ pq ∈ prime_pairs N,
          (((Finset.Icc 1 N).filter (fun a => pq.1 * pq.2 ∣ a)).card : ℝ) := by
        exact_mod_cast hBcard
      _ ≤ ∑ pq ∈ prime_pairs N, N * ((1 : ℝ) / ((pq.1 : ℝ) * pq.2)) :=
        Finset.sum_le_sum hmult
      _ = N * ∑ pq ∈ prime_pairs N, (1 : ℝ) / ((pq.1 : ℝ) * pq.2) :=
        (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (prime_pair_sum N) (Nat.cast_nonneg _)
  have ht : ((Finset.Icc 1 N).filter Separated).card + B.card = N := by
    simpa using Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) (p := Separated)
  have ht' : (((Finset.Icc 1 N).filter Separated).card : ℝ) + B.card = N := by
    exact_mod_cast ht
  nlinarith

private theorem no_triple {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hlower : ∀ a ∈ A, N < 2 * a)
    (hsep : ∀ a ∈ A, ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      p ∣ a → q ∣ a → 2 * p < q) :
    ¬ ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ p₁ p₂ p₃ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
        a₁ * p₁ = a₂ * p₂ ∧ a₂ * p₂ = a₃ * p₃ := by
  rintro ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, p₁, p₂, p₃,
    hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃, he₁₂, he₂₃⟩
  have hd₂ : p₂ ∣ a₁ :=
    ((Nat.coprime_primes hp₂ hp₁).mpr h₁₂.symm).dvd_of_dvd_mul_right
      (he₁₂.symm ▸ dvd_mul_left p₂ a₂)
  have hd₃ : p₃ ∣ a₁ :=
    ((Nat.coprime_primes hp₃ hp₁).mpr h₁₃.symm).dvd_of_dvd_mul_right
      ((he₁₂.trans he₂₃).symm ▸ dvd_mul_left p₃ a₃)
  have ha₂N := (Finset.mem_Icc.mp (hA ha₂)).2
  have ha₃N := (Finset.mem_Icc.mp (hA ha₃)).2
  have ha₂pos := (Finset.mem_Icc.mp (hA ha₂)).1
  have ha₃pos := (Finset.mem_Icc.mp (hA ha₃)).1
  rcases lt_or_gt_of_ne h₂₃ with hlt | hgt
  · have hgap := hsep a₁ ha₁ p₂ p₃ hp₂ hp₃ hlt hd₂ hd₃
    have h₁ := Nat.mul_le_mul_right p₂ ha₂N
    have h₂ := Nat.mul_lt_mul_of_pos_right (hlower a₃ ha₃) hp₂.pos
    have h₃ := Nat.mul_lt_mul_of_pos_left hgap ha₃pos
    nlinarith
  · have hgap := hsep a₁ ha₁ p₃ p₂ hp₃ hp₂ hgt hd₃ hd₂
    have h₁ := Nat.mul_le_mul_right p₃ ha₃N
    have h₂ := Nat.mul_lt_mul_of_pos_right (hlower a₂ ha₂) hp₃.pos
    have h₃ := Nat.mul_lt_mul_of_pos_left hgap ha₂pos
    nlinarith

private theorem exists_large_half_interval (P : ℕ → Prop) [DecidablePred P]
    (hdense : ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ,
      δ * N ≤ (((Finset.Icc 1 N).filter P).card : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      ε * N ≤ ((((Finset.Icc 1 N).filter P).filter (fun a => N < 2 * a)).card : ℝ) := by
  classical
  obtain ⟨δ, hδ, hcard⟩ := hdense
  refine ⟨δ / 4, by positivity, fun N₀ => ?_⟩
  by_contra h
  let S (n : ℕ) := (Finset.Icc 1 n).filter P
  let H (n : ℕ) := (S n).filter (fun a => n < 2 * a)
  have hH (n : ℕ) (hn : N₀ ≤ n) : (H n).card < δ / 4 * n :=
    lt_of_not_ge fun hc => h ⟨n, hn, hc⟩
  have hsplit (n : ℕ) : (S n).card = (S (n / 2)).card + (H n).card := by
    have hs := Finset.card_filter_add_card_filter_not (s := S n) (p := fun a => a ≤ n / 2)
    have hlo : (S n).filter (fun a => a ≤ n / 2) = S (n / 2) := by
      ext a
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h₁, _⟩, hP⟩, hhalf⟩
        exact ⟨⟨h₁, hhalf⟩, hP⟩
      · rintro ⟨⟨h₁, hhalf⟩, hP⟩
        exact ⟨⟨⟨h₁, by omega⟩, hP⟩, hhalf⟩
    have hhi : (S n).filter (fun a => ¬a ≤ n / 2) = H n := by
      ext a
      simp only [H, Finset.mem_filter]
      constructor <;> rintro ⟨ha, hhalf⟩ <;> exact ⟨ha, by omega⟩
    rw [hlo, hhi] at hs
    exact hs.symm
  have hbound (n : ℕ) : ((S n).card : ℝ) ≤ δ / 2 * n + max N₀ 1 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < max N₀ 1
      · have hle : (S n).card ≤ n := by
          simpa using Finset.card_le_card (Finset.filter_subset P (Finset.Icc 1 n))
        have hle' : ((S n).card : ℝ) ≤ n := by exact_mod_cast hle
        have hn' : (n : ℝ) ≤ max N₀ 1 := by exact_mod_cast hn.le
        have hnonneg : 0 ≤ δ / 2 * (n : ℝ) := by positivity
        linarith
      · have hn' : max N₀ 1 ≤ n := le_of_not_gt hn
        have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one
          ((le_max_right N₀ 1).trans hn')
        have hhalf := ih (n / 2) (by omega)
        have hh := hH n ((le_max_left N₀ 1).trans hn')
        have hs : ((S n).card : ℝ) = (S (n / 2)).card + (H n).card := by
          exact_mod_cast hsplit n
        have hdiv : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by
          exact_mod_cast Nat.div_mul_le_self n 2
        have hmul := mul_le_mul_of_nonneg_left hdiv hδ.le
        nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (max N₀ 1 : ℕ) / δ)
  have hlt := (div_lt_iff₀ hδ).mp hn
  have hlo := hcard n
  have hup := hbound n
  change δ * n ≤ ((S n).card : ℝ) at hlo
  nlinarith

open scoped Classical in
private theorem separated_positive_density :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ,
      δ * N ≤ (((Finset.Icc 1 N).filter (fun a =>
        ∀ p q : ℕ, p.Prime → q.Prime → p < q → p ∣ a → q ∣ a → 2 * p < q)).card : ℝ) := by
  refine ⟨1 / 100, by norm_num, fun N => ?_⟩
  exact separated_count N

private theorem separated_dense_intervals :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ ε * N ≤ (A.card : ℝ) ∧
      (∀ a ∈ A, N < 2 * a) ∧
      (∀ a ∈ A, ∀ p q : ℕ, p.Prime → q.Prime → p < q →
        p ∣ a → q ∣ a → 2 * p < q) := by
  classical
  obtain ⟨ε, hε, hdense⟩ := exists_large_half_interval (fun a =>
    ∀ p q : ℕ, p.Prime → q.Prime → p < q → p ∣ a → q ∣ a → 2 * p < q)
      separated_positive_density
  refine ⟨ε, hε, fun N₀ => ?_⟩
  obtain ⟨N, hN, hcard⟩ := hdense N₀
  refine ⟨N, hN, _, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), hcard,
    fun a ha => (Finset.mem_filter.mp ha).2, ?_⟩
  intro a ha
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2

/-- **Dense sets need not contain three equal prime multiples.**
It is not the case that for every real $\varepsilon > 0$ there is $N_0$ such that for every
$N \ge N_0$, every set $A \subseteq \{1, \dots, N\}$ with $|A| \ge \varepsilon N$ contains
$a_1, a_2, a_3$ with $a_1 p_1 = a_2 p_2 = a_3 p_3$ for some distinct primes $p_1, p_2, p_3$.

This refutes
[Erdős Problem 537 (equal prime multiples in dense sets)](dense-set-has-prime-multiple-triple.md),
the statement recorded as a proposition.

Source: T. F. Bloom, Erdős Problems, Problem #537, https://www.erdosproblems.com/537; listed as
disproved on Erdős Problems #537 (consulted 9 December 2026). A different counterexample,
I. Z. Ruzsa's construction, is credited as listed in Erdős Problems #537 (as described by Erdős).
-/
public theorem denseSetHasPrimeMultipleTriple_refuted : ¬ denseSetHasPrimeMultipleTriple := by
  intro h
  obtain ⟨ε, hε, hdense⟩ := separated_dense_intervals
  obtain ⟨N₀, hN₀⟩ := h ε hε
  obtain ⟨N, hN, A, hA, hcard, hlower, hsep⟩ := hdense N₀
  exact no_triple hA hlower hsep (hN₀ N hN A hA hcard)

end MathlibExt.NumberTheory.PrimeMultipleTripleDenseSetErdosProblem537Wanted
