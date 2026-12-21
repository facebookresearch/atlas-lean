/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.PrimeFin
public import MathlibExt.NumberTheory.BrocardRamanujanFewPrimeFactors
public import MathlibExt.NumberTheory.BrocardRamanujanPolynomialShape
public import MathlibExt.NumberTheory.BrocardRamanujanPowerFree
public import MathlibExt.NumberTheory.FactorialDivisor
public import MathlibExt.NumberTheory.FactorialDivisorBound
public import MathlibExt.NumberTheory.PowerFree
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# The Brocard-Ramanujan equation with `k`-free integers and prime powers

Statements from Abderrahim Makki Naciri, *On the Brocard-Ramanujan Equation with
7-Free Integers and Prime Powers*, INTEGERS 25 (2025), Article A71.

The condition "`x ± 1` is `k`-free" (respectively "has fewer than `l` prime
divisors", "is a prime power") is read as "`x - 1` or `x + 1` is". The paper's own
specialisation forces this reading: `(4, 5)` is listed as a solution with
`x ± 1` a prime power, while `x - 1 = 4 = 2 ^ 2` is a prime power and
`x + 1 = 6` is not. Prime divisors are counted without multiplicity, matching the
specialisation `l = 2` to prime powers.

In the Theorem 1 statements solutions are taken with `x` a natural number. Negative `x`
mirror positive ones: `x ↦ -x` swaps `|x - 1|` and `|x + 1|`, so the disjunctive conditions
are unchanged. Theorem 2 keeps `x` an integer, as the paper states it ("finitely many integer
solutions"): for a fixed polynomial `P`, negating `x` does not preserve
`x = x_1 ⋯ x_m P(x_1, …, x_m) ± 1`.
-/

open Nat

namespace MetaMathlibExt

@[expose] public section

section SevenFreeHelpers

/-- Pairwise coprime natural numbers dividing `b` have their product dividing `b`. -/
private lemma nat_prod_dvd_of_coprime {S : Finset ℕ} {b : ℕ}
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) (hdvd : ∀ p ∈ S, p ∣ b) :
    (∏ p ∈ S, p) ∣ b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_cop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hp) (fun h => ha (h ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (hcop.mono fun _ hx => Finset.mem_insert_of_mem hx)
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

/-- Product of primes in `(m / 2, m]` is at most `(m + 1) * 2 ^ m`. -/
private lemma prod_prime_Ioc_half_le (m : ℕ) :
    (∏ p ∈ (Finset.Ioc (m / 2) m).filter Nat.Prime, p) ≤ (m + 1) * 2 ^ m := by
  set S := (Finset.Ioc (m / 2) m).filter Nat.Prime
  set S' := (Finset.Ioc (m / 2 + 1) m).filter Nat.Prime
  have hS'_dvd : (∏ p ∈ S', p) ∣ Nat.choose m (m / 2) := by
    refine nat_prod_dvd_of_coprime ?_ fun p hp => ?_
    · intro x hx y hy hne
      exact (Nat.coprime_primes (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2).2 hne
    · have hmem := Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1
      have hprime := (Finset.mem_filter.1 hp).2
      have hdvd_m : p ∣ m ! := (Nat.Prime.dvd_factorial hprime).2 hmem.2
      have hndvd1 : ¬ p ∣ (m / 2) ! := by
        rw [Nat.Prime.dvd_factorial hprime]; omega
      have hndvd2 : ¬ p ∣ (m - m / 2) ! := by
        rw [Nat.Prime.dvd_factorial hprime]; omega
      have hmul : Nat.choose m (m / 2) * ((m / 2) ! * (m - m / 2) !) = m ! := by
        simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self m 2)
      rw [← hmul] at hdvd_m
      rcases hprime.dvd_mul.1 hdvd_m with h | h
      · exact h
      · rcases hprime.dvd_mul.1 h with h1 | h2
        · exact absurd h1 hndvd1
        · exact absurd h2 hndvd2
  have hS'_le : (∏ p ∈ S', p) ≤ 2 ^ m := by
    have hpos : 0 < Nat.choose m (m / 2) := Nat.choose_pos (Nat.div_le_self m 2)
    calc (∏ p ∈ S', p) ≤ Nat.choose m (m / 2) := Nat.le_of_dvd hpos hS'_dvd
      _ ≤ ∑ k ∈ Finset.range (m + 1), Nat.choose m k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
      _ = 2 ^ m := Nat.sum_range_choose m
  have hsub : S ⊆ insert (m / 2 + 1) S' := by
    intro p hp
    have hIoc := Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1
    have hprime := (Finset.mem_filter.1 hp).2
    by_cases h : p = m / 2 + 1
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, hIoc.2⟩,
        hprime⟩)
  have hprod_le : (∏ p ∈ S, p) ≤ ∏ p ∈ insert (m / 2 + 1) S', p :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => by
      rcases Finset.mem_insert.1 hp with rfl | hp'
      · omega
      · exact (Finset.mem_filter.1 hp').2.pos
  have hnotmem : m / 2 + 1 ∉ S' := by simp [S']
  rw [Finset.prod_insert hnotmem] at hprod_le
  calc (∏ p ∈ S, p) ≤ (m / 2 + 1) * (∏ p ∈ S', p) := hprod_le
    _ ≤ (m + 1) * 2 ^ m := Nat.mul_le_mul (by omega) hS'_le

private lemma prod_prime_Ioc_le_of_subset {a b c d : ℕ} (ha : c ≤ a) (hb : b ≤ d) :
    (∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, p) ≤
      (∏ p ∈ (Finset.Ioc c d).filter Nat.Prime, p) :=
  Finset.prod_le_prod_of_subset_of_one_le
    (fun _ hp => Finset.mem_filter.2 ⟨Finset.mem_Ioc.2
      ⟨lt_of_le_of_lt ha (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1,
       le_trans (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2 hb⟩,
      (Finset.mem_filter.1 hp).2⟩)
    (fun _ hp _ => (Finset.mem_filter.1 hp).2.pos)

private lemma prod_prime_Ioc_split {a b c : ℕ} :
    (∏ p ∈ (Finset.Ioc a c).filter Nat.Prime, p) ≤
      (∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, p) *
      (∏ p ∈ (Finset.Ioc b c).filter Nat.Prime, p) := by
  have hsub : (Finset.Ioc a c).filter Nat.Prime ⊆
      (Finset.Ioc a b).filter Nat.Prime ∪ (Finset.Ioc b c).filter Nat.Prime := by
    intro p hp
    have hIoc := Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1
    have hprime := (Finset.mem_filter.1 hp).2
    by_cases h : p ≤ b
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hIoc.1, h⟩, hprime⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, hIoc.2⟩, hprime⟩)
  have hdisj : Disjoint ((Finset.Ioc a b).filter Nat.Prime)
      ((Finset.Ioc b c).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 h1).1).2
    have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 h2).1).1
    omega
  rw [← Finset.prod_union hdisj]
  exact Finset.prod_le_prod_of_subset_of_one_le hsub fun _ hp _ => by
    rcases Finset.mem_union.1 hp with h | h <;> exact (Finset.mem_filter.1 h).2.pos

/-- `(k + 1) / p = k / p + 1` when `p ∣ k + 1`. -/
private lemma succ_div_of_dvd {k p : ℕ} (hp : 0 < p) (h : p ∣ k + 1) :
    (k + 1) / p = k / p + 1 := by
  rcases h with ⟨q, hq⟩
  rcases q with _ | q
  · simp at hq
  · have hk : k = p * q + (p - 1) := by rw [Nat.mul_succ] at hq; omega
    rw [hq, Nat.mul_div_cancel_left _ hp, hk, Nat.mul_add_div hp,
      Nat.div_eq_of_lt (by omega), add_zero]

/-- `(k + 1) / p = k / p` when `¬ p ∣ k + 1`. -/
private lemma succ_div_of_not_dvd {k p : ℕ} (hp : 0 < p) (h : ¬ p ∣ k + 1) :
    (k + 1) / p = k / p := by
  have hlt : k % p + 1 < p := by
    by_contra hge
    have hrem : k % p + 1 = p := by have := Nat.mod_lt k hp; omega
    have hk1 : k + 1 = p * (k / p + 1) := by
      have := Nat.div_add_mod k p; rw [Nat.mul_add, mul_one]; omega
    exact h ⟨k / p + 1, hk1⟩
  have hk1 : k + 1 = p * (k / p) + (k % p + 1) := by have := Nat.div_add_mod k p; omega
  rw [hk1, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, add_zero]

/-- Elementary lower bound `n / p ≤ (n !).factorization p` for any prime `p`. -/
private lemma div_le_factorization_factorial {n p : ℕ} (hp : p.Prime) :
    n / p ≤ (n !).factorization p := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k),
      Finsupp.coe_add, Pi.add_apply, Nat.succ_eq_add_one]
    by_cases hdvd : p ∣ k + 1
    · rw [succ_div_of_dvd hp.pos hdvd]
      have hfac1 : 1 ≤ (k + 1).factorization p :=
        (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero k)).1 (by simpa using hdvd)
      omega
    · rw [succ_div_of_not_dvd hp.pos hdvd]
      omega

/-- When `n < p ^ 2`, `(n !).factorization p = n / p`. -/
private lemma factorization_factorial_eq_div_of_lt_sq {n p : ℕ} (hp : p.Prime)
    (hsq : n < p ^ 2) : (n !).factorization p = n / p := by
  induction n with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k),
      Finsupp.coe_add, Pi.add_apply, Nat.succ_eq_add_one, ih']
    by_cases hdvd : p ∣ k + 1
    · rw [succ_div_of_dvd hp.pos hdvd]
      have hfac1 : (k + 1).factorization p = 1 := by
        have hge : 1 ≤ (k + 1).factorization p :=
          (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero k)).1 (by simpa using hdvd)
        have hlt : ¬ 2 ≤ (k + 1).factorization p := by
          intro h2
          have hd2 : p ^ 2 ∣ k + 1 :=
            (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero k)).2 h2
          have := Nat.le_of_dvd (Nat.succ_pos k) hd2
          omega
        omega
      omega
    · rw [succ_div_of_not_dvd hp.pos hdvd, Nat.factorization_eq_zero_of_not_dvd hdvd, zero_add]

/-- For `n ≥ 49` and `n ! + 1 = x ^ 2` with `y ∈ {x - 1, x + 1}` being `7`-free,
`y ^ 60 ≤ (64 * (n + 1) ^ 10) ^ 60 * 2 ^ (217 * n)`. -/
private lemma sevenFree_divisor_bound {n x y : ℕ} (hn : 49 ≤ n) (hsol : n ! + 1 = x ^ 2)
    (hyfree : y.IsPowerFree 7) (hy_eq : y = x - 1 ∨ y = x + 1) :
    y ^ 60 ≤ (64 * (n + 1) ^ 10) ^ 60 * 2 ^ (217 * n) := by
  have hx1 : 1 ≤ x := by
    by_contra h0
    have hx0 : x = 0 := Nat.eq_zero_of_not_pos h0
    subst hx0; simp at hsol
  have hfac : (x - 1) * (x + 1) = n ! := by
    have : (x - 1) * (x + 1) + 1 = x ^ 2 := by zify [hx1]; ring
    omega
  have hydvd : y ∣ n ! := by
    rcases hy_eq with rfl | rfl
    · exact ⟨x + 1, hfac.symm⟩
    · exact ⟨x - 1, by rw [mul_comm]; exact hfac.symm⟩
  have hy0 : y ≠ 0 := hyfree.pos.ne'
  have hv_le6 : ∀ p, y.factorization p ≤ 6 := fun p => by
    by_cases hp : p.Prime
    · by_contra hgt
      exact hyfree.not_dvd hp ((hp.pow_dvd_iff_le_factorization hy0).2 (by omega))
    · rw [Nat.factorization_eq_zero_of_not_prime y hp]; omega
  have hv_odd : ∀ p ∈ y.primeFactors, p ≠ 2 → n / 7 < p ∧ y.factorization p = n / p := by
    intro p hp hp2
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hv_eq : y.factorization p = (n !).factorization p := by
      rcases hy_eq with rfl | rfl
      · have hnot : ¬ p ∣ x + 1 := by
          intro h
          have h2 : p ∣ 2 := (Nat.dvd_add_right (Nat.dvd_of_mem_primeFactors hp)).1
            (by rwa [show x - 1 + 2 = x + 1 by omega])
          exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hprime.ne_one)
        rw [← hfac, Nat.factorization_mul hy0 (by omega : x + 1 ≠ 0)]
        simp [Nat.factorization_eq_zero_of_not_dvd hnot]
      · have hnot : ¬ p ∣ x - 1 := by
          intro h
          have h2 : p ∣ 2 := (Nat.dvd_add_right h).1
            (by rw [show x - 1 + 2 = x + 1 by omega]; exact Nat.dvd_of_mem_primeFactors hp)
          exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hprime.ne_one)
        have hxm1 : x - 1 ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hfac; exact Nat.factorial_ne_zero n hfac.symm
        rw [← hfac, Nat.factorization_mul hxm1 hy0]
        simp [Nat.factorization_eq_zero_of_not_dvd hnot]
    have hleg_ge : n / p ≤ (n !).factorization p := div_le_factorization_factorial hprime
    have hdiv_le6 : n / p ≤ 6 := by have := hv_le6 p; omega
    have hp_gt : n / 7 < p := by
      by_contra hle
      have h1 : 7 * p ≤ n := by omega
      have h2 : 7 ≤ n / p := (Nat.le_div_iff_mul_le hprime.pos).2 h1
      omega
    have hsq_gt : n < p ^ 2 := by
      have hp7 : 7 ≤ p := by omega
      have : 7 * p ≤ p * p := Nat.mul_le_mul_right p hp7
      have : n < 7 * p := by
        by_contra hge
        have : 7 ≤ n / p := (Nat.le_div_iff_mul_le hprime.pos).2 (by omega)
        omega
      nlinarith
    exact ⟨hp_gt, hv_eq.trans (factorization_factorial_eq_div_of_lt_sq hprime hsq_gt)⟩
  have hy_le : y ≤ 64 * ∏ p ∈ (Finset.Ioc (n / 7) n).filter Nat.Prime, p ^ (n / p) := by
    have hprod_y := Nat.prod_factorization_pow_eq_self hy0
    rw [Finsupp.prod] at hprod_y
    rw [← hprod_y]
    set oddP := y.primeFactors.erase 2
    have hsplit : (∏ p ∈ y.factorization.support, p ^ y.factorization p) ≤
        64 * ∏ p ∈ oddP, p ^ y.factorization p := by
      rw [Nat.support_factorization]
      by_cases h2 : 2 ∈ y.primeFactors
      · rw [← Finset.mul_prod_erase _ _ h2]
        exact Nat.mul_le_mul_right _ (by
          calc 2 ^ y.factorization 2 ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (hv_le6 2)
            _ = 64 := by decide)
      · have hodd : oddP = y.primeFactors := Finset.erase_eq_of_notMem h2
        rw [hodd]
        exact Nat.le_mul_of_pos_left _ (by decide)
    refine hsplit.trans (Nat.mul_le_mul_left 64 ?_)
    have hsub : oddP ⊆ (Finset.Ioc (n / 7) n).filter Nat.Prime := by
      intro p hp
      have hp_mem := Finset.mem_of_mem_erase hp
      have hp2 := Finset.ne_of_mem_erase hp
      have hprime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_le_n : p ≤ n :=
        (Nat.Prime.dvd_factorial hprime).1 ((Nat.dvd_of_mem_primeFactors hp_mem).trans hydvd)
      exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨(hv_odd p hp_mem hp2).1, hp_le_n⟩, hprime⟩
    calc (∏ p ∈ oddP, p ^ y.factorization p)
        = ∏ p ∈ oddP, p ^ (n / p) := Finset.prod_congr rfl fun p hp => by
            rw [(hv_odd p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)).2]
      _ ≤ ∏ p ∈ (Finset.Ioc (n / 7) n).filter Nat.Prime, p ^ (n / p) :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
            Nat.one_le_pow _ _ (Finset.mem_filter.1 hp).2.pos
  have hsix : (∏ p ∈ (Finset.Ioc (n / 7) n).filter Nat.Prime, p ^ (n / p)) =
      ∏ j ∈ Finset.Icc 1 6, ∏ p ∈ (Finset.Ioc (n / 7) (n / j)).filter Nat.Prime, p := by
    have hterm : ∀ p ∈ (Finset.Ioc (n / 7) n).filter Nat.Prime,
        p ^ (n / p) = ∏ j ∈ Finset.Icc 1 6, if p ≤ n / j then p else 1 := by
      intro p hp
      have hIoc := Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1
      have hprime := (Finset.mem_filter.1 hp).2
      have hle6 : n / p ≤ 6 := by
        by_contra hgt
        have : 7 * p ≤ n := (Nat.le_div_iff_mul_le hprime.pos).1 (by omega)
        omega
      have hfilt : (Finset.Icc 1 6).filter (fun j => p ≤ n / j) = Finset.Icc 1 (n / p) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hj1, _⟩, hle⟩
          refine ⟨hj1, (Nat.le_div_iff_mul_le hprime.pos).2 ?_⟩
          have := (Nat.le_div_iff_mul_le (by omega : 0 < j)).1 hle
          linarith
        · rintro ⟨hj1, hjle⟩
          refine ⟨⟨hj1, by omega⟩, (Nat.le_div_iff_mul_le (by omega : 0 < j)).2 ?_⟩
          have := (Nat.le_div_iff_mul_le hprime.pos).1 hjle
          linarith
      rw [← Finset.prod_filter, hfilt, Finset.prod_const, Nat.card_Icc]
      simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_comm]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    rw [← Finset.prod_filter]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, hprime⟩, h2⟩; exact ⟨⟨h1, h2⟩, hprime⟩
    · rintro ⟨⟨h1, h2⟩, hprime⟩
      exact ⟨⟨⟨h1, le_trans h2 (Nat.div_le_self n j)⟩, hprime⟩, h2⟩
  have hP1 : (∏ p ∈ (Finset.Ioc (n / 7) n).filter Nat.Prime, p) ≤
      (n + 1) ^ 3 * 2 ^ (n + n / 2 + n / 4) := by
    have h1 := prod_prime_Ioc_split (a := n / 7) (b := n / 2) (c := n)
    have h2 := prod_prime_Ioc_split (a := n / 7) (b := n / 4) (c := n / 2)
    have ha := prod_prime_Ioc_half_le n
    have hb : (∏ p ∈ (Finset.Ioc (n / 4) (n / 2)).filter Nat.Prime, p) ≤ (n + 1) * 2 ^ (n / 2) :=
      (prod_prime_Ioc_le_of_subset (by omega) le_rfl).trans
        ((prod_prime_Ioc_half_le (n / 2)).trans (Nat.mul_le_mul_right _ (by omega)))
    have hc : (∏ p ∈ (Finset.Ioc (n / 7) (n / 4)).filter Nat.Prime, p) ≤ (n + 1) * 2 ^ (n / 4) :=
      (prod_prime_Ioc_le_of_subset (by omega) le_rfl).trans
        ((prod_prime_Ioc_half_le (n / 4)).trans (Nat.mul_le_mul_right _ (by omega)))
    calc (∏ p ∈ (Finset.Ioc (n / 7) n).filter Nat.Prime, p)
        ≤ ((∏ p ∈ (Finset.Ioc (n / 7) (n / 4)).filter Nat.Prime, p) *
            (∏ p ∈ (Finset.Ioc (n / 4) (n / 2)).filter Nat.Prime, p)) *
          (∏ p ∈ (Finset.Ioc (n / 2) n).filter Nat.Prime, p) :=
          h1.trans (Nat.mul_le_mul_right _ h2)
      _ ≤ (((n + 1) * 2 ^ (n / 4)) * ((n + 1) * 2 ^ (n / 2))) * ((n + 1) * 2 ^ n) :=
          Nat.mul_le_mul (Nat.mul_le_mul hc hb) ha
      _ = (n + 1) ^ 3 * 2 ^ (n + n / 2 + n / 4) := by rw [pow_add, pow_add]; ring
  have hP2 : (∏ p ∈ (Finset.Ioc (n / 7) (n / 2)).filter Nat.Prime, p) ≤
      (n + 1) ^ 2 * 2 ^ (n / 2 + n / 4) := by
    have h2 := prod_prime_Ioc_split (a := n / 7) (b := n / 4) (c := n / 2)
    have hb : (∏ p ∈ (Finset.Ioc (n / 4) (n / 2)).filter Nat.Prime, p) ≤ (n + 1) * 2 ^ (n / 2) :=
      (prod_prime_Ioc_le_of_subset (by omega) le_rfl).trans
        ((prod_prime_Ioc_half_le (n / 2)).trans (Nat.mul_le_mul_right _ (by omega)))
    have hc : (∏ p ∈ (Finset.Ioc (n / 7) (n / 4)).filter Nat.Prime, p) ≤ (n + 1) * 2 ^ (n / 4) :=
      (prod_prime_Ioc_le_of_subset (by omega) le_rfl).trans
        ((prod_prime_Ioc_half_le (n / 4)).trans (Nat.mul_le_mul_right _ (by omega)))
    calc (∏ p ∈ (Finset.Ioc (n / 7) (n / 2)).filter Nat.Prime, p)
        ≤ ((n + 1) * 2 ^ (n / 4)) * ((n + 1) * 2 ^ (n / 2)) := h2.trans (Nat.mul_le_mul hc hb)
      _ = (n + 1) ^ 2 * 2 ^ (n / 2 + n / 4) := by rw [pow_add]; ring
  have hP3 : (∏ p ∈ (Finset.Ioc (n / 7) (n / 3)).filter Nat.Prime, p) ≤
      (n + 1) ^ 2 * 2 ^ (n / 3 + n / 6) := by
    have h3 := prod_prime_Ioc_split (a := n / 7) (b := n / 6) (c := n / 3)
    have hb : (∏ p ∈ (Finset.Ioc (n / 6) (n / 3)).filter Nat.Prime, p) ≤ (n + 1) * 2 ^ (n / 3) :=
      (prod_prime_Ioc_le_of_subset (by omega) le_rfl).trans
        ((prod_prime_Ioc_half_le (n / 3)).trans (Nat.mul_le_mul_right _ (by omega)))
    have hc : (∏ p ∈ (Finset.Ioc (n / 7) (n / 6)).filter Nat.Prime, p) ≤ (n + 1) * 2 ^ (n / 6) :=
      (prod_prime_Ioc_le_of_subset (by omega) le_rfl).trans
        ((prod_prime_Ioc_half_le (n / 6)).trans (Nat.mul_le_mul_right _ (by omega)))
    calc (∏ p ∈ (Finset.Ioc (n / 7) (n / 3)).filter Nat.Prime, p)
        ≤ ((n + 1) * 2 ^ (n / 6)) * ((n + 1) * 2 ^ (n / 3)) := h3.trans (Nat.mul_le_mul hc hb)
      _ = (n + 1) ^ 2 * 2 ^ (n / 3 + n / 6) := by rw [pow_add]; ring
  have hP4 : (∏ p ∈ (Finset.Ioc (n / 7) (n / 4)).filter Nat.Prime, p) ≤ (n + 1) * 2 ^ (n / 4) :=
    (prod_prime_Ioc_le_of_subset (by omega) le_rfl).trans
      ((prod_prime_Ioc_half_le (n / 4)).trans (Nat.mul_le_mul_right _ (by omega)))
  have hP5 : (∏ p ∈ (Finset.Ioc (n / 7) (n / 5)).filter Nat.Prime, p) ≤ (n + 1) * 2 ^ (n / 5) :=
    (prod_prime_Ioc_le_of_subset (by omega) le_rfl).trans
      ((prod_prime_Ioc_half_le (n / 5)).trans (Nat.mul_le_mul_right _ (by omega)))
  have hP6 : (∏ p ∈ (Finset.Ioc (n / 7) (n / 6)).filter Nat.Prime, p) ≤ (n + 1) * 2 ^ (n / 6) :=
    (prod_prime_Ioc_le_of_subset (by omega) le_rfl).trans
      ((prod_prime_Ioc_half_le (n / 6)).trans (Nat.mul_le_mul_right _ (by omega)))
  set e := (n + n / 2 + n / 4) + (n / 2 + n / 4) + (n / 3 + n / 6) + n / 4 + n / 5 + n / 6
  have hy_all : y ≤ 64 * (n + 1) ^ 10 * 2 ^ e := by
    rw [hsix] at hy_le
    have hIcc : (Finset.Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by decide
    rw [hIcc] at hy_le
    have hexp6 :
        ∏ j ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
          ∏ p ∈ (Finset.Ioc (n / 7) (n / j)).filter Nat.Prime, p =
        (∏ p ∈ (Finset.Ioc (n / 7) n).filter Nat.Prime, p) *
        ((∏ p ∈ (Finset.Ioc (n / 7) (n / 2)).filter Nat.Prime, p) *
        ((∏ p ∈ (Finset.Ioc (n / 7) (n / 3)).filter Nat.Prime, p) *
        ((∏ p ∈ (Finset.Ioc (n / 7) (n / 4)).filter Nat.Prime, p) *
        ((∏ p ∈ (Finset.Ioc (n / 7) (n / 5)).filter Nat.Prime, p) *
        (∏ p ∈ (Finset.Ioc (n / 7) (n / 6)).filter Nat.Prime, p))))) := by
      simp [Nat.div_one]
    rw [hexp6] at hy_le
    have hprod6 :=
      Nat.mul_le_mul hP1 (Nat.mul_le_mul hP2 (Nat.mul_le_mul hP3
        (Nat.mul_le_mul hP4 (Nat.mul_le_mul hP5 hP6))))
    calc y ≤ 64 * _ := hy_le
      _ ≤ 64 * (((n + 1) ^ 3 * 2 ^ (n + n / 2 + n / 4)) *
          (((n + 1) ^ 2 * 2 ^ (n / 2 + n / 4)) *
          (((n + 1) ^ 2 * 2 ^ (n / 3 + n / 6)) *
          (((n + 1) * 2 ^ (n / 4)) *
          (((n + 1) * 2 ^ (n / 5)) *
          ((n + 1) * 2 ^ (n / 6))))))) := Nat.mul_le_mul_left 64 hprod6
      _ = 64 * (n + 1) ^ 10 * 2 ^ e := by
          dsimp [e]; simp only [pow_add]; ring
  have he60 : 60 * e ≤ 217 * n := by dsimp [e]; omega
  calc y ^ 60 ≤ (64 * (n + 1) ^ 10 * 2 ^ e) ^ 60 := Nat.pow_le_pow_left hy_all 60
    _ = (64 * (n + 1) ^ 10) ^ 60 * 2 ^ (60 * e) := by rw [mul_pow, ← pow_mul, mul_comm e 60]
    _ ≤ (64 * (n + 1) ^ 10) ^ 60 * 2 ^ (217 * n) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he60)

/-- Lower bound on `630!` by splitting into 21 blocks of 30:
`(∏_{j=1}^{20} (30 * j)) ^ 30 ≤ 630!`. -/
private lemma block_le_factorial_630 : (∏ j ∈ Finset.Icc 1 20, 30 * j) ^ 30 ≤ 630 ! := by
  have hstep : ∀ k : ℕ, (∏ j ∈ Finset.Icc 1 k, (30 * j) ^ 30) ≤ (30 * (k + 1)) ! := by
    intro k
    induction k with
    | zero => exact Nat.succ_le_of_lt (Nat.factorial_pos 30)
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      have hblock : ∀ m r : ℕ, m ^ r * m ! ≤ (m + r) ! := by
        intro m r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ', mul_assoc, Nat.add_succ, Nat.factorial_succ]
          exact Nat.mul_le_mul (by omega) ihr
      have h30 := hblock (30 * (k + 1)) 30
      rw [show 30 * (k + 1) + 30 = 30 * (k + 1 + 1) by omega] at h30
      exact (Nat.mul_le_mul_left _ ih).trans h30
  have h20 := hstep 20
  rw [← Finset.prod_pow]
  exact h20

/-- For all `n ≥ 630`, `(65 * (n + 1) ^ 10) ^ 60 * 2 ^ (217 * n) < (n !) ^ 30`. -/
private lemma growth_bound_630 {n : ℕ} (hn : 630 ≤ n) :
    (65 * (n + 1) ^ 10) ^ 60 * 2 ^ (217 * n) < (n !) ^ 30 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : (65 * (630 + 1) ^ 10) ^ 2 < 2 ^ 200 := by norm_num
    have h1p : (65 * (630 + 1) ^ 10) ^ 60 < (2 ^ 200) ^ 30 := by
      have : (65 * (630 + 1) ^ 10) ^ 60 = ((65 * (630 + 1) ^ 10) ^ 2) ^ 30 := by rw [← pow_mul]
      rw [this]
      exact Nat.pow_lt_pow_left h1 (by decide)
    have h2 : 2 ^ 159 < ∏ j ∈ Finset.Icc 1 20, 30 * j := by decide
    have h2p : (2 ^ 159) ^ 30 < (∏ j ∈ Finset.Icc 1 20, 30 * j) ^ 30 :=
      Nat.pow_lt_pow_left h2 (by decide)
    have h2pp : ((2 ^ 159) ^ 30) ^ 30 < (630 !) ^ 30 :=
      Nat.pow_lt_pow_left (lt_of_lt_of_le h2p block_le_factorial_630) (by decide)
    have hpow_gen : ∀ (b a c d : ℕ), 0 < b → a + c ≤ d →
        b ^ a * b ^ c ≤ b ^ d := fun b a c d hb h => by
      rw [← pow_add]; exact Nat.pow_le_pow_right hb h
    have hpow : (2 ^ 200) ^ 30 * 2 ^ (217 * 630) ≤ ((2 ^ 159) ^ 30) ^ 30 := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      exact hpow_gen 2 (200 * 30) (217 * 630) (159 * (30 * 30)) (by decide) (by decide)
    have h2pos : ∀ k : ℕ, 0 < 2 ^ k := fun k => Nat.pow_pos (by decide)
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right h1p (h2pos _))
      (le_of_lt (lt_of_le_of_lt hpow h2pp))
  | succ k hk ih =>
    have hrat : (k + 2) ^ 20 ≤ 2 * (k + 1) ^ 20 := by
      have hlin : 631 * (k + 2) ≤ 632 * (k + 1) := by omega
      have hpow : (631 * (k + 2)) ^ 20 ≤ (632 * (k + 1)) ^ 20 := Nat.pow_le_pow_left hlin 20
      rw [mul_pow, mul_pow] at hpow
      have h632 : 632 ^ 20 ≤ 2 * 631 ^ 20 := by norm_num
      have hmul : 631 ^ 20 * (k + 2) ^ 20 ≤ 631 ^ 20 * (2 * (k + 1) ^ 20) := by
        calc 631 ^ 20 * (k + 2) ^ 20 ≤ 632 ^ 20 * (k + 1) ^ 20 := hpow
          _ ≤ (2 * 631 ^ 20) * (k + 1) ^ 20 := Nat.mul_le_mul_right _ h632
          _ = 631 ^ 20 * (2 * (k + 1) ^ 20) := by rw [mul_comm 2, mul_assoc]
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
    have hrat30 : ((k + 2) ^ 10) ^ 60 ≤ 2 ^ 30 * ((k + 1) ^ 10) ^ 60 := by
      have h30 := Nat.pow_le_pow_left hrat 30
      have hpow_eq : ∀ a : ℕ, (a ^ 20) ^ 30 = (a ^ 10) ^ 60 := fun a => by
        rw [← pow_mul, ← pow_mul]
      rw [mul_pow, hpow_eq, hpow_eq] at h30
      exact h30
    have hstep_pow : 2 ^ 30 * 2 ^ 217 ≤ (k + 1) ^ 30 := by
      have h512 : 512 ≤ k + 1 := by omega
      have h217 : 2 ^ 217 ≤ (2 ^ 8) ^ 30 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by decide)
      calc 2 ^ 30 * 2 ^ 217 ≤ 2 ^ 30 * (2 ^ 8) ^ 30 := Nat.mul_le_mul_left _ h217
        _ = (2 * 2 ^ 8) ^ 30 := by rw [← mul_pow]
        _ = 512 ^ 30 := by norm_num
        _ ≤ (k + 1) ^ 30 := Nat.pow_le_pow_left h512 30
    have hrearr : ∀ a b c d e : ℕ,
        a * (b * c) * (d * e) = (b * e) * (a * c * d) := fun a b c d e => by ring
    have hstep_pos : 0 < 2 ^ 30 * 2 ^ 217 :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    calc (65 * (k + 1 + 1) ^ 10) ^ 60 * 2 ^ (217 * (k + 1))
        = 65 ^ 60 * ((k + 2) ^ 10) ^ 60 * (2 ^ (217 * k) * 2 ^ 217) := by
          rw [mul_pow, mul_add, mul_one, pow_add]
      _ ≤ 65 ^ 60 * (2 ^ 30 * ((k + 1) ^ 10) ^ 60) * (2 ^ (217 * k) * 2 ^ 217) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrat30)
      _ = (2 ^ 30 * 2 ^ 217) * ((65 * (k + 1) ^ 10) ^ 60 * 2 ^ (217 * k)) := by
          rw [mul_pow]; exact hrearr _ _ _ _ _
      _ < (2 ^ 30 * 2 ^ 217) * (k !) ^ 30 := Nat.mul_lt_mul_of_pos_left ih hstep_pos
      _ ≤ (k + 1) ^ 30 * (k !) ^ 30 := Nat.mul_le_mul_right _ hstep_pow
      _ = ((k + 1) !) ^ 30 := by rw [← mul_pow, Nat.factorial_succ]

/-- No solution `(n, x)` with `n ≥ 630` has `x - 1` or `x + 1` being `7`-free. -/
private lemma not_sevenFree_of_ge_630 {n x : ℕ} (hn : 630 ≤ n) (hsol : n ! + 1 = x ^ 2)
    (hfree : (x - 1).IsPowerFree 7 ∨ (x + 1).IsPowerFree 7) : False := by
  obtain ⟨y, hyfree, hy_eq⟩ : ∃ y, y.IsPowerFree 7 ∧ (y = x - 1 ∨ y = x + 1) := by
    rcases hfree with h | h
    · exact ⟨x - 1, h, Or.inl rfl⟩
    · exact ⟨x + 1, h, Or.inr rfl⟩
  have hbd := sevenFree_divisor_bound (by omega) hsol hyfree hy_eq
  have hx_le : x ≤ y + 1 := by rcases hy_eq with rfl | rfl <;> omega
  have hx65 : 65 < x := by
    have h65 : 65 ^ 2 < n ! := by
      calc 65 ^ 2 = 4225 := by decide
        _ < 7 ! := by decide
        _ ≤ n ! := Nat.factorial_le (by omega)
    by_contra hle
    exact absurd (Nat.pow_le_pow_left (by omega : x ≤ 65) 2) (by omega)
  have hy64 : 64 ≤ y := by rcases hy_eq with rfl | rfl <;> omega
  have h64 : (y + 1) ^ 60 ≤ (65 * (n + 1) ^ 10) ^ 60 * 2 ^ (217 * n) := by
    have hy1 : 64 * (y + 1) ≤ 65 * y := by omega
    have h64p : (64 * (y + 1)) ^ 60 ≤ (65 * y) ^ 60 := Nat.pow_le_pow_left hy1 60
    rw [mul_pow, mul_pow] at h64p
    have hswap : ∀ a b c d : ℕ, a * (b * c * d) = b * (a * c * d) := fun a b c d => by ring
    have hmul : 64 ^ 60 * (y + 1) ^ 60 ≤ 64 ^ 60 * ((65 * (n + 1) ^ 10) ^ 60 * 2 ^ (217 * n)) := by
      calc 64 ^ 60 * (y + 1) ^ 60 ≤ 65 ^ 60 * y ^ 60 := h64p
        _ ≤ 65 ^ 60 * ((64 * (n + 1) ^ 10) ^ 60 * 2 ^ (217 * n)) := Nat.mul_le_mul_left _ hbd
        _ = 64 ^ 60 * ((65 * (n + 1) ^ 10) ^ 60 * 2 ^ (217 * n)) := by
            rw [mul_pow, mul_pow]; exact hswap _ _ _ _
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  have hfact_le : (n !) ^ 30 ≤ (y + 1) ^ 60 := by
    have h1 : n ! ≤ (y + 1) ^ 2 := by
      have : x ^ 2 ≤ (y + 1) ^ 2 := Nat.pow_le_pow_left hx_le 2
      omega
    calc (n !) ^ 30 ≤ ((y + 1) ^ 2) ^ 30 := Nat.pow_le_pow_left h1 30
      _ = (y + 1) ^ 60 := by rw [← pow_mul]
  exact absurd (hfact_le.trans h64) (not_le_of_gt (growth_bound_630 hn))

/-- Structurally recursive fast modular exponentiation on `ℕ` (kernel-reducible). -/
private def powModAux (fuel base exp m : ℕ) : ℕ :=
  match fuel with
  | 0 => 1 % m
  | f + 1 =>
    if exp == 0 then 1 % m
    else
      let half := powModAux f base (exp / 2) m
      let sq := (half * half) % m
      if exp % 2 == 0 then sq else (sq * (base % m)) % m

private lemma powModAux_eq : ∀ (fuel base exp m : ℕ), exp < 2 ^ fuel →
    powModAux fuel base exp m = base ^ exp % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro base exp m hexp
    have h0 : exp = 0 := by simp at hexp; omega
    subst h0; simp [powModAux]
  | succ f ih =>
    intro base exp m hexp
    unfold powModAux
    by_cases he0 : exp = 0
    · subst he0; simp
    · simp only [beq_iff_eq, he0, ↓reduceIte]
      have hdiv : exp / 2 < 2 ^ f := by rw [pow_succ'] at hexp; omega
      rw [ih base (exp / 2) m hdiv]
      by_cases hev : exp % 2 = 0
      · simp only [hev, ↓reduceIte]
        rw [← Nat.mul_mod, ← pow_add, show exp / 2 + exp / 2 = exp by omega]
      · simp only [hev, ↓reduceIte]
        have hsq : (base ^ (exp / 2) % m * (base ^ (exp / 2) % m)) % m =
            base ^ (exp / 2 + exp / 2) % m := by
          rw [← Nat.mul_mod, ← pow_add]
        rw [hsq, ← Nat.mul_mod, ← pow_succ, show exp / 2 + exp / 2 + 1 = exp by omega]

/-- Euler's criterion: if `q` is an odd prime with `(q - 1) / 2 < 2 ^ 10` and
`powModAux 10 ((n! % q + 1) % q) ((q - 1) / 2) q = q - 1`, then `n! + 1 ≠ x ^ 2`. -/
private lemma not_sq_of_euler_neg {n x q : ℕ} (hq : q.Prime) (hq_odd : q % 2 = 1)
    (hq_lt : (q - 1) / 2 < 2 ^ 10)
    (heuler : powModAux 10 ((n ! % q + 1) % q) ((q - 1) / 2) q = q - 1) :
    n ! + 1 ≠ x ^ 2 := by
  intro hsol
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rw [powModAux_eq 10 _ _ q hq_lt] at heuler
  have hval : (n ! + 1) ^ ((q - 1) / 2) % q = q - 1 := by
    have h1 : (n ! % q + 1) % q = (n ! + 1) % q := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, Nat.pow_mod, Nat.mod_mod] at heuler
    rwa [Nat.pow_mod]
  rw [hsol, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega] at hval
  have : Fact q.Prime := ⟨hq⟩
  by_cases hqx : q ∣ x
  · have h0 : x ^ (q - 1) % q = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow hqx (by omega))
    omega
  · have hx0 : (x : ZMod q) ≠ 0 := by
      intro h0
      exact hqx ((ZMod.natCast_eq_zero_iff x q).1 h0)
    have hflt : (x : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
    have hmod1 : x ^ (q - 1) % q = 1 := by
      have : ((x ^ (q - 1) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using hflt
      have hme := (ZMod.natCast_eq_natCast_iff _ _ _).1 this
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < q)] at hme
      exact hme
    omega

/-- Running modular factorial check over `steps` consecutive integers starting at `n`,
returning the updated modular factorials at `n + steps` if every step has a quadratic
non-residue witness in `qs`. -/
private def checkBlock (n steps : ℕ) (qs fs : List ℕ) : Option (List ℕ) :=
  match steps with
  | 0 => some fs
  | s + 1 =>
    if (qs.zip fs).any (fun p =>
        powModAux 10 ((p.2 + 1) % p.1) ((p.1 - 1) / 2) p.1 == p.1 - 1) then
      checkBlock (n + 1) s qs ((qs.zip fs).map fun p => ((n + 1) * p.2) % p.1)
    else
      none

private def factMod (n q : ℕ) : ℕ :=
  match n with
  | 0 => 1 % q
  | k + 1 => ((k + 1) * factMod k q) % q

private lemma factMod_eq (n q : ℕ) : factMod n q = n ! % q := by
  induction n with
  | zero => simp [factMod]
  | succ k ih =>
    simp only [factMod, ih, Nat.factorial_succ]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma zip_map_factMod_step (n : ℕ) (l : List ℕ) :
    (l.zip (l.map (factMod n))).map (fun p => ((n + 1) * p.2) % p.1) =
      l.map (factMod (n + 1)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [factMod, ih]

private lemma checkBlock_sound : ∀ (steps n : ℕ) (qs fs fs' : List ℕ),
    (∀ q ∈ qs, q.Prime ∧ q % 2 = 1 ∧ (q - 1) / 2 < 2 ^ 10) →
    fs = qs.map (factMod n) →
    checkBlock n steps qs fs = some fs' →
    fs' = qs.map (factMod (n + steps)) ∧
      (∀ k x, n ≤ k → k < n + steps → k ! + 1 ≠ x ^ 2) := by
  intro steps
  induction steps with
  | zero =>
    intro n qs fs fs' _ hfs hchk
    simp only [checkBlock, Option.some.injEq] at hchk
    exact ⟨hchk ▸ hfs, fun k x h1 h2 => by omega⟩
  | succ s ih =>
    intro n qs fs fs' hqs hfs hchk
    simp only [checkBlock] at hchk
    split at hchk
    · rename_i hok
      have hmap_eq : (qs.zip fs).map (fun p => ((n + 1) * p.2) % p.1) =
          qs.map (factMod (n + 1)) := by
        rw [hfs]; exact zip_map_factMod_step n qs
      have ⟨hfs', hrest⟩ := ih (n + 1) qs _ fs' hqs hmap_eq hchk
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 s] using hfs', fun k x hlo hhi => ?_⟩
      by_cases hkn : k = n
      · subst hkn
        rw [List.any_eq_true] at hok
        obtain ⟨⟨q, f⟩, hmem, hpred⟩ := hok
        rw [beq_iff_eq] at hpred
        have hqf : q ∈ qs ∧ f = factMod k q := by
          rw [hfs] at hmem
          have hzip : ∀ (l : List ℕ), (q, f) ∈ l.zip (l.map (factMod k)) →
              q ∈ l ∧ f = factMod k q := by
            intro l hl
            induction l with
            | nil => simp at hl
            | cons a t iht =>
              simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hl
              rcases hl with ⟨rfl, rfl⟩ | htl
              · exact ⟨List.mem_cons_self .., rfl⟩
              · exact ⟨List.mem_cons_of_mem _ (iht htl).1, (iht htl).2⟩
          exact hzip qs hmem
        have ⟨hq_prime, hq_odd, hq_lt⟩ := hqs q hqf.1
        rw [hqf.2, factMod_eq] at hpred
        exact not_sq_of_euler_neg hq_prime hq_odd hq_lt hpred
      · exact hrest k x (by omega) (by omega)
    · cases hchk

private def coverPrimes : List ℕ :=
  [631, 641, 643, 647, 653, 659, 661, 673, 677, 691]

private def fs58 : List ℕ := [288, 91, 265, 73, 186, 274, 333, 465, 499, 23]
private def fs108 : List ℕ := [483, 632, 463, 116, 375, 476, 657, 164, 37, 9]
private def fs158 : List ℕ := [395, 331, 84, 592, 361, 622, 361, 576, 49, 80]
private def fs208 : List ℕ := [618, 116, 636, 108, 51, 529, 71, 342, 214, 51]
private def fs258 : List ℕ := [328, 325, 21, 320, 29, 124, 335, 610, 107, 417]
private def fs308 : List ℕ := [45, 121, 377, 514, 88, 143, 252, 277, 248, 634]
private def fs358 : List ℕ := [197, 174, 110, 270, 411, 251, 148, 578, 9, 145]
private def fs408 : List ℕ := [203, 99, 31, 300, 532, 548, 10, 31, 132, 50]
private def fs433 : List ℕ := [379, 46, 178, 379, 145, 592, 299, 220, 514, 453]
private def fs458 : List ℕ := [344, 263, 199, 189, 279, 288, 481, 157, 51, 140]
private def fs508 : List ℕ := [42, 449, 126, 207, 318, 55, 355, 73, 501, 187]
private def fs558 : List ℕ := [245, 512, 470, 595, 91, 123, 194, 159, 512, 238]
private def fs608 : List ℕ := [581, 166, 542, 387, 376, 570, 451, 446, 78, 496]
private def fs630 : List ℕ := [630, 382, 125, 276, 633, 547, 236, 578, 394, 41]

private lemma coverPrimes_spec :
    ∀ q ∈ coverPrimes, q.Prime ∧ q % 2 = 1 ∧ (q - 1) / 2 < 2 ^ 10 := by
  intro q hq
  simp only [coverPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide, by decide⟩

private lemma chk01 : checkBlock 8 50 coverPrimes (coverPrimes.map (factMod 8)) = some fs58 := by
  decide
private lemma chk02 : checkBlock 58 50 coverPrimes fs58 = some fs108 := by decide
private lemma chk03 : checkBlock 108 50 coverPrimes fs108 = some fs158 := by decide
private lemma chk04 : checkBlock 158 50 coverPrimes fs158 = some fs208 := by decide
private lemma chk05 : checkBlock 208 50 coverPrimes fs208 = some fs258 := by decide
private lemma chk06 : checkBlock 258 50 coverPrimes fs258 = some fs308 := by decide
private lemma chk07 : checkBlock 308 50 coverPrimes fs308 = some fs358 := by decide
private lemma chk08 : checkBlock 358 50 coverPrimes fs358 = some fs408 := by decide
private lemma chk09a : checkBlock 408 25 coverPrimes fs408 = some fs433 := by decide
private lemma chk09b : checkBlock 433 25 coverPrimes fs433 = some fs458 := by decide
private lemma chk10 : checkBlock 458 50 coverPrimes fs458 = some fs508 := by decide
private lemma chk11 : checkBlock 508 50 coverPrimes fs508 = some fs558 := by decide
private lemma chk12 : checkBlock 558 50 coverPrimes fs558 = some fs608 := by decide
private lemma chk13 : checkBlock 608 22 coverPrimes fs608 = some fs630 := by decide

private lemma no_solution_8_to_629 {n x : ℕ} (hlo : 8 ≤ n) (hhi : n < 630) :
    n ! + 1 ≠ x ^ 2 := by
  have ⟨h58, c01⟩ := checkBlock_sound 50 8 coverPrimes _ fs58 coverPrimes_spec rfl chk01
  have ⟨h108, c02⟩ := checkBlock_sound 50 58 coverPrimes _ fs108 coverPrimes_spec h58 chk02
  have ⟨h158, c03⟩ := checkBlock_sound 50 108 coverPrimes _ fs158 coverPrimes_spec h108 chk03
  have ⟨h208, c04⟩ := checkBlock_sound 50 158 coverPrimes _ fs208 coverPrimes_spec h158 chk04
  have ⟨h258, c05⟩ := checkBlock_sound 50 208 coverPrimes _ fs258 coverPrimes_spec h208 chk05
  have ⟨h308, c06⟩ := checkBlock_sound 50 258 coverPrimes _ fs308 coverPrimes_spec h258 chk06
  have ⟨h358, c07⟩ := checkBlock_sound 50 308 coverPrimes _ fs358 coverPrimes_spec h308 chk07
  have ⟨h408, c08⟩ := checkBlock_sound 50 358 coverPrimes _ fs408 coverPrimes_spec h358 chk08
  have ⟨h433, c09a⟩ := checkBlock_sound 25 408 coverPrimes _ fs433 coverPrimes_spec h408 chk09a
  have ⟨h458, c09b⟩ := checkBlock_sound 25 433 coverPrimes _ fs458 coverPrimes_spec h433 chk09b
  have ⟨h508, c10⟩ := checkBlock_sound 50 458 coverPrimes _ fs508 coverPrimes_spec h458 chk10
  have ⟨h558, c11⟩ := checkBlock_sound 50 508 coverPrimes _ fs558 coverPrimes_spec h508 chk11
  have ⟨h608, c12⟩ := checkBlock_sound 50 558 coverPrimes _ fs608 coverPrimes_spec h558 chk12
  have ⟨_, c13⟩ := checkBlock_sound 22 608 coverPrimes _ fs630 coverPrimes_spec h608 chk13
  by_cases h1 : n < 58
  · exact c01 n x hlo h1
  by_cases h2 : n < 108
  · exact c02 n x (by omega) h2
  by_cases h3 : n < 158
  · exact c03 n x (by omega) h3
  by_cases h4 : n < 208
  · exact c04 n x (by omega) h4
  by_cases h5 : n < 258
  · exact c05 n x (by omega) h5
  by_cases h6 : n < 308
  · exact c06 n x (by omega) h6
  by_cases h7 : n < 358
  · exact c07 n x (by omega) h7
  by_cases h8 : n < 408
  · exact c08 n x (by omega) h8
  by_cases h9a : n < 433
  · exact c09a n x (by omega) h9a
  by_cases h9b : n < 458
  · exact c09b n x (by omega) h9b
  by_cases h10 : n < 508
  · exact c10 n x (by omega) h10
  by_cases h11 : n < 558
  · exact c11 n x (by omega) h11
  by_cases h12 : n < 608
  · exact c12 n x (by omega) h12
  · exact c13 n x (by omega) hhi

private lemma sq_ne_of_between {m x : ℕ} (a : ℕ) (hlo : a ^ 2 < m)
    (hhi : m < (a + 1) ^ 2) : x ^ 2 ≠ m := by
  intro h
  rcases le_or_gt x a with hxa | hax
  · exact (not_le_of_gt hlo) (h ▸ Nat.pow_le_pow_left hxa 2)
  · exact (not_le_of_gt hhi) (h ▸ Nat.pow_le_pow_left hax 2)

end SevenFreeHelpers

/-- **Brocard–Ramanujan solutions with $x - 1$ or $x + 1$ seven-free.** If natural numbers $n$
and $x$ satisfy $n! + 1 = x^2$ and $x - 1$ or $x + 1$ is $7$-free, then $(n, x)$ is one of
$(4, 5)$, $(5, 11)$ and $(7, 71)$.

Source: Abderrahim Makki Naciri, *On the Brocard-Ramanujan Equation with 7-Free
Integers and Prime Powers*, INTEGERS 25 (2025), Article A71, Theorem 1(i),
second sentence (`integers-2025-A71-thm-1`). -/
public theorem brocardRamanujan_sevenFree_subset :
    {p : ℕ × ℕ | p.1 ! + 1 = p.2 ^ 2 ∧
      ((p.2 - 1).IsPowerFree 7 ∨ (p.2 + 1).IsPowerFree 7)} ⊆
      {(4, 5), (5, 11), (7, 71)} := by
  rintro ⟨n, x⟩ ⟨hsol, hfree⟩
  dsimp only at hsol hfree
  by_cases hn630 : 630 ≤ n
  · exact (not_sevenFree_of_ge_630 hn630 hsol hfree).elim
  by_cases hn8 : 8 ≤ n
  · exact (no_solution_8_to_629 hn8 (by omega) hsol).elim
  · interval_cases n <;> norm_num [Nat.factorial] at hsol
    · exact (sq_ne_of_between 1 (by decide) (by decide) hsol.symm).elim
    · exact (sq_ne_of_between 1 (by decide) (by decide) hsol.symm).elim
    · exact (sq_ne_of_between 1 (by decide) (by decide) hsol.symm).elim
    · exact (sq_ne_of_between 2 (by decide) (by decide) hsol.symm).elim
    · have hx : x = 5 := Nat.pow_left_injective (by decide : 2 ≠ 0) hsol.symm
      subst x; simp
    · have hx : x = 11 := Nat.pow_left_injective (by decide : 2 ≠ 0) hsol.symm
      subst x; simp
    · exact (sq_ne_of_between 26 (by decide) (by decide) hsol.symm).elim
    · have hx : x = 71 := Nat.pow_left_injective (by decide : 2 ≠ 0) hsol.symm
      subst x; simp

end

end MetaMathlibExt
