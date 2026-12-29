/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.AlmostPrimeCounting
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.NumberTheory.AlmostPrime

/-!
# Counting semiprimes by the smaller prime factor

Count ordered pairs with first factor at most the square root of the cutoff. The excess is
exactly the number of strictly decreasing pairs in the small square, not half the square:
a prime square must be counted once.
-/

open Finset Real

namespace MetaMathlibExt
namespace Semiprime

private lemma factors {n : ℕ} (hn : Nat.IsAlmostPrime 2 n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q = n := by
  obtain ⟨a, b, he⟩ := List.length_eq_two.mp (ArithmeticFunction.cardFactors_apply.symm.trans hn.2)
  have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [he])
  have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [he])
  have hp := Nat.prod_primeFactorsList hn.1
  simp only [he, List.prod_cons, List.prod_nil, mul_one] at hp
  rcases le_total a b with h | h
  · exact ⟨a, b, ha, hb, h, hp⟩
  · exact ⟨b, a, hb, ha, h, (mul_comm _ _).trans hp⟩

private lemma unique {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : a.Prime) (hb : b.Prime)
    (hpq : p ≤ q) (hab : a ≤ b) (he : p * q = a * b) : p = a ∧ q = b := by
  have h₁ := hp.dvd_mul.mp (show p ∣ a * b by rw [← he]; exact dvd_mul_right _ _)
  have h₂ := ha.dvd_mul.mp (show a ∣ p * q by rw [he]; exact dvd_mul_right _ _)
  rw [Nat.prime_dvd_prime_iff_eq hp ha, Nat.prime_dvd_prime_iff_eq hp hb] at h₁
  rw [Nat.prime_dvd_prime_iff_eq ha hp, Nat.prime_dvd_prime_iff_eq ha hq] at h₂
  have h : p = a := by omega
  subst a
  exact ⟨rfl, Nat.mul_left_cancel hp.pos he⟩

private lemma mem {T : ℝ} {p : ℕ} : p ∈ Nat.primesLE ⌊exp T⌋₊ ↔ p.Prime ∧ log p ≤ T := by
  rw [Nat.mem_primesLE, Nat.le_floor_iff (exp_pos _).le, and_comm]
  exact and_congr_right fun hp => (log_le_iff_le_exp (by exact_mod_cast hp.pos)).symm

private lemma prod {T : ℝ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    p * q ≤ ⌊exp T⌋₊ ↔ log p + log q ≤ T := by
  rw [Nat.le_floor_iff (exp_pos _).le, Nat.cast_mul,
    ← log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero),
    log_le_iff_le_exp (by exact_mod_cast Nat.mul_pos hp.pos hq.pos)]

end Semiprime

/-- For every real `T`, the count of products of two primes up to `exp T`, including squares,
plus the number of unordered distinct pairs of primes up to `exp (T/2)`, is the sum of
`π(exp T / p)` over primes `p ≤ exp (T/2)`. -/
public theorem semiprime_hyperbola (T : ℝ) :
    almostPrimeCounting 2 ⌊exp T⌋₊ + (Nat.primeCounting ⌊exp (T / 2)⌋₊).choose 2 =
      ∑ p ∈ Nat.primesLE ⌊exp (T / 2)⌋₊, Nat.primeCounting ⌊exp (T - log p)⌋₊ := by
  let S := Nat.primesLE ⌊exp (T / 2)⌋₊
  let P : Finset (Σ _ : ℕ, ℕ) := S.sigma fun p => Nat.primesLE ⌊exp (T - log p)⌋₊
  have hP (p q : ℕ) : (⟨p, q⟩ : Σ _ : ℕ, ℕ) ∈ P ↔
      (p.Prime ∧ log p ≤ T / 2) ∧ q.Prime ∧ log q ≤ T - log p := by
    simp only [P, S, mem_sigma, Semiprime.mem]
  have hc : P.card = ∑ p ∈ S, Nat.primeCounting ⌊exp (T - log p)⌋₊ := by
    simp only [P, card_sigma, Nat.primesLE_card_eq_primeCounting]
  have hgood : (P.filter (fun z => z.1 ≤ z.2)).card = almostPrimeCounting 2 ⌊exp T⌋₊ := by
    rw [almostPrimeCounting_eq_card_filter]
    refine card_bij (fun z _ => z.1 * z.2) ?_ ?_ ?_
    · rintro ⟨p, q⟩ hz
      obtain ⟨hm, _⟩ := mem_filter.mp hz
      obtain ⟨⟨hp, _⟩, hq, h⟩ := (hP p q).mp hm
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hq.pos,
        (Semiprime.prod hp hq).mpr (by linarith)⟩, hp.mul_isAlmostPrime_two hq⟩
    · rintro ⟨p, q⟩ h ⟨a, b⟩ h' he
      simp only [mem_filter, hP] at h h'
      obtain ⟨rfl, rfl⟩ := Semiprime.unique h.1.1.1 h.1.2.1 h'.1.1.1 h'.1.2.1 h.2 h'.2 he
      rfl
    · intro n hn
      obtain ⟨hl, h⟩ := mem_filter.mp hn
      obtain ⟨p, q, hp, hq, hpq, rfl⟩ := Semiprime.factors h
      have ht := (Semiprime.prod hp hq).mp (mem_Ioc.mp hl).2
      have hle := log_le_log (by exact_mod_cast hp.pos : 0 < (p : ℝ)) (Nat.cast_le.mpr hpq)
      exact ⟨⟨p, q⟩, mem_filter.mpr ⟨(hP p q).mpr
        ⟨⟨hp, by linarith⟩, hq, by linarith⟩, hpq⟩, rfl⟩
  have hbad : (P.filter (fun z => ¬z.1 ≤ z.2)).card = S.card.choose 2 := by
    rw [← card_product_filter_lt]
    refine card_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_
    · rintro ⟨p, q⟩ hz
      simp only [mem_filter, hP, not_le] at hz
      obtain ⟨⟨⟨hp, h⟩, hq, _⟩, hqp⟩ := hz
      have hl := log_le_log (by exact_mod_cast hq.pos : 0 < (q : ℝ)) (Nat.cast_le.mpr hqp.le)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨Semiprime.mem.mpr ⟨hq, hl.trans h⟩,
        Semiprime.mem.mpr ⟨hp, h⟩⟩, hqp⟩
    · rintro ⟨p, q⟩ _ ⟨a, b⟩ _ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rfl
    · rintro ⟨q, p⟩ hz
      simp only [mem_filter, mem_product, S, Semiprime.mem] at hz
      obtain ⟨⟨⟨hq, h⟩, hp, h'⟩, hqp⟩ := hz
      exact ⟨⟨p, q⟩, mem_filter.mpr ⟨(hP p q).mpr ⟨⟨hp, h'⟩, hq, by linarith⟩,
        not_le.mpr hqp⟩, rfl⟩
  rw [show Nat.primeCounting ⌊exp (T / 2)⌋₊ = S.card from
    (Nat.primesLE_card_eq_primeCounting _).symm, ← hgood, ← hbad, ← hc]
  exact card_filter_add_card_filter_not _

end MetaMathlibExt
