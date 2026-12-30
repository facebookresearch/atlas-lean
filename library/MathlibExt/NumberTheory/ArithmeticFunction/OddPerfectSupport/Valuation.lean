/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.PrimitiveFactors
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Contributions to the exponents of five and seventeen

The orders of units modulo either prime are powers of two. For a candidate,
each geometric sum at a prime divisor has odd length or twice an odd
length, so only residues one and minus one can contribute. Lifting the
exponent expresses the contribution in terms of the length and, at the
Euler prime, the successor of that prime.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

variable {N E l p k : ℕ}

/-- Positivity at `p ≥ 2` by `geom_sum_pos` and `Nat.geomSum_eq`. -/
private theorem geom_pos (hp : 2 ≤ p) (k : ℕ) : 0 < geom p k := by
  rw [geom, ← Nat.geomSum_eq hp]
  exact geom_sum_pos (Nat.zero_le _) (Nat.succ_ne_zero _)

private theorem lift (hl : l.Prime) (hl5 : 5 ≤ l) (hp : 2 ≤ p) (hd : l ∣ p - 1)
    (hk : 0 < k) :
    (p ^ k - 1).factorization l = (p - 1).factorization l + k.factorization l := by
  let : Fact l.Prime := ⟨hl⟩
  have hn : ¬l ∣ p := by
    intro he
    have := Nat.dvd_sub he hd
    rw [show p - (p - 1) = 1 by omega] at this
    exact hl.not_dvd_one this
  simp only [Nat.factorization_def _ hl]
  simpa only [one_pow] using Nat.multiplicity_pow_sub_pow
    (hl.odd_of_ne_two (by omega)) (by omega : 1 < p) hd hn hk.ne'

/-- At a base `p ≥ 2` congruent to one modulo a prime `l ≥ 5`, the exponent
of `l` in the geometric sum equals its exponent in the length, by
`Nat.multiplicity_pow_sub_pow`. -/
theorem valuation_one (hl : l.Prime) (hl5 : 5 ≤ l) (hp : 2 ≤ p) (hd : l ∣ p - 1) (k : ℕ) :
    (geom p k).factorization l = (k + 1).factorization l := by
  have he := lift hl hl5 hp hd (Nat.succ_pos k)
  rw [← geom_mul hp, Nat.factorization_mul (geom_pos hp _).ne' (by omega),
    Finsupp.add_apply, Nat.succ_eq_add_one] at he
  omega

/-- At a base `p ≥ 2` congruent to minus one modulo a prime `l ≥ 5` and odd
exponent, the valuation is the sum of those in the length and in
the successor of the base. Apply `Nat.multiplicity_pow_sub_pow` to the square. -/
theorem valuation_neg (hl : l.Prime) (hl5 : 5 ≤ l) (hp : 2 ≤ p) (hd : l ∣ p + 1)
    (hk : 2 ∣ k + 1) :
    (geom p k).factorization l = (k + 1).factorization l + (p + 1).factorization l := by
  obtain ⟨m, hm⟩ := hk
  have hm0 : 0 < m := by omega
  have hs : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.one_mul, sq]
    omega
  have ht : l ∣ p ^ 2 - 1 := hs ▸ dvd_mul_of_dvd_left hd (p - 1)
  have he := lift hl hl5 (by nlinarith : 2 ≤ p ^ 2) ht hm0
  rw [← pow_mul, ← hm, ← geom_mul hp, hs,
    Nat.factorization_mul (geom_pos hp k).ne' (by omega), Finsupp.add_apply,
    Nat.factorization_mul (Nat.succ_ne_zero _) (by omega), Finsupp.add_apply,
    Nat.succ_eq_add_one] at he
  have hzero : (2 : ℕ).factorization l = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
  rw [hm, Nat.factorization_mul (by decide) hm0.ne', Finsupp.add_apply, hzero]
  omega

private theorem residues (hl : l.Prime) (hpow : l - 1 ∣ 2 ^ 4) (hp : 2 ≤ p)
    (hk : ¬4 ∣ k + 1) (hd : l ∣ geom p k) :
    l ∣ p - 1 ∨ (2 ∣ k + 1 ∧ l ∣ p + 1) := by
  let : Fact l.Prime := ⟨hl⟩
  have he := dvd_mul_of_dvd_left hd (p - 1)
  rw [geom_mul hp] at he
  have hz : (p : ZMod l) ^ (k + 1) = 1 := by
    have hu : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have ht := ((Nat.modEq_iff_dvd' hu).mpr he).symm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  have hne : (p : ZMod l) ≠ 0 := by
    intro e
    simp [e] at hz
  have ho := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hne)
  have hm := orderOf_dvd_iff_pow_eq_one.mpr hz
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (ho.trans hpow)
  rw [hi] at hm
  have hsmall : i < 2 := by
    by_contra! hi'
    exact hk ((Nat.pow_dvd_pow 2 hi').trans hm)
  have h1 : (p : ZMod l) = 1 → l ∣ p - 1 := by
    intro e
    apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [e]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · left
    apply h1
    simpa using (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hi))
  have hi1 : i = 1 := by omega
  rw [hi1, pow_one] at hm hi
  rcases sq_eq_one_iff.mp (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hi)) with he | he
  · exact Or.inl (h1 he)
  refine Or.inr ⟨hm, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  simp [he]

/-- For a candidate, if a geometric sum contributes a factor of five or
seventeen, either the base is one modulo that prime and the prime divides
the length, or the base is the Euler prime and its successor is divisible
by that prime. -/
theorem Candidate.contributes (h : Candidate N E) (hl : l = 5 ∨ l = 17)
    (hp : p ∈ N.primeFactors) (hd : l ∣ geom p (N.factorization p)) :
    (l ∣ p - 1 ∧ l ∣ N.factorization p + 1) ∨ (p = E ∧ l ∣ p + 1) := by
  have hprime : l.Prime := by rcases hl with rfl | rfl <;> decide
  have h16 : l - 1 ∣ 2 ^ 4 := by rcases hl with rfl | rfl <;> decide
  have ht := (Nat.prime_of_mem_primeFactors hp).two_le
  have hk : ¬4 ∣ N.factorization p + 1 := by
    by_cases he : p = E
    · subst p
      have := h.exp_four
      omega
    have := Nat.even_iff.mp (h.others p hp he)
    omega
  rcases residues hprime h16 ht hk hd with he | ⟨hk', he⟩
  · have ho := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr he).symm
    exact Or.inl ⟨he, ((geom_congr ht ho _).dvd_iff dvd_rfl).mp hd⟩
  right
  refine ⟨?_, he⟩
  by_contra hn
  have := Nat.even_iff.mp (h.others p hp hn)
  omega

/-- The factorization entry at any index at least five of a perfect number is the sum of
the valuations of the individual geometric sums, by `Nat.factorization_prod`. -/
theorem valuation_sum (hN : N.Perfect) (hl5 : 5 ≤ l) :
    N.factorization l = ∑ p ∈ N.primeFactors, (geom p (N.factorization p)).factorization l := by
  have he := congrArg (fun n : ℕ => n.factorization l) (prod_geom hN)
  have hzero : (2 : ℕ).factorization l = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
  rw [Nat.factorization_mul (by decide) hN.2.ne', Finsupp.add_apply, hzero, zero_add,
    Nat.factorization_prod (fun p hp =>
      (geom_pos (Nat.prime_of_mem_primeFactors hp).two_le _).ne'),
    Finsupp.coe_finsetSum, Finset.sum_apply] at he
  exact he.symm

/-- When five divides a candidate, one of its prime divisors must supply
a factor of five together with the required support. -/
theorem Candidate.supplies (h : Candidate N E) (h5 : 5 ∈ N.primeFactors) :
    Supplies N.primeFactors := by
  have he : 5 ∣ ∏ p ∈ N.primeFactors, geom p (N.factorization p) := by
    rw [prod_geom h.perfect]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h5) _
  obtain ⟨p, hp, hd⟩ := Nat.prime_five.prime.exists_mem_finset_dvd he
  refine ⟨p, hp, ?_⟩
  have ht := h.five_le hp
  rcases h.contributes (Or.inl rfl) hp hd with ⟨h₁, h₂⟩ | ⟨rfl, h₁⟩
  · right
    refine ⟨by omega, supported_of_dvd h.perfect ?_⟩
    exact (geom_dvd (by omega : 2 ≤ p) h₂).trans (geom_dvd_double h.perfect hp)
  left
  exact ⟨by omega, h.euler_mod, supported_of_dvd h.perfect
    (h.succ_dvd.trans (geom_dvd_double h.perfect hp))⟩

end MetaMathlibExt.OddPerfectSupport
