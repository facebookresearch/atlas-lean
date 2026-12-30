/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.Ring

/-!
# Integral specialization along a rational polynomial family

A polynomial conjugacy, when available, allows patching at two different primes by ordinary
integer congruences. No assertion that arbitrary rational conjugators belong to such a family
is involved.
-/

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open Polynomial

private theorem exists_crt_argument {a b : ℤ} (hcop : IsCoprime a b) :
    ∃ t : ℤ, ∀ f : ℤ[X], a ∣ f.eval 1 → b ∣ f.eval 0 → a * b ∣ f.eval t := by
  obtain ⟨r, s, hrs⟩ := hcop
  refine ⟨s * b, fun f ha hb ↦ (show IsCoprime a b from ⟨r, s, hrs⟩).mul_dvd ?_ ?_⟩
  · have hdiv : a ∣ s * b - 1 := ⟨-r, by rw [← hrs]; ring⟩
    have hd := hdiv.trans (sub_dvd_eval_sub (s * b) 1 f)
    simpa using dvd_add hd ha
  · have hdiv : b ∣ s * b - 0 := by simp
    have hd := hdiv.trans (sub_dvd_eval_sub (s * b) 0 f)
    simpa using dvd_add hd hb

/-- **Common specialization for integer numerators.** Let $p$ be a prime not dividing $q$, and
let $D$ be a positive common denominator. There is an integer $t$, independent of the polynomial,
such that $D\mid F(t)$ whenever $D\mid p^iF(0)$ and $D\mid q^jF(1)$ for some $i,j\ge0$.
This is an elementary specialization criterion, not an assertion of rational polynomial conjugacy.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; specialization proved here)][eisele-margolis2018zassenhaus]. -/
public theorem exists_specialization_for_numerators {p q D : ℕ} (hp : p.Prime) (hpq : p.Coprime q)
    (hD : D ≠ 0) : ∃ t : ℤ, ∀ f : ℤ[X],
      (∃ i : ℕ, (D : ℤ) ∣ (p : ℤ)^i * f.eval 0) →
      (∃ j : ℕ, (D : ℤ) ∣ (q : ℤ)^j * f.eval 1) → (D : ℤ) ∣ f.eval t := by
  let a := ordProj[p] D
  let b := ordCompl[p] D
  have hab : a * b = D := Nat.ordProj_mul_ordCompl_eq_self D p
  have hpb : p.Coprime b := Nat.coprime_ordCompl hp hD
  obtain ⟨t, ht⟩ := exists_crt_argument (hpb.pow_left (D.factorization p)).isCoprime
  refine ⟨t, fun f ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_⟩
  have he : (a : ℤ) * (b : ℤ) = D := by exact_mod_cast hab
  rw [← he] at hi hj ⊢
  apply ht
  · apply ((hpq.pow_left (D.factorization p)).pow_right j).isCoprime.dvd_of_dvd_mul_left
    simpa [a] using (dvd_mul_right (a : ℤ) (b : ℤ)).trans hj
  · apply (hpb.symm.pow_right i).isCoprime.dvd_of_dvd_mul_left
    simpa using (dvd_mul_left (b : ℤ) (a : ℤ)).trans hi

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
private theorem common_denominator {ι : Type*} [Finite ι] (F : ι → ℚ[X]) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ i, ∃ g : ℤ[X], ∀ t : ℤ, ((g.eval t : ℤ) : ℚ) = d * (F i).eval (t : ℚ) := by
  obtain ⟨⟨_, d, hd, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((nonZeroDivisors ℤ).map (C : ℤ →+* ℤ[X])) F
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, fun i ↦ ?_⟩
  obtain ⟨g, hg⟩ := h i
  refine ⟨g, fun t ↦ ?_⟩
  change g.map (Int.castRingHom ℚ) = (C d).map (Int.castRingHom ℚ) * F i at hg
  simpa only [eval_intCast_map, Int.cast_id, map_C, eval_mul, eval_C, Int.coe_castRingHom] using
    congrArg (eval (t : ℚ)) hg

/-- **Simultaneous integral evaluation.** Let $p$ be prime, $p\nmid q$, and take a finite family
of rational polynomials. If each value at zero has denominator dividing a power of $p$ and each
value at one has denominator dividing a power of $q$, then all the polynomials take integer
values at one common integer argument.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; specialization proved here)][eisele-margolis2018zassenhaus]. -/
public theorem exists_simultaneous_int_eval {ι : Type*} [Finite ι] {p q : ℕ} (hp : p.Prime)
    (hpq : p.Coprime q) (F : ι → ℚ[X])
    (h₀ : ∀ i, ∃ (k : ℕ) (z : ℤ), (p : ℚ) ^ k * (F i).eval 0 = z)
    (h₁ : ∀ i, ∃ (k : ℕ) (z : ℤ), (q : ℚ) ^ k * (F i).eval 1 = z) :
    ∃ t : ℤ, ∀ i, ∃ z : ℤ, (F i).eval (t : ℚ) = z := by
  obtain ⟨d, hd, hn⟩ := common_denominator F
  obtain ⟨t, ht⟩ := exists_specialization_for_numerators hp hpq (Int.natAbs_ne_zero.mpr hd)
  have hdiv (z : ℤ) : (d.natAbs : ℤ) ∣ z ↔ d ∣ z := by rw [Int.natCast_natAbs, abs_dvd]
  refine ⟨t, fun i ↦ ?_⟩
  obtain ⟨f, hf⟩ := hn i
  have lift_dvd (s : ℤ) (r k : ℕ) (z : ℤ) (h : (r : ℚ) ^ k * (F i).eval (s : ℚ) = z) :
      (d.natAbs : ℤ) ∣ (r : ℤ) ^ k * f.eval s := by
    refine (hdiv _).mpr ⟨z, ?_⟩
    have he : (r : ℚ) ^ k * (f.eval s : ℤ) = d * (z : ℚ) := by
      rw [hf, mul_left_comm, h]
    exact_mod_cast he
  obtain ⟨k, z, hzero⟩ := h₀ i
  obtain ⟨j, w, hone⟩ := h₁ i
  obtain ⟨v, hv⟩ := (hdiv _).mp (ht f ⟨k, lift_dvd 0 p k z (by simpa using hzero)⟩
    ⟨j, lift_dvd 1 q j w (by simpa using hone)⟩)
  refine ⟨v, mul_left_cancel₀ (Int.cast_ne_zero.mpr hd : (d : ℚ) ≠ 0) ?_⟩
  rw [← hf]
  exact_mod_cast hv

end MathlibExt.GroupTheory.ZassenhausConjecture
