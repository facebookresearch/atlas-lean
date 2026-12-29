/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The norm-based binomial irreducibility arguments are adapted from
leanprover-community/mathlib4, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Mathlib/FieldTheory/KummerExtension.lean.
Copyright (c) 2023 Andrew Yang, Patrick Lutz. All rights reserved.
Released under Apache 2.0 license as described in the source repository's LICENSE.
Authors: Andrew Yang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Capelli's theorem for polynomial power composition

This file proves the prime-divisor and fourth-power criterion for reducibility of
`f.comp (X ^ r)`, where `f : ℤ[X]` and `2 ≤ r`. For irreducible `f` (Capelli's theorem, the
setting of the source) the proof treats constant polynomials separately, applies Gauss's lemma
and composition irreducibility, and proves the even-exponent binomial criterion using norms in
root extensions; for reducible `f` both sides of the criterion hold.

Source: Pradipto Banerjee and Amit Kundu, "On
an Irreducibility Question Concerning Palindromic
Non-cyclotomic 0,1-Polynomials", *INTEGERS* 24 (2024),
Article A71
(<https://math.colgate.edu/~integers/vol24.html>), Theorem 1.2.
-/

set_option autoImplicit false

@[expose] public section

open Polynomial

private theorem two_pow_irreducible_of_signs (K : Type*) [Field K] (a : K)
    (ha : ∀ b : K, b ^ 2 ≠ a) (hna : ∀ b : K, b ^ 2 ≠ -a) (k : ℕ) :
    Irreducible (X ^ (2 ^ k) - C a) := by
  induction k with
  | zero => simpa using irreducible_X_sub_C a
  | succ k ih =>
    rw [pow_succ']
    apply irreducible_X_pow_mul_sub_C ih
    have := Fact.mk ih
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro b hb
    have hnorm := congrArg (Algebra.norm K) hb
    rw [map_pow, norm_root_X_pow_sub_C (pow_ne_zero k (by decide))] at hnorm
    rcases Nat.even_or_odd (2 ^ k) with he | ho
    · rw [he.neg_one_pow, one_mul] at hnorm
      exact hna _ hnorm
    · rw [ho.neg_one_pow, neg_one_mul, neg_neg] at hnorm
      exact ha _ hnorm

private theorem two_pow_irreducible (K : Type*) [Field K] (a : K) (k : ℕ)
    (h4 : Irreducible (X ^ 4 - C a)) :
    Irreducible (X ^ (2 ^ k) - C a) := by
  have h2 : Irreducible (X ^ 2 - C a) := by
    refine of_irreducible_expand two_ne_zero ?_
    rw [expand_eq_comp_X_pow]
    simpa [sub_comp, pow_comp, X_comp, C_comp, ← pow_mul] using h4
  cases k with
  | zero => simpa using irreducible_X_sub_C a
  | succ k =>
    have := Fact.mk h2
    have hroot : Irreducible (X ^ 2 - C (AdjoinRoot.root (X ^ 2 - C a))) := by
      have hc : Irreducible ((X ^ 2 - C a).comp (X ^ 2)) := by
        simpa [pow_comp, X_comp, C_comp, sub_comp, ← pow_mul] using h4
      simpa using (irreducible_comp_iff.mp hc).2
    have ha : ∀ b : AdjoinRoot (X ^ 2 - C a), b ^ 2 ≠ AdjoinRoot.root (X ^ 2 - C a) :=
      (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mp hroot
    have hnegroot : (X ^ 2 - C a).eval₂ (AdjoinRoot.of (X ^ 2 - C a))
        (-AdjoinRoot.root (X ^ 2 - C a)) = 0 := by
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, neg_sq]
      rw [root_X_pow_sub_C_pow, sub_self]
    let σ := AdjoinRoot.lift (AdjoinRoot.of (X ^ 2 - C a))
      (-AdjoinRoot.root (X ^ 2 - C a)) hnegroot
    have hna : ∀ b : AdjoinRoot (X ^ 2 - C a), b ^ 2 ≠ -AdjoinRoot.root (X ^ 2 - C a) := by
      intro b hb
      apply ha (σ b)
      simpa only [σ, map_pow, map_neg, AdjoinRoot.lift_root, neg_neg] using congrArg σ hb
    rw [pow_succ]
    exact irreducible_X_pow_mul_sub_C h2 (two_pow_irreducible_of_signs _ _ ha hna k)

private theorem binomial_irreducible (K : Type*) [Field K] (a : K) (n : ℕ)
    (hn : n ≠ 0)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n → Irreducible (X ^ p - C a))
    (h4 : 4 ∣ n → Irreducible (X ^ 4 - C a)) :
    Irreducible (X ^ n - C a) := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have htwo : Irreducible (X ^ (2 ^ k) - C a) := by
    cases k with
    | zero => simpa using irreducible_X_sub_C a
    | succ k =>
      have h2 : Irreducible (X ^ 2 - C a) := hp 2 Nat.prime_two (by
        rw [pow_succ]
        exact dvd_mul_of_dvd_left (dvd_mul_left 2 (2 ^ k)) m)
      cases k with
      | zero => simpa using h2
      | succ k =>
        apply two_pow_irreducible K a (k + 1 + 1)
        apply h4
        have hd : 4 ∣ 2 ^ (k + 1 + 1) := by
          have hd := pow_dvd_pow 2 (by omega : 2 ≤ k + 1 + 1)
          simpa using hd
        exact dvd_mul_of_dvd_left hd m
  have := Fact.mk htwo
  rw [mul_comm]
  apply irreducible_X_pow_mul_sub_C htwo
  apply irreducible_X_pow_sub_C_of_odd hm
  intro p hprime hpm b hb
  have hab := (irreducible_X_pow_sub_C_iff_of_prime hprime).mp
    (hp p hprime (dvd_mul_of_dvd_right hpm (2 ^ k)))
  have hnorm := congrArg (Algebra.norm K) hb
  rw [map_pow, norm_root_X_pow_sub_C (pow_ne_zero k (by decide))] at hnorm
  rcases Nat.even_or_odd (2 ^ k) with he | ho
  · apply hab (-Algebra.norm K b)
    rw [(hprime.odd_of_ne_two (by
      intro h
      subst p
      exact hm.not_two_dvd_nat hpm)).neg_pow, hnorm, he.neg_one_pow,
      one_mul, neg_neg]
  · apply hab (Algebra.norm K b)
    simpa only [ho.neg_one_pow, neg_one_mul, neg_neg] using hnorm

private theorem irreducible_comp_pow_of_dvd (R : Type*) [CommRing R] [IsDomain R]
    (f : R[X]) (d n : ℕ) (hn : n ≠ 0) (hd : d ∣ n)
    (hi : Irreducible (f.comp (X ^ n))) : Irreducible (f.comp (X ^ d)) := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := by
    intro hk
    simp only [hk, mul_zero, ne_eq, not_true_eq_false] at hn
  apply of_irreducible_expand hk
  simpa only [expand_eq_comp_X_pow, comp_assoc, pow_comp, X_comp, ← pow_mul,
    Nat.mul_comm k d] using hi

private theorem primitive_comp_pow (f : ℤ[X]) (n : ℕ) (hn : n ≠ 0)
    (hf : f.IsPrimitive) : (f.comp (X ^ n)).IsPrimitive := by
  intro c hc
  apply hf c
  rw [C_dvd_iff_dvd_coeff] at hc ⊢
  intro i
  simpa only [← expand_eq_comp_X_pow, coeff_expand_mul (Nat.pos_of_ne_zero hn)] using
    hc (i * n)

private theorem comp_pow_iff_binomial (f : ℤ[X]) (hf : f.IsPrimitive)
    (hq : Irreducible (f.map (Int.castRingHom ℚ))) (n : ℕ) (hn : n ≠ 0) :
    Irreducible (f.comp (X ^ n)) ↔
      Irreducible ((X : (AdjoinRoot (f.map (Int.castRingHom ℚ)))[X]) ^ n -
        C (AdjoinRoot.root (f.map (Int.castRingHom ℚ)))) := by
  rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast (primitive_comp_pow f n hn hf),
    map_comp, Polynomial.map_pow, map_X, irreducible_comp_iff]
  simp only [hq, true_and, Polynomial.map_pow, map_X]

namespace MathlibExt.Algebra.PalindromicZeroOneWanted

/-- **Capelli's theorem for $f(x^r)$.** Let $f \in \mathbb{Z}[x]$ and let $r \ge 2$ be an
integer. Then $f(x^r)$ is reducible if and only if
either $f(x^p)$ is reducible for some prime $p$ dividing $r$, or $4$ divides $r$ and
$f(x^4)$ is reducible. Here reducible means not irreducible in $\mathbb{Z}[x]$.

Source: Pradipto Banerjee and Amit Kundu, "On an
Irreducibility Question Concerning Palindromic
Non-cyclotomic 0,1-Polynomials", Theorem 1.2 (Capelli;
the root-theoretic equivalents stated there are
omitted). -/
public theorem not_irreducible_comp_pow_iff (f : ℤ[X]) (r : ℕ) (hr : 2 ≤ r) :
    ¬ Irreducible (f.comp (X ^ r)) ↔
      (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ ¬ Irreducible (f.comp (X ^ p))) ∨
        (4 ∣ r ∧ ¬ Irreducible (f.comp (X ^ 4))) := by
  classical
  have hr0 : r ≠ 0 := by omega
  by_cases hirr : Irreducible f
  swap
  · have hnot (n : ℕ) (hn : n ≠ 0) : ¬ Irreducible (f.comp (X ^ n)) := fun hi =>
      hirr (of_irreducible_expand hn (by rwa [expand_eq_comp_X_pow]))
    have hp := Nat.minFac_prime (show r ≠ 1 by omega)
    exact iff_of_true (hnot r hr0) (Or.inl ⟨r.minFac, hp, r.minFac_dvd, hnot _ hp.ne_zero⟩)
  constructor
  · intro hred
    by_contra hnone
    have hprime : ∀ p : ℕ, p.Prime → p ∣ r → Irreducible (f.comp (X ^ p)) := by
      intro p hp hpd
      by_contra h
      exact hnone (Or.inl ⟨p, hp, hpd, h⟩)
    have hfour : 4 ∣ r → Irreducible (f.comp (X ^ 4)) := by
      intro hd
      by_contra h
      exact hnone (Or.inr ⟨hd, h⟩)
    by_cases hdeg : f.natDegree = 0
    · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hdeg
      exact hred (by simpa only [C_comp] using hirr)
    · have hf := hirr.isPrimitive hdeg
      have hq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf).mp hirr
      have := Fact.mk hq
      apply hred
      apply (comp_pow_iff_binomial f hf hq r hr0).mpr
      apply binomial_irreducible _ _ r hr0
      · intro p hp hpd
        exact (comp_pow_iff_binomial f hf hq p hp.ne_zero).mp (hprime p hp hpd)
      · intro hd
        exact (comp_pow_iff_binomial f hf hq 4 (by decide)).mp (hfour hd)
  · rintro (⟨p, hp, hpd, hred⟩ | ⟨hd, hred⟩) hi
    · exact hred (irreducible_comp_pow_of_dvd ℤ f p r hr0 hpd hi)
    · exact hred (irreducible_comp_pow_of_dvd ℤ f 4 r hr0 hd hi)

end MathlibExt.Algebra.PalindromicZeroOneWanted
