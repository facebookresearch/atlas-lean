/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroupTrace
public import MathlibExt.NumberTheory.GeneralizedMarkovCharacteristic
public import MathlibExt.NumberTheory.GeneralizedMarkovCongruence
public import MathlibExt.NumberTheory.GeneralizedMarkovDiscriminant
public import MathlibExt.NumberTheory.GeneralizedMarkovModuloFour
public import MathlibExt.NumberTheory.GeneralizedMarkovEquation
public import MathlibExt.NumberTheory.GeneralizedMarkovEvenParameter
public import MathlibExt.NumberTheory.GeneralizedMarkovTwoSquares
public import MathlibExt.NumberTheory.GeneralizedMarkovVietaEq
public import MathlibExt.NumberTheory.GeneralizedSecondMarkovVieta
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMulEMul
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessPairwiseCoprime
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessStep
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessVieta
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessParent
public import MathlibExt.NumberTheory.GeneralizedMarkovPrimePowerDiscriminant
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOfCongruenceCountLeTwo
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMarkovHasUniqueMaxTripleOddPrimePow
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMarkovHasUniqueMaxTripleOfCongruenceCountLeTwo
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnLabelInjectiveIndexStrictMono
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnTreeNegSndEq
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnTripleReachable
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOddPrimePow
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessCardMaxGenMarkovTriplesLe
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleIffExistsUniqueLabel
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTriplePrime

/-!
# Uniqueness for prime-power generalized Markov numbers

This module proves `MetaMathlibExt.hasUniqueMaxGenMarkovTriple_prime_pow`: for $m \ge 2$ and a
prime $p$, a $k$-generalized Markov number $b = p^m$ or $b = 2p^m$ is the maximum of a unique
$k$-generalized Markov triple up to order, provided $k = 2$, or $k \ge 4$ is even and $p^2$
divides neither $k/2 + 1$ nor $k/2 - 1$, or $k$ is odd and $p^2$ divides neither $k + 2$ nor
$k - 2$.

For $k = 2$ the triples are the squares of Markov triples, so the claim reduces to uniqueness
for Markov numbers that are prime powers. For $p = 2$ and $k \ne 2$ no such $b$ exists, since
a generalized Markov number divisible by $4$ forces $k \equiv 2 \pmod 4$. For odd $p$ and
$k \ne 2$ the conditions on $k$ show that $p$ does not divide $k^2 - 4$, and the odd
prime-power case applies.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.7.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

section Helpers

/-- Squaring a Markov triple with maximum `β` transfers uniqueness to the parameter `2`. -/
private theorem hasUniqueMax_two_sq_of_zero {β : ℕ} (h : HasUniqueMaxGenMarkovTriple 0 β) :
    HasUniqueMaxGenMarkovTriple 2 (β ^ 2) := by
  obtain ⟨a, c, ht, ha, hc, huniq⟩ := h
  refine ⟨a ^ 2, c ^ 2, genMarkovTriple_two_iff_sq.1 a β c ht, Nat.pow_le_pow_left ha 2,
    Nat.pow_le_pow_left hc 2, ?_⟩
  intro a' c' ht' ha' hc'
  obtain ⟨x, y, z, rfl, hy, rfl, hxyz⟩ := genMarkovTriple_two_iff_sq.2 a' (β ^ 2) c' ht'
  have hyβ : y = β := Nat.pow_left_injective (by decide) hy.symm
  subst hyβ
  have hx : x ≤ y := (Nat.pow_le_pow_iff_left (by decide)).1 ha'
  have hz : z ≤ y := (Nat.pow_le_pow_iff_left (by decide)).1 hc'
  rcases huniq x z hxyz hx hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- A Markov number whose square is `p ^ m` or `2 * p ^ m` is a unique maximum. -/
private theorem markov_unique_of_sq_eq {β p m : ℕ} (hβ : IsGenMarkovNumber 0 β)
    (hp : p.Prime) (hm : 2 ≤ m) (hbp : β ^ 2 = p ^ m ∨ β ^ 2 = 2 * p ^ m) :
    HasUniqueMaxGenMarkovTriple 0 β := by
  have no_four (h4 : 4 ∣ β) : False := by
    have h := mod_four_eq_two_of_four_dvd_genMarkovNumber hβ h4
    norm_num at h
  have hpm : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  rcases hbp with h | h
  · obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1
      (show β ∣ p ^ m from ⟨β, by rw [← h, sq]⟩)
    have hj : j ≠ 0 := by
      rintro rfl
      simp only [pow_zero, one_pow] at h
      omega
    by_cases hp2 : p = 2
    · subst hp2
      by_cases hj1 : j = 1
      · subst hj1
        exact hasUniqueMaxGenMarkovTriple_prime hβ Nat.prime_two (Or.inl (pow_one 2))
      · exact (no_four (pow_dvd_pow 2 (by omega : 2 ≤ j))).elim
    · exact markov_hasUniqueMaxTriple_odd_prime_pow hβ hp hp2 (by omega) (Or.inl rfl)
  · exfalso
    obtain ⟨γ, rfl⟩ : 2 ∣ β := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨p ^ m, h⟩
    have hγ : 2 * γ ^ 2 = p ^ m := by
      have h' : 2 * (2 * γ ^ 2) = 2 * p ^ m := by rw [← h]; ring
      omega
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.prime_two.dvd_of_dvd_pow ⟨γ ^ 2, hγ.symm⟩)).symm
    subst hp2
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hγ' : γ ^ 2 = 2 ^ n := by
      rw [pow_succ 2 n] at hγ
      omega
    obtain ⟨δ, rfl⟩ : 2 ∣ γ :=
      Nat.prime_two.dvd_of_dvd_pow (n := 2) (hγ' ▸ dvd_pow_self 2 (by omega))
    exact no_four ⟨δ, by ring⟩

/-- The case `k = 2`, via squares of Markov triples. -/
private theorem hasUniqueMax_two_prime_pow {b p m : ℕ} (hb : IsGenMarkovNumber 2 b)
    (hp : p.Prime) (hm : 2 ≤ m) (hbp : b = p ^ m ∨ b = 2 * p ^ m) :
    HasUniqueMaxGenMarkovTriple 2 b := by
  obtain ⟨A, C, ht⟩ := hb
  obtain ⟨a, β, c, -, rfl, -, ht0⟩ := genMarkovTriple_two_iff_sq.2 A b C ht
  exact hasUniqueMax_two_sq_of_zero (markov_unique_of_sq_eq ⟨a, c, ht0⟩ hp hm hbp)

end Helpers

/-- **Uniqueness for prime powers $p^m$ and $2p^m$ under conditions on $k$.** Let $k$ and $m$ be
natural numbers with $m \ge 2$ and let $p$ be a prime. Suppose that $k = 2$; or that $k \ge 4$ is
even and $p^2$ divides neither $k/2 + 1$ nor $k/2 - 1$; or that $k$ is odd and $p^2$ divides
neither $k + 2$ nor $k - 2$ in $\mathbb{Z}$. If $b$ is a $k$-generalized Markov number with
$b = p^m$ or $b = 2p^m$, then $b$ is the maximum of a unique $k$-generalized Markov triple up to
order.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.7. -/
public theorem hasUniqueMaxGenMarkovTriple_prime_pow {k b p m : ℕ}
    (hb : IsGenMarkovNumber k b) (hp : p.Prime) (hm : 2 ≤ m) (hbp : b = p ^ m ∨ b = 2 * p ^ m)
    (hk : k = 2 ∨ (4 ≤ k ∧ Even k ∧ ¬ p ^ 2 ∣ k / 2 + 1 ∧ ¬ p ^ 2 ∣ k / 2 - 1) ∨
      (Odd k ∧ ¬ (p : ℤ) ^ 2 ∣ (k : ℤ) + 2 ∧ ¬ (p : ℤ) ^ 2 ∣ (k : ℤ) - 2)) :
    HasUniqueMaxGenMarkovTriple k b
    := by
  rcases hk with rfl | hk
  · exact hasUniqueMax_two_prime_pow hb hp hm hbp
  by_cases hp2 : p = 2
  · subst hp2
    exfalso
    have h4 : 4 ∣ b := by
      have h4m : 4 ∣ 2 ^ m := pow_dvd_pow 2 hm
      rcases hbp with rfl | rfl
      · exact h4m
      · exact dvd_mul_of_dvd_right h4m 2
    have hk4 := mod_four_eq_two_of_four_dvd_genMarkovNumber hb h4
    rcases hk with ⟨hk4', -, hplus, hminus⟩ | ⟨⟨r, rfl⟩, -, -⟩
    · norm_num at hplus hminus
      omega
    · omega
  · exact hasUniqueMaxGenMarkovTriple_odd_prime_pow hb hp hp2 hm hbp
      (not_dvd_sq_sub_four_of_genMarkovNumber_prime_pow hp hp2 hm hb hbp hk)

end

end MetaMathlibExt
