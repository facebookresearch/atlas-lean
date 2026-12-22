/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOfCongruenceCountLeTwo
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessPairwiseCoprime
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination

/-!
# Prime and twice-prime generalized Markov maxima

This module proves uniqueness up to exchanging endpoints when a generalized Markov number
is prime or twice a prime. Odd residues give the twice-prime congruence bound. The exceptional
maximum `k + 2` is handled using the Markov equation and pairwise coprimality.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.6.
-/

namespace MetaMathlibExt

private theorem root_mod_two {k x : ℕ} (h : 2 ∣ x ^ 2 + k * x + 1) :
    Nat.ModEq 2 x 1 := by
  change x % 2 = 1
  by_contra hn
  have hx : x % 2 = 0 := by omega
  have hh := Nat.modEq_zero_iff_dvd.mpr h
  norm_num [Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hx] at hh

private theorem congruenceCount_twice_prime {k p : ℕ} (hp : p.Prime) :
    genMarkovCongruenceCount k (2 * p) ≤ 2 := by
  classical
  by_cases hp2 : p = 2
  · subst p
    unfold genMarkovCongruenceCount
    refine (Finset.card_le_card (t := {1, 3}) ?_).trans (by decide)
    intro x hx
    obtain ⟨hxlt, hxroot⟩ := Finset.mem_filter.mp hx
    have hx2 := root_mod_two ((by decide : 2 ∣ 2 * 2).trans hxroot)
    simp only [Finset.mem_range] at hxlt
    simp only [Finset.mem_insert, Finset.mem_singleton]
    change x % 2 = 1 at hx2
    omega
  · unfold genMarkovCongruenceCount
    refine (Finset.card_le_card_of_injOn (· % p) ?_ ?_).trans
      (genMarkovCongruenceCount_prime_le_two hp k)
    · intro x hx
      obtain ⟨_, hxroot⟩ := Finset.mem_filter.mp hx
      have hmod := Nat.mod_modEq x p
      have hroot := ((hmod.pow 2).add (hmod.mul_left k)).add_right 1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos),
        Nat.modEq_zero_iff_dvd.mp (hroot.trans
          (Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left p 2).trans hxroot)))⟩
    · intro x hx y hy hxy
      obtain ⟨hxlt, hxroot⟩ := Finset.mem_filter.mp hx
      obtain ⟨hylt, hyroot⟩ := Finset.mem_filter.mp hy
      have hx2 := root_mod_two ((dvd_mul_right 2 p).trans hxroot)
      have hy2 := root_mod_two ((dvd_mul_right 2 p).trans hyroot)
      have hmod := (Nat.modEq_and_modEq_iff_modEq_mul
        (hp.odd_of_ne_two hp2).coprime_two_left).mp ⟨hx2.trans hy2.symm, hxy⟩
      exact hmod.eq_of_lt_of_lt (Finset.mem_range.mp hxlt) (Finset.mem_range.mp hylt)

private theorem root_endpoints {k b p a c : ℕ} (ht : IsGenMarkovTriple k a b c)
    (ha : a ≤ b) (hc : c ≤ b) (hp : p.Prime) (hbp : b = p ∨ b = 2 * p)
    (hb : b = k + 2) : a = 1 ∧ c = 1 := by
  have hb1 : 1 < b := by rcases hbp with h | h <;> have := hp.two_le <;> omega
  have halt : a < b := by
    by_contra hn
    have he : a = b := by omega
    have hcop := ht.pairwise_coprime.1
    rw [he, Nat.coprime_self] at hcop
    omega
  have hclt : c < b := by
    by_contra hn
    have he : c = b := by omega
    have hcop := ht.pairwise_coprime.2.1
    rw [he, Nat.coprime_self] at hcop
    omega
  have he : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 +
      k * (b * c + c * a + a * b) = (3 + 3 * (k : ℤ)) * a * b * c := by
    exact_mod_cast ht.2.2.2
  have hbZ : (b : ℤ) = k + 2 := by exact_mod_cast hb
  have hsq : (b : ℤ) ∣ ((c : ℤ) - a) ^ 2 := by
    refine ⟨(3 + 3 * (k : ℤ)) * a * c - b - k * (a + c) - a * c, ?_⟩
    linear_combination he + (a : ℤ) * c * hbZ
  have hpb : p ∣ b := by
    rcases hbp with h | h
    · rw [h]
    · rw [h]
      exact dvd_mul_left p 2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdiff : (p : ℤ) ∣ (c : ℤ) - a :=
    hpZ.dvd_of_dvd_pow ((by exact_mod_cast hpb : (p : ℤ) ∣ b).trans hsq)
  have hmod : Nat.ModEq p a c := Nat.modEq_iff_dvd.mpr hdiff
  have hac : a = c := by
    rcases hbp with rfl | rfl
    · exact hmod.eq_of_lt_of_lt halt hclt
    · by_cases hp2 : p = 2
      · subst p
        have hk : k = 2 := by omega
        subst k
        interval_cases a <;> interval_cases c <;>
          first | rfl | norm_num [IsGenMarkovTriple] at ht
      · have ha2 := (ht.pairwise_coprime.1.of_dvd_right (dvd_mul_right 2 p)).odd_of_right
        have hc2 := (ht.pairwise_coprime.2.1.symm.of_dvd_right
          (dvd_mul_right 2 p)).odd_of_right
        have hmod2 : Nat.ModEq 2 a c := (Nat.odd_iff.mp ha2).trans (Nat.odd_iff.mp hc2).symm
        exact ((Nat.modEq_and_modEq_iff_modEq_mul
          (hp.odd_of_ne_two hp2).coprime_two_left).mp ⟨hmod2, hmod⟩).eq_of_lt_of_lt
          halt hclt
  have hcop := ht.pairwise_coprime.2.2
  rw [hac, Nat.coprime_self] at hcop
  exact ⟨hac.trans hcop, hcop⟩

/-- **Generalized Markov numbers $p$ and $2p$ are unique maxima.** Let $k$ be a natural number
and $p$ a prime. If $b$ is a $k$-generalized Markov number with $b = p$ or $b = 2p$, then $b$ is
the maximum of a unique $k$-generalized Markov triple up to order.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.6. -/
public theorem hasUniqueMaxGenMarkovTriple_prime {k b p : ℕ} (hb : IsGenMarkovNumber k b)
    (hp : p.Prime) (hbp : b = p ∨ b = 2 * p) : HasUniqueMaxGenMarkovTriple k b := by
  by_cases hbroot : b = k + 2
  · refine ⟨1, 1, ⟨by decide, by omega, by decide, ?_⟩, by omega, by omega, ?_⟩
    · rw [hbroot]
      ring
    · intro a c ht ha hc
      exact Or.inl (root_endpoints ht ha hc hp hbp hbroot)
  · have hb1 : b ≠ 1 := by rcases hbp with h | h <;> have := hp.two_le <;> omega
    apply hasUniqueMaxGenMarkovTriple_of_congruenceCount_le_two hb hb1 hbroot
    rcases hbp with rfl | rfl
    · exact genMarkovCongruenceCount_prime_le_two hp k
    · exact congruenceCount_twice_prime hp

end MetaMathlibExt
