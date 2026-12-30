/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.Algebra.Polynomial.PrimeValueConditions
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimes
public import MathlibExt.NumberTheory.JacobiSymbolDiscriminant
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.ThreePrimeDCarmichael
public import MathlibExt.NumberTheory.ThreePrimeDCarmichaelDivisibility
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryCarmichaelOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesIsSignatureCarmichaelIff
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveCarmichaelOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryFiveCarmichaelPairsOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryThirteenCarmichaelPairsOfPrimeKTuples

import MathlibExt.NumberTheory.TwoPrimeDCarmichael
import Mathlib.Tactic.Ring

/-!
# Bi-Carmichael numbers for opposite signs

The theorem `MetaMathlibExt.isDCarmichael_opposite_signs` proves that opposite global
Jacobi signs force opposite local signs, an odd number of prime factors, and exclusion of three.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma equal_sign_prime {D D' : ℤ} {n p : ℕ} (h : IsDCarmichael D n)
    (h' : IsDCarmichael D' n) (hs : jacobiSym D n ≠ jacobiSym D' n)
    (hp : p ∈ n.primeFactors) (he : jacobiSym D p = jacobiSym D' p) : p = 3 := by
  have hd := h.local_divisibility hp
  have hd' := h'.local_divisibility hp
  rw [← he] at hd'
  have hsub := dvd_sub hd hd'
  have hsign := h.sign_of_dvd dvd_rfl
  have hsign' := h'.sign_of_dvd dvd_rfl
  have hd2 : (p : ℤ) - jacobiSym D p ∣ 2 := by
    rcases hsign with ha | ha <;> rcases hsign' with hb | hb <;>
      simp only [ha, hb] at hs hsub
    · exact (hs rfl).elim
    · convert dvd_neg.mpr hsub using 1; ring
    · convert hsub using 1; ring
    · exact (hs rfl).elim
  have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) hd2
  have hpp := (Nat.prime_of_mem_primeFactors hp).two_le
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hp2 := h.2.1.ne_two_of_dvd_nat hpn
  rcases h.sign_of_dvd hpn with he | he <;> rw [he] at hle <;> omega

private lemma excludes_three {D D' : ℤ} {n : ℕ} (h : IsDCarmichael D n)
    (h' : IsDCarmichael D' n) (hs : jacobiSym D n ≠ jacobiSym D' n)
    (hsf : Squarefree n) : ¬ 3 ∣ n := by
  classical
  intro h3
  have hm3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, h3, hsf.ne_zero⟩
  have hex : ∃ p ∈ n.primeFactors, p ≠ 3 := by
    by_contra! hall
    have hf : n.primeFactors = {3} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hm3, hall⟩
    have hn := Nat.prod_primeFactors_of_squarefree hsf
    rw [hf] at hn
    simp only [Finset.prod_singleton] at hn
    exact h.2.2.2.1 (hn ▸ Nat.prime_three)
  obtain ⟨p, hp, hp3⟩ := hex
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he : jacobiSym D p ≠ jacobiSym D' p :=
    fun he => hp3 (equal_sign_prime h h' hs hp he)
  have hpmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hn3 : ¬ 3 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hpp).mp hd with he | he <;> omega
    omega
  have hd := h.local_divisibility hp
  have hd' := h'.local_divisibility hp
  have hdiv : (3 : ℤ) ∣ (n : ℤ) - jacobiSym D n ∨
      (3 : ℤ) ∣ (n : ℤ) - jacobiSym D' n := by
    have hmod : (p : ℤ) % 3 = 1 ∨ (p : ℤ) % 3 = 2 := by exact_mod_cast hpmod
    have hpn := Nat.dvd_of_mem_primeFactors hp
    rcases h.sign_of_dvd hpn with ha | ha <;> rcases h'.sign_of_dvd hpn with hb | hb <;>
      rcases hmod with hm | hm <;> simp only [ha, hb] at he hd hd' <;>
      try contradiction
    all_goals first
      | exact Or.inl (dvd_trans (by omega) hd)
      | exact Or.inr (dvd_trans (by omega) hd')
  have hn3 : (3 : ℤ) ∣ n := by exact_mod_cast h3
  rcases hdiv with hd | hd
  · have hsig : (3 : ℤ) ∣ jacobiSym D n := by
      convert dvd_sub hn3 hd using 1; ring
    rcases h.sign_of_dvd dvd_rfl with ha | ha <;> rw [ha] at hsig <;> norm_num at hsig
  · have hsig : (3 : ℤ) ∣ jacobiSym D' n := by
      convert dvd_sub hn3 hd using 1; ring
    rcases h'.sign_of_dvd dvd_rfl with ha | ha <;> rw [ha] at hsig <;> norm_num at hsig

private lemma jacobi_prime_product (D : ℤ) (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    jacobiSym D (∏ p ∈ s, p) = ∏ p ∈ s, jacobiSym D p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps, Finset.prod_insert hps,
      jacobiSym.mul_right' D (hp p (by simp)).ne_zero
        (Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q (by simp [hq])).ne_zero)),
      ih (fun q hq => hp q (by simp [hq]))]

end Helpers

/-- **Bi-Carmichael numbers for signatures of opposite signs.** Let $D$ and $D'$ be integers and
let $n$ be both a $D$-Carmichael and a $D'$-Carmichael number whose Jacobi symbols satisfy
$\left(\frac{D}{n}\right) \ne \left(\frac{D'}{n}\right)$. Then
$\left(\frac{D'}{p}\right) = -\left(\frac{D}{p}\right)$ for every prime $p \mid n$, the number of
distinct prime factors of $n$ is odd, and $3 \nmid n$.

This reads the paper's $n \in C(\sigma) \cap C(\sigma')$ as $n$ being $D$-Carmichael with
signature $\sigma$ and $D'$-Carmichael with signature $\sigma'$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 12 (`integers-2026-A102-thm-12`). -/
public theorem isDCarmichael_opposite_signs {D D' : ℤ} {n : ℕ} (h : IsDCarmichael D n)
    (h' : IsDCarmichael D' n)
    (hs : jacobiSym D n ≠ jacobiSym D' n) :
    (∀ p ∈ n.primeFactors, jacobiSym D' p = -jacobiSym D p) ∧ Odd n.primeFactors.card ∧
      ¬ 3 ∣ n
    := by
  classical
  have hsf := h.squarefree
  have hn3 := excludes_three h h' hs hsf
  have hlocal : ∀ p ∈ n.primeFactors, jacobiSym D' p = -jacobiSym D p := by
    intro p hp
    have he : jacobiSym D p ≠ jacobiSym D' p := by
      intro he
      have hp3 := equal_sign_prime h h' hs hp he
      exact hn3 (hp3 ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpn := Nat.dvd_of_mem_primeFactors hp
    rcases h.sign_of_dvd hpn with ha | ha <;> rcases h'.sign_of_dvd hpn with hb | hb <;>
      simp_all
  refine ⟨hlocal, ?_, hn3⟩
  have hj (E : ℤ) : jacobiSym E n = ∏ p ∈ n.primeFactors, jacobiSym E p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    exact jacobi_prime_product E _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hprod : jacobiSym D' n = (-1 : ℤ) ^ n.primeFactors.card * jacobiSym D n := by
    rw [hj D', hj D]
    rw [Finset.prod_congr rfl hlocal]
    exact Finset.prod_neg _
  by_contra ho
  have hev : Even n.primeFactors.card := Nat.not_odd_iff_even.mp ho
  rw [hev.neg_one_pow] at hprod
  exact hs (by simpa using hprod.symm)

end

end MetaMathlibExt
