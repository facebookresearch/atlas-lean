/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import MathlibExt.NumberTheory.ArithmeticBilliardsRotatedRectangle
public import MathlibExt.NumberTheory.GobelBSequence
public import MathlibExt.NumberTheory.GobelHalfPrimeResidueWalk
public import MathlibExt.NumberTheory.OddMultiplePrimeHalfSets
public import MathlibExt.NumberTheory.GobelSequenceComplete
public import MathlibExt.NumberTheory.GobelNonIntegralityDiagonalIsZigzagBelowGobelResidueWalkOfOdd
public import MathlibExt.NumberTheory.GobelNonIntegralityExistsUniqueGobelASequence
public import MathlibExt.NumberTheory.GobelThreeModFourLocalization
public import MathlibExt.NumberTheory.GobelNonIntegralityGobelResidueWalkEvenChainOfOneModFour

/-!
# Failure of multiplicativity in the Göbel sign sequence

For primes `p ≥ 13` with `p % 4 = 1` and even parameters `2 ≤ l ≤ p - 3`,
`MetaMathlibExt.gobelASequence_not_multiplicative_at_even_index` proves that a Göbel sign
sequence has a positive index `m` with `2 * m ≤ p - 3` and `a (2 * m) ≠ a 2 * a m`.
The proof combines the sequence's reflection and periodicity identities.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The sequence $a_{p,l}$ is not multiplicative at an even index.** Let $p \ge 13$ be a prime
with $p \equiv 1 \pmod 4$, let $l$ be an even natural number with $2 \le l \le p - 3$, and let
$a : \mathbb{N} \to \mathbb{Z}$ satisfy the defining conditions of $a_{p,l}$. Then there is a
positive integer $m$ with $2m \le p - 3$ such that $a(2m) \ne a(2)\,a(m)$.

Source: Yuh Kobayashi and Shin-ichiro Seki, *A Note on
Non-Integrality of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 29 (2026), Article
26.3.8, Theorem 25. -/
public theorem gobelASequence_not_multiplicative_at_even_index
    (p l : ℕ) (hp : p.Prime) (hp13 : 13 ≤ p) (hmod : p % 4 = 1)
    (hleven : Even l) (hl2 : 2 ≤ l) (hlp : l ≤ p - 3)
    (a : ℕ → ℤ) (ha : IsGobelASequence p l a) :
    ∃ m, 0 < m ∧ 2 * m ≤ p - 3 ∧ a (2 * m) ≠ a 2 * a m := by
  by_contra! hmul
  obtain ⟨k, hk⟩ := hleven
  have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (by omega)
  have ha2 : a 2 = 1 ∨ a 2 = -1 := ha.1 2 (by omega) (by omega)
  by_cases hl : l = 2
  · have hneg := ha.2.2.2.2.1 1 (by omega) (by omega)
    have htwo : a 2 = -1 := by
      simpa [hl, ha.2.2.1] using congrArg Neg.neg hneg.symm
    have hper := ha.2.2.2.2.2 3 (by omega) (by omega)
    have hm := hmul 3 (by omega) (by omega)
    have hsign : a 3 = 1 ∨ a 3 = -1 := ha.1 3 (by omega) (by omega)
    simp only [hl, htwo] at hper hm
    rcases hsign with hs | hs <;> simp [hs] at hper hm <;> omega
  have hl4 : 4 ≤ l := by omega
  let t := (p - l - 1) / 2
  have ht : 2 * t + l + 1 = p := by dsimp [t]; omega
  by_cases ht1 : t = 1
  · have hleq : l = p - 3 := by omega
    have hone := ha.2.2.2.2.1 1 (by omega) (by omega)
    have hthree := ha.2.2.2.1 3 (by omega) (by omega)
    have htwo := ha.2.2.2.2.1 2 (by omega) (by omega)
    have hfour := ha.2.2.2.2.1 4 (by omega) (by omega)
    have hsymfour := ha.2.2.2.1 4 (by omega) (by omega)
    have hsymsix := ha.2.2.2.1 6 (by omega) (by omega)
    have hm2 := hmul 2 (by omega) (by omega)
    have hm3 := hmul 3 (by omega) (by omega)
    have hs3 : a 3 = -1 := by
      have heq : p - 3 = l := by omega
      have heq' : l + 1 - 1 = l := by omega
      rw [heq] at hthree
      rw [heq'] at hone
      rw [ha.2.2.1] at hone
      omega
    have hs4 : a 4 = -a 2 := by
      have heq : p - 4 = l + 1 - 2 := by omega
      rw [heq] at hsymfour
      omega
    have hs6 : a 6 = -a 4 := by
      have heq : p - 6 = l + 1 - 4 := by omega
      rw [heq] at hsymsix
      omega
    have hsquare : a 2 * a 2 = 1 := by rcases ha2 with hs | hs <;> simp [hs]
    have htwoneg : a 2 = -1 := by rw [show 2 * 2 = 4 by omega] at hm2; omega
    rw [show 2 * 3 = 6 by omega, hs3, htwoneg] at hm3
    norm_num at hm3
    omega
  have ht2 : 2 ≤ t := by omega
  have hplus : a (t + 1) = a (t - 1) := by
    have hreflect := ha.2.2.2.1 (t + 1) (by omega) (by omega)
    have hperiod := ha.2.2.2.2.2 (t - 1) (by omega) (by omega)
    have heq : p - (t + 1) = l + 1 + (t - 1) := by omega
    rw [heq] at hreflect
    exact hreflect.trans hperiod.symm
  have hminus : a (2 * (t - 1)) = a 2 := by
    have hperiod := ha.2.2.2.2.2 (2 * (t - 1)) (by omega) (by omega)
    have hreflect := ha.2.2.2.1 2 (by omega) (by omega)
    have heq : l + 1 + 2 * (t - 1) = p - 2 := by omega
    rw [heq] at hperiod
    exact hperiod.trans hreflect.symm
  have hreflection : a (2 * (t + 1)) = a (l + 1 - 2) := by
    have heq : p - 2 * (t + 1) = l + 1 - 2 := by omega
    have heq' : p - (l + 1 - 2) = 2 * (t + 1) := by omega
    by_cases hsmall : 2 * (t + 1) ≤ (p - 1) / 2
    · have h := ha.2.2.2.1 (2 * (t + 1)) (by omega) hsmall
      rwa [heq] at h
    · have h := ha.2.2.2.1 (l + 1 - 2) (by omega) (by omega)
      rw [heq'] at h
      exact h.symm
  have hplusneg : a (2 * (t + 1)) = -a 2 := by
    have h := ha.2.2.2.2.1 2 (by omega) (by omega)
    omega
  have hmulminus := hmul (t - 1) (by omega) (by omega)
  have hmulplus := hmul (t + 1) (by omega) (by omega)
  rw [hplus] at hmulplus
  rw [hminus] at hmulminus
  rw [hplusneg] at hmulplus
  have hcontr : a 2 = -a 2 := hmulminus.trans hmulplus.symm
  rcases ha2 with hs | hs <;> rw [hs] at hcontr <;> omega

end

end MetaMathlibExt
