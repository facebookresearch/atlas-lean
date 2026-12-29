/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityChristolCriterion
import Mathlib.Tactic

/-!
# Tests for Christol's criterion

Both directions of `christol_criterion` on small parameter sets:

* `1 / n!` (`α = ∅`, `β = {1}`) is not `N`-integral;
* `n!` (`α = {1}`, `β = ∅`) is `N`-integral;
* `(1/2)_n / n! = binom(2n, n) / 4^n` is `N`-integral;
* `n! / (1/2)_n = 4^n / binom(2n, n)` is not `N`-integral.
-/

namespace MathlibExtTest.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityChristolCriterion

open MetaMathlibExt.HypergeometricNIntegrality
open MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityWanted

private lemma admissible_empty : AdmissibleParams (0 : Multiset ℚ) := by
  intro t ht
  simp at ht

private lemma admissible_one : AdmissibleParams ({1} : Multiset ℚ) := by
  intro t ht k
  rw [Multiset.mem_singleton] at ht
  subst ht
  have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  intro h
  linarith

private lemma admissible_half : AdmissibleParams ({1 / 2} : Multiset ℚ) := by
  intro t ht k
  rw [Multiset.mem_singleton] at ht
  subst ht
  have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  intro h
  linarith

private lemma modFract_one : modFract (1 : ℝ) = 1 :=
  modFract_eq_one_iff.mpr ⟨1, by simp⟩

private lemma modFract_half : modFract ((1 : ℝ) / 2) = 1 / 2 := by
  have h : Int.fract ((1 : ℝ) / 2) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  unfold modFract
  rw [h]
  norm_num

private lemma paramDenLcm_half_one : paramDenLcm {1 / 2} {1} = 2 := by
  simp [paramDenLcm]

private lemma paramDenLcm_one_half : paramDenLcm {1} {1 / 2} = 2 := by
  simp [paramDenLcm]

/-- The `⇒` direction: `∑ zⁿ / n!` is not `N`-integral, since `ξ(1, 1) = -1`. -/
example : ¬ NIntegral (0 : Multiset ℚ) {1} := by
  intro h
  have hd : paramDenLcm (0 : Multiset ℚ) {1} = 1 := by
    unfold paramDenLcm
    rfl
  have := (christol_criterion 0 {1} admissible_empty admissible_one).mp h 1
    (by rw [hd]; simp) (by rw [hd]; exact Nat.coprime_one_left 1) 1
  simp [christolXi, christolLE_refl] at this

/-- The `⇐` direction: `∑ n! zⁿ` is `N`-integral (`ξ` counts only `α`). -/
example : NIntegral ({1} : Multiset ℚ) 0 := by
  refine (christol_criterion {1} 0 admissible_one admissible_empty).mpr ?_
  intro a _ _ x
  simp [christolXi]

/-- The `⇐` direction on a non-trivial pair: `(1/2)ₙ / n! = binom(2n, n) / 4ⁿ`. -/
example : NIntegral ({1 / 2} : Multiset ℚ) {1} := by
  refine (christol_criterion {1 / 2} {1} admissible_half admissible_one).mpr ?_
  rw [paramDenLcm_half_one]
  intro a ha hcop x
  obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
  obtain rfl : a = 1 := by
    interval_cases a
    · rfl
    · norm_num at hcop
  unfold christolXi
  rw [Multiset.filter_singleton, Multiset.filter_singleton]
  have himp : ChristolLE (((1 : ℕ) : ℝ) * ((1 : ℚ) : ℝ)) x →
      ChristolLE (((1 : ℕ) : ℝ) * ((1 / 2 : ℚ) : ℝ)) x := by
    intro h1
    unfold ChristolLE at h1 ⊢
    push_cast at h1 ⊢
    rw [one_mul, modFract_one] at h1
    rw [one_mul, modFract_half]
    rcases h1 with h1 | ⟨h1, -⟩
    · exact absurd (modFract_mem_Ioc x).2 (not_le.mpr h1)
    · left
      rw [← h1]
      norm_num
  split_ifs with h2 h1 h1
  · simp
  · simp
  · exact absurd (himp h1) h2
  · simp

/-- The `⇒` direction on a non-trivial pair: `n! / (1/2)ₙ = 4ⁿ / binom(2n, n)` is not
`N`-integral, since `ξ(1, 1/2) = -1`. -/
example : ¬ NIntegral ({1} : Multiset ℚ) {1 / 2} := by
  intro h
  have := (christol_criterion {1} {1 / 2} admissible_one admissible_half).mp h 1
    (by rw [paramDenLcm_one_half]; simp) (by rw [paramDenLcm_one_half]; norm_num) (1 / 2)
  have h1 : ¬ ChristolLE (((1 : ℕ) : ℝ) * ((1 : ℚ) : ℝ)) (1 / 2) := by
    unfold ChristolLE
    push_cast
    rw [one_mul, modFract_one, modFract_half]
    norm_num
  have h2 : ChristolLE (((1 : ℕ) : ℝ) * ((1 / 2 : ℚ) : ℝ)) (1 / 2) := by
    push_cast
    rw [one_mul]
    exact christolLE_refl _
  unfold christolXi at this
  rw [Multiset.filter_singleton, Multiset.filter_singleton, ite_eq_right h1, ite_eq_left h2] at this
  simp at this

end MathlibExtTest.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityChristolCriterion
