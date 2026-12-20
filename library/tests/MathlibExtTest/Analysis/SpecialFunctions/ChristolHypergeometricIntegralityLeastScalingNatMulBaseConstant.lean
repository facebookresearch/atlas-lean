/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityLeastScalingNatMulBaseConstant
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open MetaMathlibExt.HypergeometricNIntegrality
open MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityWanted

-- Every positive good scaling is at least `baseConstant α β`, because `K ≥ 1`.
example (α β : Multiset ℚ) (hα : AdmissibleParams α) (hβ : AdmissibleParams β)
    (hN : NIntegral α β) (C : ℚ) (hC : 0 < C) (hg : GoodScaling α β C) :
    baseConstant α β ≤ C := by
  obtain ⟨K, hK, -, hmin⟩ := least_scaling_nat_mul_baseConstant α β hα hβ hN
  have h1 : (1 : ℚ) ≤ K := by exact_mod_cast hK
  calc baseConstant α β = 1 * baseConstant α β := (one_mul _).symm
    _ ≤ K * baseConstant α β := mul_le_mul_of_nonneg_right h1 (baseConstant_pos α β).le
    _ ≤ C := hmin C hC hg

-- An `N`-integral admissible series has a least positive good scaling.
example (α β : Multiset ℚ) (hα : AdmissibleParams α) (hβ : AdmissibleParams β)
    (hN : NIntegral α β) :
    ∃ C₀ : ℚ, 0 < C₀ ∧ GoodScaling α β C₀ ∧
      ∀ C : ℚ, 0 < C → GoodScaling α β C → C₀ ≤ C := by
  obtain ⟨K, hK, hg, hmin⟩ := least_scaling_nat_mul_baseConstant α β hα hβ hN
  exact ⟨K * baseConstant α β, mul_pos (by exact_mod_cast hK) (baseConstant_pos α β), hg, hmin⟩

/-! ### The series with coefficients `(n!)²`: `α = (1, 1)`, `β = ()` -/

lemma admissible_one_one : AdmissibleParams ({1, 1} : Multiset ℚ) := by
  intro t ht k hk
  have ht1 : t = 1 := by simpa using ht
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  linarith

lemma goodScaling_one_one : GoodScaling ({1, 1} : Multiset ℚ) 0 1 := fun n =>
  ⟨(n.factorial ^ 2 : ℕ), by
    simp [pochhammerCoeff, ascPochhammer_eval_one]
    ring⟩

lemma nIntegral_one_one : NIntegral ({1, 1} : Multiset ℚ) 0 :=
  ⟨1, one_pos, goodScaling_one_one⟩

lemma exceptionalPrimes_one_one :
    exceptionalPrimes ({1, 1} : Multiset ℚ) 0 = {2, 3} := by
  ext p
  rw [mem_exceptionalPrimes]
  simp only [paramDenLcm, Multiset.insert_eq_cons, add_zero, Multiset.map_cons,
    Multiset.map_singleton, Rat.den_one, Multiset.lcm_cons, Multiset.lcm_singleton,
    normalize_eq, Multiset.card_zero, Multiset.card_cons,
    Multiset.card_singleton, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h | h⟩
    · have h1 : p ∣ 1 := by simpa using h
      exact absurd (Nat.dvd_one.mp h1 ▸ hp) Nat.not_prime_one
    · have h2 := hp.two_le
      interval_cases p <;> simp
  · rintro (rfl | rfl) <;> norm_num

lemma lambda_one_one (p : ℕ) (hp : p ≠ 1) : lambda ({1, 1} : Multiset ℚ) 0 p = 2 := by
  have hf : (({1, 1} : Multiset ℚ).filter fun t => ¬ p ∣ t.den) = {1, 1} :=
    Multiset.filter_eq_self.mpr fun t ht => by
      have ht1 : t = 1 := by simpa using ht
      simpa [ht1] using hp
  unfold lambda
  rw [hf]
  simp

lemma baseConstant_one_one : baseConstant ({1, 1} : Multiset ℚ) 0 = 1 / 12 := by
  unfold baseConstant
  rw [exceptionalPrimes_one_one, Finset.prod_insert (by decide), Finset.prod_singleton,
    lambda_one_one 2 (by norm_num), lambda_one_one 3 (by norm_num)]
  norm_num

-- For `(n!)²`, the least positive good scaling is `K / 12` for some `1 ≤ K ≤ 12`.
example : ∃ K : ℕ, 0 < K ∧ K ≤ 12 ∧ GoodScaling ({1, 1} : Multiset ℚ) 0 ((K : ℚ) / 12) ∧
    ∀ C : ℚ, 0 < C → GoodScaling ({1, 1} : Multiset ℚ) 0 C → (K : ℚ) / 12 ≤ C := by
  obtain ⟨K, hK, hg, hmin⟩ := least_scaling_nat_mul_baseConstant _ _ admissible_one_one
    (fun t ht => absurd ht (Multiset.notMem_zero t)) nIntegral_one_one
  rw [baseConstant_one_one, mul_one_div] at hg hmin
  have hle : (K : ℚ) / 12 ≤ 1 := hmin 1 one_pos goodScaling_one_one
  refine ⟨K, hK, ?_, hg, hmin⟩
  have : (K : ℚ) ≤ 12 := by linarith
  exact_mod_cast this
