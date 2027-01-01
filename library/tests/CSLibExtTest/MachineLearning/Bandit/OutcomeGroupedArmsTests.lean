/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.OutcomeGroupedArms
import Mathlib.Tactic.NormNum

/-!
# Tests for bandits whose arms are grouped by outcomes

* One good arm (`s = 1`) among `K ≥ 2`: the arms outside it are played at least
  `min (T, K) / 8` times in expectation, for some choice of the good arm.
* With `s = K` every arm is good, the arms outside the group are never played, and the bound of
  `exists_le_integral_pullCount_compl` would fail for every horizon `T ≥ 1`: a restriction on `s`
  is needed.
* Bernoulli rewards with the outcome encoded in the observation: arms of the group give `1` or
  `0` (outcome `0`), the others `3` or `2` (outcome `1`), so that each observation reveals the
  outcome and the reward. The bound on the plays outside the group still holds.
* With rewards only, `K = 4`, `s = 2` and `Δ = 1/4`, some group gives regret at least
  `min (T / 4, 8) / 200`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.Bandit

-- One good arm among `K ≥ 2`.
example {K : ℕ} [NeZero K] (hK : 2 ≤ K) (P Q : Fin K → Measure ℝ)
    [∀ a, IsProbabilityMeasure (P a)] [∀ a, IsProbabilityMeasure (Q a)] (π : Policy K) (T : ℕ) :
    ∃ A : Finset (Fin K), #A = 1 ∧ min (T : ℝ) K / 8 ≤
      ∫ h, (∑ a ∈ Aᶜ, (pullCount a h : ℝ)) ∂canonicalLaw (groupBandit P Q A) π T := by
  obtain ⟨A, hA, h, -⟩ := exists_le_integral_pullCount_compl (s := 1) le_rfl (by omega) P Q π T
  exact ⟨A, hA, by simpa using h⟩

-- With `s = K` the arms outside the group are never played, while `min (T, K / s) / 8 > 0`.
example {K : ℕ} [NeZero K] (P Q : Fin K → Measure ℝ) [∀ a, IsProbabilityMeasure (P a)]
    [∀ a, IsProbabilityMeasure (Q a)] (π : Policy K) {T : ℕ} (hT : 1 ≤ T) (A : Finset (Fin K))
    (hA : #A = K) :
    ∫ h, (∑ a ∈ Aᶜ, (pullCount a h : ℝ)) ∂canonicalLaw (groupBandit P Q A) π T = 0 ∧
      0 < min (T : ℝ) ((K : ℝ) / K) / 8 := by
  have hAu : A = univ := eq_univ_of_card A (by simpa using hA)
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  refine ⟨by simp [hAu], ?_⟩
  rw [div_self hK.ne']
  have : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have : 0 < min (T : ℝ) 1 := lt_min (by linarith) one_pos
  positivity

-- Outcomes encoded in the observations: `1` or `0` in the group, `3` or `2` outside.
example {K s : ℕ} [NeZero K] (hs : 1 ≤ s) (hsK : 2 * s ≤ K) (p₀ p₁ : unitInterval)
    (π : Policy K) (T : ℕ) :
    ∃ A : Finset (Fin K), #A = s ∧ min (T : ℝ) (K / s) / 8 ≤
      ∫ h, (∑ a ∈ Aᶜ, (pullCount a h : ℝ)) ∂canonicalLaw
        (groupBandit (fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p₁)
          (fun _ ↦ bernoulliMeasure (3 : ℝ) 2 p₀) A) π T := by
  obtain ⟨A, hA, h, -⟩ := exists_le_integral_pullCount_compl hs hsK
    (fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p₁) (fun _ ↦ bernoulliMeasure (3 : ℝ) 2 p₀) π T
  exact ⟨A, hA, h⟩

-- Rewards only, with `K = 4`, `s = 2` and `Δ = 1/4`.
example (p₀ p₁ : unitInterval) (hp₀ : (p₀ : ℝ) = 1 / 2) (hp₁ : (p₁ : ℝ) = 3 / 4)
    (π : Policy 4) (T : ℕ) :
    ∃ A : Finset (Fin 4), #A = 2 ∧ min ((T : ℝ) / 4) 8 / 200 ≤
      regret (groupBandit (fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p₁)
        (fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p₀) A) π T := by
  obtain ⟨A, hA, h⟩ := exists_le_regret_bernoulli_groupBandit (K := 4) (s := 2) (Δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) p₀ p₁ hp₀ (by rw [hp₁]; norm_num) π T
  refine ⟨A, hA, ?_⟩
  convert h using 3
  · ring
  · norm_num

end Cslib.MachineLearning.Bandit
