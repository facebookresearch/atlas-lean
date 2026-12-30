/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.MeanVarianceLowerBound

/-!
# Tests for the lower bound on mean-variance bandits

* For `ρ = 0` the law of arm `0` can be taken with mass `27/43` at `43/48` and `16/43` at `0`: its
  mean is `9/16` and its variance `3/16`.
* The theorem in the form of the open question: for every `ρ ≥ 0`, every `n ≥ 1` and every
  policy, some two-armed bandit with laws on `[0, 1]` has expected pseudo-regret at least
  `3 n^{-1/3} / (4096 (1 + ρ)²)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval

namespace CSLibExtTest.MachineLearning.Bandit.MeanVarianceLowerBound

open Cslib.MachineLearning.Bandit

/-- The law of arm `0` for `ρ = 0`: mass `27/43` at `43/48` and `16/43` at `0`, with mean `9/16`
and variance `3/16`, the mean-variance `3/16` of a Bernoulli law of mean `3/4`. -/
example : ∫ x, x ∂bernoulliMeasure (43 / 48 : ℝ) 0 ⟨27 / 43, by norm_num, by norm_num⟩ = 9 / 16 ∧
    ∫ x, (x - 9 / 16) ^ 2 ∂bernoulliMeasure (43 / 48 : ℝ) 0 ⟨27 / 43, by norm_num, by norm_num⟩ =
      3 / 16 := by
  constructor <;>
  · rw [integral_bernoulliMeasure]
    norm_num

/-- The pseudo-regret of a two-armed mean-variance bandit after the history `h` of `n` rounds. -/
private noncomputable def mvRegret (ρ : ℝ) (ν : StochasticBandit 2) (n : ℕ) (h : History 2 n) : ℝ :=
  (∑ i, (pullCount i h : ℝ) *
      (((∫ x, (x - ν.mean i) ^ 2 ∂ν.law i) - ρ * ν.mean i) -
        univ.inf' univ_nonempty fun j => (∫ x, (x - ν.mean j) ^ 2 ∂ν.law j) - ρ * ν.mean j)) / n +
    2 / (n : ℝ) ^ 2 * ∑ i, ∑ j ∈ univ.erase i,
      (pullCount i h : ℝ) * pullCount j h * (ν.mean i - ν.mean j) ^ 2

-- The two-armed bandit with laws `L` and `B`.
private noncomputable def twoArms (L B : Measure ℝ) [IsProbabilityMeasure L]
    [IsProbabilityMeasure B] : StochasticBandit 2 where
  law i := if i = 0 then L else B
  isProbabilityMeasure_law i := by split_ifs <;> infer_instance

/-- The answer to the question of Sani, Lazaric and Munos: for every tolerance to risk, every
horizon and every policy, some two-armed bandit with laws on `[0, 1]` has expected pseudo-regret
at least `3 n^{-1/3} / (4096 (1 + ρ)²)`. -/
example (ρ : ℝ) (hρ : 0 ≤ ρ) {n : ℕ} (hn : 1 ≤ n) (π : Policy 2) :
    ∃ ν : StochasticBandit 2, (∀ i, ν.law i (Set.Icc 0 1)ᶜ = 0) ∧
      3 / (4096 * (1 + ρ) ^ 2) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        ∫ h, mvRegret ρ ν n h ∂canonicalLaw ν π n := by
  have H := meanVariance_regret_ge ρ hρ hn
  obtain ⟨⟨L, hLp, hLsupp, hLmean, hLvar⟩, hall⟩ := H
  set ε : ℝ := 3 / (16 * (1 + ρ)) * (n : ℝ) ^ (-(1 / 3 : ℝ)) / 4 with hε
  have hρ1 : 0 < 1 + ρ := by linarith
  have ht0 : 0 ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht1 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have hs : 3 / (16 * (1 + ρ)) ≤ 3 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 3 / 64 := by
    rw [hε]
    have : 0 ≤ 3 / (16 * (1 + ρ)) := by positivity
    nlinarith
  let qA : I := ⟨3 / 4 - ε, by linarith, by linarith⟩
  let qB : I := ⟨3 / 4 + ε, by linarith, by linarith⟩
  let νA := twoArms L (bernoulliMeasure (1 : ℝ) 0 qA)
  let νB := twoArms L (bernoulliMeasure (1 : ℝ) 0 qB)
  have hmax := hall νA νB qA qB rfl rfl rfl hLmean hLvar rfl rfl π
  have hBer : ∀ q : I, bernoulliMeasure (1 : ℝ) 0 q (Set.Icc 0 1)ᶜ = 0 := fun q => by
    classical
    rw [bernoulliMeasure_apply _ measurableSet_Icc.compl]
    have h1 : (1 : ℝ) ∉ (Set.Icc (0 : ℝ) 1)ᶜ := fun h => h ⟨zero_le_one, le_rfl⟩
    have h0 : (0 : ℝ) ∉ (Set.Icc (0 : ℝ) 1)ᶜ := fun h => h ⟨le_rfl, zero_le_one⟩
    simp [h1, h0]
  have hsupp : ∀ q : I, ∀ i, (twoArms L (bernoulliMeasure (1 : ℝ) 0 q)).law i (Set.Icc 0 1)ᶜ = 0 :=
    fun q i => by
      change (if i = 0 then L else bernoulliMeasure (1 : ℝ) 0 q) (Set.Icc 0 1)ᶜ = 0
      split_ifs
      · exact hLsupp
      · exact hBer q
  rcases le_max_iff.1 hmax with h | h
  · exact ⟨νA, hsupp qA, h⟩
  · exact ⟨νB, hsupp qB, h⟩

end CSLibExtTest.MachineLearning.Bandit.MeanVarianceLowerBound
