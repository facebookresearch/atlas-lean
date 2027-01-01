/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.CorrectedAnswerBaselines
import Mathlib.Tactic

/-!
# Baselines for corrected answers: tests

* Two pairs, two equally likely first outcomes with rewards `0, 1`; the second answer has rewards
  `0, 1`, and is correct with probability `1/2` after the first outcome and `3/4` after the
  second. The policy `π = (1/2, 1/2)` and the scores `-1, 1` give `G = 1/2`, and the mean of all
  second rewards gives the mean `1/4`. The rewards have `V₀ = 1/4`, `V₁ = 15/64` and `C = 1/16`,
  so `Var A^Δ = 23/64` and, with two pairs, `Var A⁰ = 19/64`.
* The second answer repeats the first: the improvement `A^Δ` is `0`, `C = V₀ = 1/4`, and the
  condition `2C < V₀` fails.
* The second answer does not depend on the first outcome: `C = 0`, and the mean of the first
  rewards gives the smaller variance.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.CorrectedAnswerBaselinesTests

open Finset Cslib.MachineLearning.VerifiableRewards.CorrectedAnswerBaselines

-- Two equally likely outcomes.
private noncomputable def half : Fin 2 → ℝ := fun _ ↦ 1 / 2

-- The second answer is correct with probability `1/2` after `0` and `3/4` after `1`.
private noncomputable def μ₁ : Fin 2 → Fin 2 → ℝ := fun z y ↦
  if z = 0 then 1 / 2 else if y = 0 then 1 / 4 else 3 / 4

-- The rewards `0, 1`.
private def rew : Fin 2 → ℝ := fun a ↦ a

-- The scores `-1, 1`.
private def sc : Fin 2 → ℝ := fun a ↦ 2 * (a : ℝ) - 1

private theorem hμ₁ : ∀ z, ∑ y, μ₁ z y = 1 := fun z ↦ by
  fin_cases z <;> simp [μ₁, Fin.sum_univ_two]
  norm_num

/-! ### The mean of the estimate -/

example : ∑ y, half y • (rew y • sc y) = 1 / 2 := by
  simp [half, rew, sc, Fin.sum_univ_two]
  norm_num

example : ∑ ω : Fin 2 → Fin 2 × Fin 2, (∏ k, pairWeight half μ₁ (ω k)) •
    estimate half μ₁ rew sc (fun _ ω ↦ (1 / ((2 : ℕ) : ℝ)) * ∑ j, rew (ω j).2) ω = 1 / 4 := by
  rw [(sum_prod_smul_estimate (by norm_num) half (by simp [half]) μ₁ hμ₁ half
    (fun z y h ↦ by fin_cases z <;> fin_cases y <;> simp [μ₁] at h ⊢)
    rew rew sc (by simp [half, sc, Fin.sum_univ_two]; norm_num)).2.2.2]
  simp [half, rew, sc, Fin.sum_univ_two]
  norm_num

/-! ### The variances of the advantages -/

private theorem values₁ : varFirst half rew = 1 / 4 ∧ varSecond half μ₁ rew = 15 / 64 ∧
    covRewards half μ₁ rew rew = 1 / 16 := by
  simp [varFirst, varSecond, covRewards, meanFirst, meanSecond, half, μ₁, rew, Fin.sum_univ_two]
  norm_num

example : ∑ ω : Fin 2 → Fin 2 × Fin 2, (∏ k, pairWeight half μ₁ (ω k)) *
      (rew (ω 0).2 - rew (ω 0).1 - (meanSecond half μ₁ rew - meanFirst half rew)) ^ 2 = 23 / 64 ∧
    ∑ ω : Fin 2 → Fin 2 × Fin 2, (∏ k, pairWeight half μ₁ (ω k)) *
      (rew (ω 0).2 - (1 / ((2 : ℕ) : ℝ)) * ∑ j, rew (ω j).1 -
        (meanSecond half μ₁ rew - meanFirst half rew)) ^ 2 = 19 / 64 := by
  obtain ⟨-, -, h3, h4, -, -⟩ := sum_prod_mul_advantage_sq (0 : Fin 2) half
    (by simp [half]) μ₁ hμ₁ rew rew
  rw [h3, h4, values₁.1, values₁.2.1, values₁.2.2]
  norm_num

/-! ### The second answer repeats the first -/

-- The second answer is the first outcome.
private def same : Fin 2 → Fin 2 → ℝ := fun z y ↦ if y = z then 1 else 0

private theorem hsame : ∀ z, ∑ y, same z y = 1 := fun z ↦ by simp [same]

private theorem values₂ : varFirst half rew = 1 / 4 ∧ covRewards half same rew rew = 1 / 4 := by
  simp [varFirst, covRewards, meanFirst, meanSecond, half, same, rew, Fin.sum_univ_two]
  norm_num

example (N : ℕ) (i : Fin N) : ∑ ω : Fin N → Fin 2 × Fin 2, (∏ k, pairWeight half same (ω k)) *
    (rew (ω i).2 - rew (ω i).1 - (meanSecond half same rew - meanFirst half rew)) ^ 2 =
      varSecond half same rew + varFirst half rew - 2 * covRewards half same rew rew ∧
    ¬ 2 * covRewards half same rew rew < varFirst half rew := by
  refine ⟨(sum_prod_mul_advantage_sq i half (by simp [half]) same hsame rew rew).2.2.1, ?_⟩
  rw [values₂.1, values₂.2]
  norm_num

/-! ### The second answer does not depend on the first outcome -/

private theorem values₃ : covRewards half (fun _ ↦ half) rew rew = 0 := by
  simp [covRewards, meanFirst, meanSecond, half, rew, Fin.sum_univ_two]
  norm_num

example (N : ℕ) (i : Fin N) (hN : 2 ≤ N) :
    varSecond half (fun _ ↦ half) rew + varFirst half rew / N -
        2 * covRewards half (fun _ ↦ half) rew rew / N <
      varSecond half (fun _ ↦ half) rew + varFirst half rew -
        2 * covRewards half (fun _ ↦ half) rew rew := by
  rw [((sum_prod_mul_advantage_sq i half (by simp [half]) (fun _ ↦ half)
    (fun _ ↦ by simp [half]) rew rew).2.2.2.2.2 hN), values₃, values₁.1]
  norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.CorrectedAnswerBaselinesTests
