/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.RandomTermination
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for discounting as a random end

* Constant rewards with `γ = 1/2`: `D = 2` and `G = 2`, and `E S_T² = D² + G = 6`.
* The rewards `(1, 0, 0, …)` with `γ = 1/2`: `G = 0`, the equality case.
* `γ = 0`: the end is `T = 1`, and the undiscounted sum is `x_0` with mean `D = x_0`.
* Two equally likely reward sequences, `1` forever and `(1, 0, 0, …)`, with `γ = 1/2`: the means
  agree, `E D = 3/2`, and the extra variance is `E G = 1 > 0`.
-/

open Finset ProbabilityTheory MathlibExt.Probability.FiniteProbability

namespace Cslib.Algorithms.Lean.MarkovDecision.RandomTermination

-- Constant rewards with `γ = 1/2`: `D = 2` and `G = 2`.
example : discountedSum (1 / 2) (fun _ ↦ 1) = 2 ∧ endVariance (1 / 2) (fun _ ↦ 1) = 2 := by
  obtain ⟨h1, h2⟩ := constant_rewards (γ := 1 / 2) (by norm_num) (by norm_num)
  rw [h1, h2]
  norm_num

-- Constant rewards with `γ = 1/2`: the second moment of the undiscounted sum is `6`.
example : HasSum (fun n ↦ geometricTrialsPMF (1 - 1 / 2) n * partialSum (fun _ ↦ 1) n ^ 2) 6 := by
  have h := (hasSum_geometric_partialSum (γ := 1 / 2) (x := fun _ ↦ 1) (B := 1) (by norm_num)
    (by norm_num) (fun _ ↦ by norm_num)).2.1
  obtain ⟨h1, h2⟩ := constant_rewards (γ := 1 / 2) (by norm_num) (by norm_num)
  rw [h1, h2] at h
  convert h using 1
  norm_num

-- The rewards `(1, 0, 0, …)`.
private def firstOnly (t : ℕ) : ℝ := if t = 0 then 1 else 0

-- Its rewards are bounded by `1`.
private theorem firstOnly_bound (t : ℕ) : |firstOnly t| ≤ 1 := by
  unfold firstOnly; split_ifs <;> norm_num

-- The equality case: no extra variance.
private theorem firstOnly_endVariance : endVariance (1 / 2) firstOnly = 0 :=
  ((hasSum_geometric_partialSum (γ := 1 / 2) (B := 1) (by norm_num) (by norm_num)
    firstOnly_bound).2.2.2 (by norm_num)).2
    fun t ht ↦ by simp [firstOnly, Nat.one_le_iff_ne_zero.1 ht]

-- Its discounted sum is `1`.
private theorem firstOnly_discountedSum : discountedSum (1 / 2) firstOnly = 1 := by
  simp only [discountedSum, firstOnly]
  rw [tsum_eq_single 0 fun t ht ↦ by simp [ht]]
  simp

-- `γ = 0`: the end is `T = 1`, and the mean of the undiscounted sum is `x_0`.
example (x : ℕ → ℝ) (B : ℝ) (hx : ∀ t, |x t| ≤ B) :
    HasSum (fun n ↦ geometricTrialsPMF (1 - 0) n * partialSum x n) (x 0) := by
  have h := (hasSum_geometric_partialSum (γ := 0) le_rfl (by norm_num) hx).1
  have hD : discountedSum 0 x = x 0 := by
    simp only [discountedSum]
    rw [tsum_eq_single 0 fun t ht ↦ by simp [ht]]
    simp
  rwa [hD] at h

-- Two equally likely reward sequences.
private noncomputable def q₂ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private def x₂ : Fin 2 → ℕ → ℝ := ![fun _ ↦ 1, firstOnly]

-- The rewards of both outcomes are bounded by `1`.
private theorem hx₂ : ∀ ω, 0 < q₂ ω → ∃ B, ∀ t, |x₂ ω t| ≤ B := fun ω _ ↦ by
  refine ⟨1, fun t ↦ ?_⟩
  fin_cases ω
  · simp [x₂]
  · exact firstOnly_bound t

-- The means agree, `E D = 3/2`, and the extra variance is `E G = 1`.
example : expectation q₂ (fun ω ↦ ∑' n, geometricTrialsPMF (1 - 1 / 2) n * partialSum (x₂ ω) n) =
      3 / 2 ∧ expectation q₂ (fun ω ↦ endVariance (1 / 2) (x₂ ω)) = 1 := by
  have h := expectation_endSum (fun ω ↦ by fin_cases ω <;> norm_num [q₂])
    (by norm_num [q₂, Fin.sum_univ_two]) (γ := 1 / 2) (by norm_num) (by norm_num) hx₂
  obtain ⟨c1, c2⟩ := constant_rewards (γ := 1 / 2) (by norm_num) (by norm_num)
  have e0 : x₂ 0 = fun _ ↦ 1 := rfl
  have e1 : x₂ 1 = firstOnly := rfl
  refine ⟨?_, ?_⟩
  · rw [h.1]
    simp only [expectation, Fin.sum_univ_two, e0, e1, c1, firstOnly_discountedSum, q₂]
    norm_num
  · simp only [expectation, Fin.sum_univ_two, e0, e1, c2, firstOnly_endVariance, q₂]
    norm_num

end Cslib.Algorithms.Lean.MarkovDecision.RandomTermination
