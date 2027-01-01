/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ShortestPathWeightedContraction
import CSLibExt.MachineLearning.StochasticApproximation.Contraction

/-!
# Tests for stochastic shortest paths with a weighted contraction

* The properness of every policy of a discounted problem viewed as a stochastic shortest path
  problem (`proper_toSSP`) follows from the second criterion with `ξ = 1` and `β = γ`.
* Two states, one action: from state `0` stay with probability `1/2` or move to state `1` with
  probability `1/4`; from state `1` stay with probability `1/2`. The largest expected numbers of
  steps are `J = (3, 2)`, they solve `J = 1 + P J`, and with `ξ = J` and `β = 2/3` the Bellman
  operator is a `2/3`-contraction in the weighted norm for every reward. The contraction toward the
  fixed point is the hypothesis of the asynchronous convergence theorems.
* One state and two actions, one of which never terminates: that policy is not proper, and no `ξ`
  satisfies `P ξ ≤ ξ - 1`.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision
open Cslib.MachineLearning.StochasticApproximation
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

namespace CSLibExtTest.Algorithms.Lean.MDP.ShortestPathWeightedContraction

/-! ### Discounted problems -/

/-- Every policy of a discounted problem is proper in its stochastic shortest path form: the
second criterion holds with `ξ = 1` and `β = γ`. -/
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : S → A) :
    (M.toSSP γ).Proper μ := by
  refine (forall_proper_iff (MDP.toSSP_substochastic hM hγ0 hγ1.le)).2.1.2
    ⟨fun _ ↦ 1, γ, fun _ ↦ one_pos, hγ1, fun s a ↦ ?_⟩ μ
  simp [MDP.toSSP, ← mul_sum, hM.2 s a]

/-! ### Two states -/

/-- The transitions of the two-state example; the reward is arbitrary. -/
noncomputable def M₂ (r : Fin 2 → Unit → ℝ) : MDP (Fin 2) Unit ℝ :=
  ⟨r, fun s _ y ↦ ![![1 / 2, 1 / 4], ![0, 1 / 2]] s y⟩

theorem M₂_substochastic (r : Fin 2 → Unit → ℝ) : (M₂ r).Substochastic := by
  refine ⟨fun s a y ↦ ?_, fun s a ↦ ?_⟩ <;> fin_cases s <;> try fin_cases y
  all_goals norm_num [M₂, Fin.sum_univ_two]

/-- With `ξ = (3, 2)` and `β = 2/3`, `∑ y, p s y ξ y ≤ β ξ s`. -/
theorem M₂_weights (r : Fin 2 → Unit → ℝ) (s : Fin 2) (a : Unit) :
    ∑ y, (M₂ r).prob s a y * ![3, 2] y ≤ 2 / 3 * ![3, 2] s := by
  fin_cases s <;> simp [M₂, Fin.sum_univ_two] <;> norm_num

/-- The expected numbers of steps `J = (3, 2)` solve `J = 1 + P J`. -/
example (r : Fin 2 → Unit → ℝ) (s : Fin 2) :
    (![3, 2] : Fin 2 → ℝ) s =
      1 + univ.sup' univ_nonempty fun a ↦ ∑ y, (M₂ r).prob s a y * ![3, 2] y := by
  fin_cases s <;> simp [M₂, Fin.sum_univ_two] <;> norm_num

/-- Every policy of the two-state example is proper. -/
example (r : Fin 2 → Unit → ℝ) (μ : Fin 2 → Unit) : (M₂ r).Proper μ :=
  (forall_proper_iff (M₂_substochastic r)).2.1.2
    ⟨![3, 2], 2 / 3, fun s ↦ by fin_cases s <;> simp, by norm_num, M₂_weights r⟩ μ

/-- For every reward, the Bellman operator is a `2/3`-contraction in the weighted norm with
weights `(3, 2)`, and it has a fixed point toward which it contracts, in the form of the
hypothesis of the asynchronous convergence theorems. -/
example (r : Fin 2 → Unit → ℝ) :
    (∀ u v, weightedMaxNorm ![3, 2] (bellman (M₂ r) 1 u - bellman (M₂ r) 1 v) ≤
      2 / 3 * weightedMaxNorm ![3, 2] (u - v)) ∧
    ∃ V, bellman (M₂ r) 1 V = V ∧ ∀ y, weightedMaxNorm ![3, 2] (bellman (M₂ r) 1 y - V) ≤
      2 / 3 * weightedMaxNorm ![3, 2] (y - V) := by
  have hξ : ∀ s : Fin 2, (0 : ℝ) < ![3, 2] s := fun s ↦ by fin_cases s <;> simp
  obtain ⟨h1, -, h3⟩ := weightedMaxNorm_bellman_sub_le (M₂_substochastic r).1 hξ (M₂_weights r)
  obtain ⟨V, hV, -, -⟩ := h3 (by norm_num)
  refine ⟨h1, V, hV, fun y ↦ ?_⟩
  simpa only [hV] using h1 y V

/-! ### One policy that never terminates -/

/-- One state; the action `true` stays forever, the action `false` terminates. -/
def M₁ : MDP (Fin 1) Bool ℝ := ⟨fun _ _ ↦ 0, fun _ a _ ↦ if a then 1 else 0⟩

theorem M₁_substochastic : M₁.Substochastic :=
  ⟨fun _ a _ ↦ by cases a <;> simp [M₁], fun _ a ↦ by cases a <;> simp [M₁]⟩

/-- The policy that always stays is not proper. -/
theorem not_proper_stay : ¬ M₁.Proper fun _ ↦ true := by
  intro h
  have h0 := h 0
  simp [transitionMatrix, M₁] at h0

/-- Hence no `ξ` satisfies `P ξ ≤ ξ - 1`, by the first criterion. -/
example : ¬ ∃ ξ : Fin 1 → ℝ, ∀ s a, ∑ y, M₁.prob s a y * ξ y ≤ ξ s - 1 := fun h ↦
  not_proper_stay ((forall_proper_iff M₁_substochastic).1.2 h _)

end CSLibExtTest.Algorithms.Lean.MDP.ShortestPathWeightedContraction
