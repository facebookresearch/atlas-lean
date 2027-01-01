/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ImitationOnlineLearning

/-!
# Tests for imitation with online learning

* The class made of the expert alone: every disagreement with the expert is `0`, so imitation with
  Hedge has a policy within `u / (1 - γ) · η / 8` of the expert after any number of rounds
  (`log 1 = 0`).
* The compounding example with `γ = ε = 1/2`: the disagreement on the expert's states is `1/2`
  and the loss is `2/3`, at least `γ ε / (2 (1 - γ)²) = 1/2`.
* In the compounding example the action values of the expert differ by at most `γ`, so the cost
  of imitation with `u = γ` bounds the loss of the policy by `γ / (1 - γ)` times its disagreement
  on its own states.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ImitationTests

open Finset
open Cslib.Algorithms.Lean.MarkovDecision.Imitation
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy stochValue stochQValue)

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]

-- The class made of the expert alone: the losses are `0` and the bound is `u / (1 - γ) · η / 8`.
example (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πE : StochasticPolicy S A) (s₀ : S) {u : ℝ}
    (hu : ∀ s a a', stochQValue hM hγ0 hγ1 πE s a - stochQValue hM hγ0 hγ1 πE s a' ≤ u)
    {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 0 < n) :
    ∃ i < n, stochValue M γ hM hγ0 hγ1 πE s₀ - stochValue M γ hM hγ0 hγ1
        (daggerPolicy hM hγ0 hγ1 πE s₀ (fun _ : Fin 1 => πE) η i) s₀ ≤ u / (1 - γ) * (η / 8) := by
  obtain ⟨i, hi, h⟩ := (value_sub_le_of_regret hM hγ0 hγ1 πE s₀ hu).2.2.1
    (fun _ : Fin 1 => πE) η n hη hn
  refine ⟨i, hi, (h 0).trans (le_of_eq ?_)⟩
  have h0 : ∀ ρ, disagreement hM hγ0 hγ1 πE s₀ ρ πE = 0 := fun ρ => by
    simp [disagreement]
  simp [h0]

-- The compounding example with `γ = ε = 1/2`: disagreement `1/2` on the expert's states, loss
-- `2/3 ≥ 1/2`.
example : ∃ (M : MDP Bool Bool ℝ) (hM : M.Stochastic) (πE π : StochasticPolicy Bool Bool),
    disagreement hM (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) πE true πE π = 1 / 2 ∧
    stochValue M (1 / 2) hM (by norm_num) (by norm_num) πE true -
      stochValue M (1 / 2) hM (by norm_num) (by norm_num) π true = 2 / 3 ∧
    1 / 2 ≤ stochValue M (1 / 2) hM (by norm_num) (by norm_num) πE true -
      stochValue M (1 / 2) hM (by norm_num) (by norm_num) π true := by
  obtain ⟨M, hM, πE, π, -, hd, hgap, hlow, -⟩ := exists_compounding_error (γ := 1 / 2) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨M, hM, πE, π, hd, ?_, ?_⟩
  · rw [hgap]
    norm_num
  · have := hlow (by norm_num)
    norm_num at this
    exact this

-- In the compounding example, the cost of imitation applies with `u = γ`.
example {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ (M : MDP Bool Bool ℝ) (hM : M.Stochastic) (πE π : StochasticPolicy Bool Bool),
      disagreement hM hγ0.le hγ1 πE true πE π = ε ∧
      stochValue M γ hM hγ0.le hγ1 πE true - stochValue M γ hM hγ0.le hγ1 π true ≤
        γ / (1 - γ) * disagreement hM hγ0.le hγ1 πE true π π := by
  obtain ⟨M, hM, πE, π, -, hd, -, -, hQ⟩ := exists_compounding_error hγ0 hγ1 hε0 hε1
  exact ⟨M, hM, πE, π, hd, (value_sub_le_of_regret hM hγ0.le hγ1 πE true hQ).1 π⟩

end Cslib.Algorithms.Lean.MarkovDecision.ImitationTests
