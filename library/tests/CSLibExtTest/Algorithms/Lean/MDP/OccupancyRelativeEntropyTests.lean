/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.OccupancyRelativeEntropy

/-!
# Tests for the relative entropy of discounted occupancies

* One state: both policies visit only that state, the occupancies of the states coincide, and
  the relative entropy of the pair occupancies is that of the two action laws.
* Two states, two actions, uniform transitions and a uniform start: every hypothesis of the
  bounds holds for two policies of positive weights, and for the discount $1/2$ the relative
  entropy of the state occupancies is at most the averaged relative entropy of the policies.
* The same process with rewards $1$ and $0$ for the two actions: the bound on the difference of the
  normalized values.
* The factor $\gamma / (1 - \gamma)$ is almost attained: for $\gamma = 1/2$ some process and
  policies give a relative entropy above $99/100$ times the averaged one.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.OccupancyRelativeEntropy
open Cslib.MachineLearning.Variational (kl)

namespace CSLibExtTest.Algorithms.Lean.MDP.OccupancyRelativeEntropy

/-- The process with one state and two actions. -/
def oneState : MDP Unit (Fin 2) ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

/-- The process with one state is stochastic. -/
theorem oneState_stochastic : oneState.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

/-- **One state.** With a single state, the state occupancy is the point mass, the relative
entropy of the state occupancies vanishes, and that of the pair occupancies is the relative
entropy of the two action laws. -/
theorem one_state {π πE : Unit → Fin 2 → ℝ} (hπ : IsRowStochastic π) (hπE : IsRowStochastic πE)
    (hpos : ∀ a, 0 < πE () a) :
    stateOccupancy oneState_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hπ
        (fun _ => 1) () = 1 ∧
      kl (occupancy oneState (1 / 2) oneState_stochastic (by norm_num) (by norm_num) π hπ
          (fun _ => 1))
        (occupancy oneState (1 / 2) oneState_stochastic (by norm_num) (by norm_num) πE hπE
          (fun _ => 1)) = kl (π ()) (πE ()) := by
  have hocc : ∀ {ρ : Unit → Fin 2 → ℝ} (hρ : IsRowStochastic ρ),
      stateOccupancy oneState_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hρ
        (fun _ => 1) () = 1 := fun hρ => by
    have h := sum_chainOccupancy (isRowStochastic_stateKernel oneState_stochastic hρ)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (μ := fun _ : Unit => (1 : ℝ)) (by simp)
    rw [Fintype.sum_unique] at h
    exact h
  refine ⟨hocc hπ, ?_⟩
  obtain ⟨-, h2, -, -⟩ := occupancy_kl oneState_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) hπ hπE (μ := fun _ => 1) (fun _ => zero_le_one) (by simp)
    (fun s a _ h => absurd h (hpos a).ne')
  rw [h2]
  simp only [kl, policyGap, Fintype.sum_unique]
  rw [show (default : Unit) = () from rfl, hocc hπ, hocc hπE]
  simp

/-- The process with two states, two actions and uniform transitions. -/
noncomputable def twoStates : MDP (Fin 2) (Fin 2) ℝ where
  reward _ _ := 0
  prob _ _ _ := 1 / 2

/-- The process with two states is stochastic. -/
theorem twoStates_stochastic : twoStates.Stochastic :=
  ⟨fun _ _ _ => by norm_num [twoStates], fun _ _ => by norm_num [twoStates, Fin.sum_univ_two]⟩

/-- **Two states.** For the discount $1/2$, the uniform start and two policies of positive
weights on the process with uniform transitions, the relative entropy of the state occupancies
is at most the averaged relative entropy of the policies, since $\gamma / (1 - \gamma) = 1$. -/
theorem two_states {π πE : Fin 2 → Fin 2 → ℝ} (hπ : IsRowStochastic π)
    (hπE : IsRowStochastic πE) (hpos : ∀ s a, 0 < πE s a) :
    kl (stateOccupancy twoStates_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hπ
        (fun _ => 1 / 2))
      (stateOccupancy twoStates_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hπE
        (fun _ => 1 / 2)) ≤
      policyGap twoStates_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hπ πE
        (fun _ => 1 / 2) := by
  obtain ⟨h1, -, -, -⟩ := occupancy_kl twoStates_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) hπ hπE (μ := fun _ => 1 / 2) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_two]) (fun s a _ h => absurd h (hpos s a).ne')
  norm_num at h1
  exact h1

/-- The process with two states, two actions and uniform transitions, where the first action earns
$1$ and the second $0$. -/
noncomputable def twoStatesReward : MDP (Fin 2) (Fin 2) ℝ where
  reward _ a := if a = 0 then 1 else 0
  prob _ _ _ := 1 / 2

/-- The process with two states and rewards is stochastic. -/
theorem twoStatesReward_stochastic : twoStatesReward.Stochastic :=
  ⟨fun _ _ _ => by norm_num [twoStatesReward],
    fun _ _ => by norm_num [twoStatesReward, Fin.sum_univ_two]⟩

/-- **Values.** On the process with rewards, for the discount $1/2$ and the uniform start, the
normalized values of two policies differ by at most the square root of the averaged relative
entropy, since $2(1 - \gamma) = 1$. -/
theorem two_states_values {π πE : Fin 2 → Fin 2 → ℝ} (hπ : IsRowStochastic π)
    (hπE : IsRowStochastic πE) (hpos : ∀ s a, 0 < πE s a) :
    (1 - 1 / 2) * |∑ s, 1 / 2 * stochPolicyValue twoStatesReward (1 / 2) twoStatesReward_stochastic
        (by norm_num) (by norm_num) π hπ s -
      ∑ s, 1 / 2 * stochPolicyValue twoStatesReward (1 / 2) twoStatesReward_stochastic
        (by norm_num) (by norm_num) πE hπE s| ≤
      √(policyGap twoStatesReward_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hπ πE
        (fun _ => 1 / 2)) := by
  obtain ⟨-, -, -, h4⟩ := occupancy_kl twoStatesReward_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) hπ hπE (μ := fun _ => 1 / 2) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_two]) (fun s a _ h => absurd h (hpos s a).ne')
  have h := h4 fun s a => by unfold twoStatesReward; dsimp only; split_ifs <;> norm_num
  rwa [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, div_one] at h

/-- **The factor is almost attained.** For the discount $1/2$, where
$\gamma / (1 - \gamma) = 1$, some process with two states and policies with
$\varepsilon > 0$ give a relative entropy of the state occupancies above $\frac{99}{100}
\varepsilon$. -/
theorem factor_almost_attained :
    ∃ (M : MDP (Fin 2) (Fin 2) ℝ) (hM : M.Stochastic) (π πE : Fin 2 → Fin 2 → ℝ)
      (hπ : IsRowStochastic π) (hπE : IsRowStochastic πE),
      0 < policyGap hM (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hπ πE (Pi.single 0 1) ∧
      99 / 100 * policyGap hM (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hπ πE
          (Pi.single 0 1) <
        kl (stateOccupancy hM (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hπ (Pi.single 0 1))
          (stateOccupancy hM (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hπE
            (Pi.single 0 1)) := by
  obtain ⟨M, hM, π, πE, hπ, hπE, -, h0, h1⟩ := occupancy_kl_sharp
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (c := 99 / 100) (by norm_num)
  exact ⟨M, hM, π, πE, hπ, hπE, h0, h1⟩

end CSLibExtTest.Algorithms.Lean.MDP.OccupancyRelativeEntropy
