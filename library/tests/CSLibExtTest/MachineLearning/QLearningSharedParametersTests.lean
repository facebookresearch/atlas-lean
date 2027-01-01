/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.QLearningSharedParameters
import Mathlib.Tactic

/-!
# Q-learning with shared parameters: tests

With the weights `8` for the pairs of state `0` and `1` for those of state `1`, and `c = 1/4`:

* the projected Bellman optimality equation has the solution `(u, v, θ) = (13/40, 2/5, 1/5)`;
* its greedy policy takes action `0` in both states and is worth `0`, while the estimated value
  of the start is `21/40`, larger than `c = 1/4`;
* the equation with the consistent target has the same shared parameter `1/5`.
-/

namespace CSLibExtTest.MachineLearning.QLearningSharedParametersTests

open Cslib.Algorithms.Lean.MarkovDecision Cslib.MachineLearning.QLearningSharedParameters

-- The weights `8` and `1`.
private def w : Fin 2 → ℝ := ![8, 1]

private theorem hw : ∀ s, 0 < w s := fun s ↦ by fin_cases s <;> norm_num [w]

-- The solution of the projected Bellman optimality equation.
private theorem solution :
    IsMinOn (fitError w (qBellman (exampleMDP (1 / 4)) 1 (qParam (13 / 40, 2 / 5, 1 / 5))))
      Set.univ (13 / 40, 2 / 5, 1 / 5) := by
  obtain ⟨-, ⟨p, hp, -⟩, hfix⟩ := isMinOn_fitError_iff hw (1 / 4)
  obtain ⟨hv, hu, -, hθ, -⟩ := hfix p hp
  have hθ' : p.2.2 = 1 / 5 := by rw [hθ (by norm_num [w])]; norm_num [w]
  have hv' : p.2.1 = 2 / 5 := by rw [hv, hθ']; norm_num
  have hu' : p.1 = 13 / 40 := by
    rw [hv', hθ', max_eq_left (by norm_num)] at hu
    linarith
  have : p = (13 / 40, 2 / 5, 1 / 5) := Prod.ext hu' (Prod.ext hv' hθ')
  rwa [this] at hp

example : (∃ V, policyBellman (exampleMDP (1 / 4)) 1
      (greedyAction (qParam (13 / 40, 2 / 5, 1 / 5))) V = V ∧ V 0 = 0) ∧
    qMax (qParam (13 / 40, 2 / 5, 1 / 5)) 0 = 21 / 40 ∧
    (1 / 4 : ℝ) < qMax (qParam (13 / 40, 2 / 5, 1 / 5)) 0 := by
  obtain ⟨h1, -, h3, -, -, -, -, -, h9⟩ := greedyAction_of_isMinOn_fitError hw (c := 1 / 4)
    (by norm_num) (by norm_num [w]) solution
  have hmax : qMax (qParam (13 / 40, 2 / 5, 1 / 5)) 0 = 21 / 40 := by
    refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_)
      ((Finset.le_sup' (fun b ↦ qParam (13 / 40, 2 / 5, 1 / 5) (0, b)) (Finset.mem_univ 0)).trans'
        (by norm_num [qParam]))
    fin_cases b <;> norm_num [qParam]
  obtain ⟨V, hV, -⟩ := h1 (greedyAction (qParam (13 / 40, 2 / 5, 1 / 5)))
  exact ⟨⟨V, hV, h3 V hV⟩, hmax, h9⟩

example : ∀ p, IsMinOn (fitError w (consistentTarget (1 / 4) (qParam p))) Set.univ p →
    p.2.2 = 1 / 5 := fun p hp ↦ by
  rw [((isMinOn_fitError_consistentTarget hw (1 / 4)).2 p hp).1]
  norm_num [w]

end CSLibExtTest.MachineLearning.QLearningSharedParametersTests
