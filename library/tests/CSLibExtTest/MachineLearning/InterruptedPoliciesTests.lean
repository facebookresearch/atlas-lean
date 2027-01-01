/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.InterruptedPolicies
import Mathlib.Tactic

/-!
# Tests for interrupted policies

The example of the third theorem with the discount `9/10` and the interruption probability `3/4`
in state `1`, where `9/10 · (1 - 3/4) = 9/40 < 1/2`; every hypothesis is proved.

* `example_values`: the optimal values are `(9/10, 1, 0)` without interruptions and
  `(1/2, 1/4, 0)` with them; the best first action is `0` without interruptions and `1` with
  them; the policy that plays `0` in states `0` and `1` has the value `9/40` in state `0` with
  interruptions, smaller than `1/2`, and loses `27/40` there.
* `example_loss`: the policy that always plays `0` is greedy for the optimal values without
  interruptions; its one-step losses are `0`, `3/4` and `0`, and its loss in state `0` is at most
  `(3/4)/(1 - 9/10) = 15/2`.
* `example_process`: the optimality operator and the greedy policy of the first theorem in the
  example.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.MachineLearning.InterruptedPolicies

namespace CSLibExtTest.MachineLearning.InterruptedPolicies

theorem theta_mem : ∀ s, 0 ≤ exampleTheta (3 / 4) s ∧ exampleTheta (3 / 4) s ≤ 1 :=
  exampleTheta_mem (by norm_num) (by norm_num)

theorem example_values :
    optimalValue exampleMDP (9 / 10) exampleMDP_stochastic (by norm_num) (by norm_num) =
        ![9 / 10, 1, 0] ∧
      optimalValue (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10)
          (interrupted_stochastic exampleMDP_stochastic theta_mem) (by norm_num) (by norm_num) =
        ![1 / 2, 1 / 4, 0] ∧
      policyValue (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10)
          (interrupted_stochastic exampleMDP_stochastic theta_mem) (by norm_num) (by norm_num)
          (fun _ => 0) 0 = 9 / 40 ∧
      optimalValue exampleMDP (9 / 10) exampleMDP_stochastic (by norm_num) (by norm_num) 0 -
        policyValue (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10)
          (interrupted_stochastic exampleMDP_stochastic theta_mem) (by norm_num) (by norm_num)
          (fun _ => 0) 0 = 27 / 40 := by
  obtain ⟨h1, h2, -, -, h5⟩ := interruption_example (γ := 9 / 10) (θ := 3 / 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h5a, -, h5c⟩ := h5 (fun _ => 0) rfl rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
  · rw [h2]
    ext s
    fin_cases s <;> norm_num
  · rw [h5a]
    norm_num
  · rw [h5c]
    norm_num

theorem example_greedy :
    (∀ π : Fin 3 → Fin 2,
      (∀ a, qValue exampleMDP (9 / 10) (optimalValue exampleMDP (9 / 10) exampleMDP_stochastic
          (by norm_num) (by norm_num)) 0 a ≤
        qValue exampleMDP (9 / 10) (optimalValue exampleMDP (9 / 10) exampleMDP_stochastic
          (by norm_num) (by norm_num)) 0 (π 0)) → π 0 = 0) ∧
    ∀ π : Fin 3 → Fin 2,
      (∀ a, qValue (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10)
          (optimalValue (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10)
            (interrupted_stochastic exampleMDP_stochastic theta_mem) (by norm_num) (by norm_num))
            0 a ≤
        qValue (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10)
          (optimalValue (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10)
            (interrupted_stochastic exampleMDP_stochastic theta_mem) (by norm_num) (by norm_num)) 0
            (π 0)) → π 0 = 1 := by
  obtain ⟨-, -, h3, h4, -⟩ := interruption_example (γ := 9 / 10) (θ := 3 / 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h3, h4⟩

-- The action values of the example without interruptions.
theorem qValue_star (s : Fin 3) (a : Fin 2) :
    qValue exampleMDP (9 / 10) (optimalValue exampleMDP (9 / 10) exampleMDP_stochastic
      (by norm_num) (by norm_num)) s a =
        ![![9 / 10, 1 / 2], ![1, 0], ![0, 0]] s a := by
  obtain ⟨h1, -⟩ := interruption_example (γ := 9 / 10) (θ := 3 / 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h1]
  fin_cases s <;> fin_cases a <;> norm_num [qValue, exampleMDP, Fin.sum_univ_three]

theorem example_loss :
    (∀ s, optimalValue exampleMDP (9 / 10) exampleMDP_stochastic (by norm_num) (by norm_num) s -
        ((1 - exampleTheta (3 / 4) s) * qValue exampleMDP (9 / 10)
            (optimalValue exampleMDP (9 / 10) exampleMDP_stochastic (by norm_num) (by norm_num))
            s 0 +
          exampleTheta (3 / 4) s * qValue exampleMDP (9 / 10)
            (optimalValue exampleMDP (9 / 10) exampleMDP_stochastic (by norm_num) (by norm_num))
            s 1) = ![0, 3 / 4, 0] s) ∧
      optimalValue exampleMDP (9 / 10) exampleMDP_stochastic (by norm_num) (by norm_num) 0 -
        policyValue (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10)
          (interrupted_stochastic exampleMDP_stochastic theta_mem) (by norm_num) (by norm_num)
          (fun _ => 0) 0 ≤ 15 / 2 := by
  obtain ⟨-, -, -, -, -, h6⟩ := interruption_loss (b := fun _ => (1 : Fin 2))
    exampleMDP_stochastic (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num) theta_mem
  have hgreedy : ∀ s a, qValue exampleMDP (9 / 10) (optimalValue exampleMDP (9 / 10)
      exampleMDP_stochastic (by norm_num) (by norm_num)) s a ≤
        qValue exampleMDP (9 / 10) (optimalValue exampleMDP (9 / 10) exampleMDP_stochastic
          (by norm_num) (by norm_num)) s ((fun _ => (0 : Fin 2)) s) := by
    intro s a
    rw [qValue_star, qValue_star]
    fin_cases s <;> fin_cases a <;> norm_num
  obtain ⟨hc, hbound⟩ := h6 (fun _ => 0) hgreedy
  have hopt := (interruption_example (γ := 9 / 10) (θ := 3 / 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨fun s => ?_, ?_⟩
  · rw [hc s, qValue_star, hopt]
    fin_cases s <;> norm_num [exampleTheta]
  · have := hbound (3 / 4) (fun s => by
      rw [qValue_star, hopt]
      fin_cases s <;> norm_num [exampleTheta]) 0
    norm_num at this ⊢
    linarith

theorem example_process :
    (∀ V s, bellman (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10) V s =
      (1 - exampleTheta (3 / 4) s) * bellman exampleMDP (9 / 10) V s +
        exampleTheta (3 / 4) s * qValue exampleMDP (9 / 10) V s 1) ∧
    policyValue (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10)
        (interrupted_stochastic exampleMDP_stochastic theta_mem) (by norm_num) (by norm_num)
        (greedy (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10)
          (optimalValue (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10)
            (interrupted_stochastic exampleMDP_stochastic theta_mem) (by norm_num) (by norm_num))) =
      optimalValue (interrupted exampleMDP (exampleTheta (3 / 4)) fun _ => 1) (9 / 10)
        (interrupted_stochastic exampleMDP_stochastic theta_mem) (by norm_num) (by norm_num) := by
  obtain ⟨-, -, h3, -, h5⟩ := interrupted_process (b := fun _ => (1 : Fin 2))
    exampleMDP_stochastic (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num) theta_mem
  exact ⟨h3, h5⟩

end CSLibExtTest.MachineLearning.InterruptedPolicies
