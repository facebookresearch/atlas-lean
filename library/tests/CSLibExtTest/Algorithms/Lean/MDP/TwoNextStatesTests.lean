/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.TwoNextStates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for models with two next states

* One state: the model is the process itself, and both its optimal value and its optimal
  policies are those of the process.
* A process whose optimal value is constant: the two next states may be taken equal, or
  different; in both cases the model moves to the state of least value.
* The example at discount `9/10`: optimal values `81/10, 9, 10, 0`; the model sends the first
  action at `x` to `t` with probability `9/10`; the policy that takes it and then the bad action
  is worth `0` in the world and `81/10` in the model, the other policy `9/2` in both.
* Several functions with `k = 0` (a deterministic model) and `k = 1` (the optimal value, and the
  value of one policy).

Every hypothesis of the statements is proved.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.TwoNextStates

namespace CSLibExtTest.Algorithms.Lean.MDP.TwoNextStates

/-! ### One state -/

/-- A process with one state and two actions of rewards `0` and `1`. -/
def oneState : MDP (Fin 1) (Fin 2) ℝ where
  reward _ a := a.val
  prob _ _ _ := 1

/-- The process with one state is stochastic. -/
theorem oneState_stochastic : oneState.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

/-- With discount `1/2` its optimal value is `2`. -/
theorem oneState_bellman : bellman oneState (1 / 2) (fun _ => 2) = fun _ => 2 := by
  funext s
  apply le_antisymm
  · exact sup'_le _ _ fun a _ => by fin_cases a <;> norm_num [qValue, oneState]
  · exact le_sup'_of_le _ (mem_univ 1) (by norm_num [qValue, oneState])

/-- **One state.** The model through the only state is the process itself: it has the optimal
value `2`, and the policy of action `1` is optimal in the model as in the process. -/
theorem one_state :
    (twoNext oneState (fun _ => 2) 0 0).prob 0 0 0 = 1 ∧
      ∀ h' : (twoNext oneState (fun _ => 2) 0 0).Stochastic,
        optimalValue (twoNext oneState (fun _ => 2) 0 0) (1 / 2) h' (by norm_num)
            (by norm_num) = (fun _ => 2) ∧
          (policyValue (twoNext oneState (fun _ => 2) 0 0) (1 / 2) h' (by norm_num)
              (by norm_num) (fun _ => 1) = (fun _ => 2) ↔
            policyValue oneState (1 / 2) oneState_stochastic (by norm_num) (by norm_num)
              (fun _ => 1) = (fun _ => 2)) := by
  obtain ⟨-, h⟩ := twoNext_plans oneState oneState_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) (fun _ => 2)
  obtain ⟨-, -, -, -, hopt⟩ := h 0 0 (fun _ => le_rfl) (fun _ => le_rfl)
  refine ⟨by simp [twoNext], fun h' => ⟨(hopt oneState_bellman h').1, ?_⟩⟩
  exact (hopt oneState_bellman h').2 _

/-! ### A constant optimal value -/

/-- A process with two states and reward `1` everywhere: its optimal value is constant. -/
noncomputable def flat : MDP (Fin 2) (Fin 2) ℝ where
  reward _ _ := 1
  prob := ![![![1 / 3, 2 / 3], ![1, 0]], ![![0, 1], ![1 / 2, 1 / 2]]]

/-- The constant process is stochastic. -/
theorem flat_stochastic : flat.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [flat]
  · fin_cases s <;> fin_cases a <;> norm_num [flat, Fin.sum_univ_two]

/-- With discount `1/2` its optimal value is `2` in both states. -/
theorem flat_bellman : bellman flat (1 / 2) (fun _ => 2) = fun _ => 2 := by
  funext s
  apply le_antisymm
  · exact sup'_le _ _ fun a _ => by
      fin_cases s <;> fin_cases a <;> norm_num [qValue, flat, Fin.sum_univ_two]
  · exact le_sup'_of_le _ (mem_univ 0) (by
      fin_cases s <;> norm_num [qValue, flat, Fin.sum_univ_two])

/-- **A constant optimal value.** With the two next states different or equal, the model moves
to the state of least value with probability `1`, and its optimal value is `2`. -/
theorem constant_value :
    (∀ s a, (twoNext flat (fun _ => 2) 0 1).prob s a 0 = 1) ∧
      (∀ s a, (twoNext flat (fun _ => 2) 0 0).prob s a 0 = 1) ∧
      ∀ h' : (twoNext flat (fun _ => 2) 0 1).Stochastic,
        optimalValue (twoNext flat (fun _ => 2) 0 1) (1 / 2) h' (by norm_num) (by norm_num) =
          fun _ => 2 := by
  obtain ⟨-, h⟩ := twoNext_plans flat flat_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) (fun _ => 2)
  obtain ⟨-, -, -, -, hopt⟩ := h 0 1 (fun _ => le_rfl) (fun _ => le_rfl)
  exact ⟨fun s a => by simp [twoNext], fun s a => by simp [twoNext],
    fun h' => (hopt flat_bellman h').1⟩

/-! ### The example at discount `9/10` -/

/-- The model of the example at discount `9/10` is stochastic. -/
theorem exampleModel_stochastic :
    (exampleModel (9 / 10) (by norm_num) (by norm_num)).Stochastic := by
  obtain ⟨-, hlo, hhi, -⟩ := model_reverses_order (γ := 9 / 10) (by norm_num) (by norm_num)
  exact ((twoNext_plans exampleWorld exampleWorld_stochastic (γ := 9 / 10) (by norm_num)
    (by norm_num) _).2 3 2 hlo hhi).2.1

/-- **The example at discount `9/10`.** The optimal values are `81/10, 9, 10, 0`, the model sends
the first action at `x` to `t` with probability `9/10` and to `b` with probability `1/10`, the
first policy is worth `0` in the world and `81/10` in the model, and the second `9/2` in both. -/
theorem example_nine_tenths :
    exampleValue (9 / 10) (by norm_num) (by norm_num) = ![81 / 10, 9, 10, 0] ∧
      (exampleModel (9 / 10) (by norm_num) (by norm_num)).prob 0 0 = ![0, 0, 9 / 10, 1 / 10] ∧
      policyValue exampleWorld (9 / 10) exampleWorld_stochastic (by norm_num) (by norm_num)
        ![0, 1, 0, 0] 0 = 0 ∧
      policyValue (exampleModel (9 / 10) (by norm_num) (by norm_num)) (9 / 10)
        exampleModel_stochastic (by norm_num) (by norm_num) ![0, 1, 0, 0] 0 = 81 / 10 ∧
      policyValue exampleWorld (9 / 10) exampleWorld_stochastic (by norm_num) (by norm_num)
        ![1, 0, 0, 0] 0 = 9 / 2 ∧
      policyValue (exampleModel (9 / 10) (by norm_num) (by norm_num)) (9 / 10)
        exampleModel_stochastic (by norm_num) (by norm_num) ![1, 0, 0, 0] 0 = 9 / 2 := by
  obtain ⟨hV, -, -, hrow, hw1, hw2, hm⟩ :=
    model_reverses_order (γ := 9 / 10) (by norm_num) (by norm_num)
  obtain ⟨hm1, hm2, -⟩ := hm exampleModel_stochastic
  refine ⟨?_, ?_, hw1, ?_, ?_, ?_⟩
  · rw [hV]
    funext s
    fin_cases s <;> norm_num
  · rw [hrow]
    funext s
    fin_cases s <;> norm_num
  · rw [hm1]
    norm_num
  · rw [hw2]
    norm_num
  · rw [hm2]
    norm_num

/-! ### Several functions -/

/-- **`k = 0`.** The example world has a model with the same rewards and at most one next state
per pair. -/
theorem zero_functions :
    ∃ P : Fin 4 → Fin 2 → Fin 4 → ℝ,
      ({ reward := exampleWorld.reward, prob := P } : MDP (Fin 4) (Fin 2) ℝ).Stochastic ∧
      ∀ s a, (univ.filter fun s' => P s a s' ≠ 0).card ≤ 1 := by
  obtain ⟨P, hP, hcard, -⟩ :=
    (sparse_models exampleWorld exampleWorld_stochastic).1 (k := 0) Fin.elim0
  exact ⟨P, hP, hcard⟩

/-- **`k = 1`.** The example world has a model with the same rewards, at most two next states per
pair and the same expectations of the optimal value at discount `9/10`; and one with at most two
next states per pair in which the first policy keeps its value `0` at `x`. -/
theorem one_function :
    (∃ P : Fin 4 → Fin 2 → Fin 4 → ℝ,
      ({ reward := exampleWorld.reward, prob := P } : MDP (Fin 4) (Fin 2) ℝ).Stochastic ∧
      (∀ s a, (univ.filter fun s' => P s a s' ≠ 0).card ≤ 2) ∧
      ∀ s a, ∑ s', P s a s' * exampleValue (9 / 10) (by norm_num) (by norm_num) s' =
        ∑ s', exampleWorld.prob s a s' * exampleValue (9 / 10) (by norm_num) (by norm_num) s') ∧
    ∃ P : Fin 4 → Fin 2 → Fin 4 → ℝ,
      ∃ h' : ({ reward := exampleWorld.reward, prob := P } : MDP (Fin 4) (Fin 2) ℝ).Stochastic,
      (∀ s a, (univ.filter fun s' => P s a s' ≠ 0).card ≤ 2) ∧
      policyValue { reward := exampleWorld.reward, prob := P } (9 / 10) h' (by norm_num)
        (by norm_num) ![0, 1, 0, 0] 0 = 0 := by
  obtain ⟨h1, h2⟩ := sparse_models exampleWorld exampleWorld_stochastic
  obtain ⟨-, -, -, -, hw1, -⟩ := model_reverses_order (γ := 9 / 10) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP, hcard, hmean⟩ :=
      h1 (k := 1) fun _ => exampleValue (9 / 10) (by norm_num) (by norm_num)
    exact ⟨P, hP, hcard, hmean 0⟩
  · obtain ⟨P, hP, hcard, hval⟩ :=
      h2 (γ := 9 / 10) (by norm_num) (by norm_num) (k := 1) fun _ => ![0, 1, 0, 0]
    exact ⟨P, hP, hcard, by rw [hval 0, hw1]⟩

end CSLibExtTest.Algorithms.Lean.MDP.TwoNextStates
