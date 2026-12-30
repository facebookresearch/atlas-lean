/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.SeveralRewards
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for several rewards at once

All tests have one state and start weight `1`.

* The two examples with `γ = 0` and `γ = 1/2`: the uniform policy on the actions `(1, 0)` and `(0,
  1)` has the values `1/2` and `1`; the third action of `(1, 0)`, `(0, 1)`, `(2/5, 2/5)` has the
  values `2/5` and `4/5`, the equal mixture of the first two `1/2` and `1`.
* One reward (`κ = Unit`), one state, two actions with rewards `0` and `1`, `γ = 0`: the values of
  the stationary policies form the segment from `0` to `1`.
* One action: the values of the stationary policies form one point.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.SeveralRewards

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.SeveralRewards
  Finset

/-- **On one state with start weight $1$, the uniform policy on the reward vectors $(1, 0)$ and $(0,
1)$ has values $(1/2, 1/2)$ for $\gamma = 0$ and $(1, 1)$ for $\gamma = 1/2$; for $\gamma = 1/2$
every deterministic stationary policy has minimum value $0$.** -/
theorem two_actions_numbers :
    valueVector (oneState (Fin 2)) 0 (oneState_stochastic _) le_rfl (by norm_num) (fun _ => 1)
        twoRewards (fun _ _ => 1 / 2) isRowStochastic_uniform_two = (fun _ => 1 / 2) ∧
      valueVector (oneState (Fin 2)) (1 / 2) (oneState_stochastic _) (by norm_num) (by norm_num)
        (fun _ => 1) twoRewards (fun _ _ => 1 / 2) isRowStochastic_uniform_two = (fun _ => 1) ∧
      ∀ d : Unit → Fin 2,
        min (valueVector (oneState (Fin 2)) (1 / 2) (oneState_stochastic _) (by norm_num)
            (by norm_num) (fun _ => 1) twoRewards (detPolicy d) (isRowStochastic_detPolicy d) 0)
          (valueVector (oneState (Fin 2)) (1 / 2) (oneState_stochastic _) (by norm_num)
            (by norm_num) (fun _ => 1) twoRewards (detPolicy d) (isRowStochastic_detPolicy d) 1)
          = 0 := by
  refine ⟨?_, ?_, (deterministic_not_enough _ _).1⟩
  · rw [(deterministic_not_enough le_rfl (by norm_num)).2]
    norm_num
  · rw [(deterministic_not_enough (γ := 1 / 2) (by norm_num) (by norm_num)).2]
    norm_num

/-- **On one state with start weight $1$ and $\gamma = 0$, the third action of the reward vectors
$(1, 0)$, $(0, 1)$ and $(2/5, 2/5)$ has the values $(2/5, 2/5)$ and the equal mixture of the first
two the values $(1/2, 1/2)$; with $\gamma = 1/2$ they are $(4/5, 4/5)$ and $(1, 1)$.** -/
theorem three_actions_numbers (i : Fin 2) :
    valueVector (oneState (Fin 3)) 0 (oneState_stochastic _) le_rfl (by norm_num) (fun _ => 1)
        threeRewards (detPolicy fun _ => 2) (isRowStochastic_detPolicy _) i = 2 / 5 ∧
      valueVector (oneState (Fin 3)) 0 (oneState_stochastic _) le_rfl (by norm_num) (fun _ => 1)
        threeRewards _ isRowStochastic_halves i = 1 / 2 ∧
      valueVector (oneState (Fin 3)) (1 / 2) (oneState_stochastic _) (by norm_num) (by norm_num)
        (fun _ => 1) threeRewards (detPolicy fun _ => 2) (isRowStochastic_detPolicy _) i = 4 / 5 ∧
      valueVector (oneState (Fin 3)) (1 / 2) (oneState_stochastic _) (by norm_num) (by norm_num)
        (fun _ => 1) threeRewards _ isRowStochastic_halves i = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [valueVector_oneState] <;>
    fin_cases i <;> simp [threeRewards, detPolicy, Fin.sum_univ_three] <;> norm_num

/-- The rewards `0` and `1` of two actions, for one reward. -/
def zeroOne : Unit → Unit → Fin 2 → ℝ := fun _ _ a => if a = 1 then 1 else 0

/-- **With one reward, one state, start weight $1$, two actions with rewards $0$ and $1$ and
$\gamma = 0$, the values of the stationary policies form the segment from $0$ to $1$.** -/
theorem one_reward_segment :
    {x | ∃ (π : Unit → Fin 2 → ℝ) (hπ : IsRowStochastic π),
      valueVector (oneState (Fin 2)) 0 (oneState_stochastic _) le_rfl (by norm_num) (fun _ => 1)
        zeroOne π hπ = x} = segment ℝ (fun _ => 0) (fun _ => 1) := by
  rw [valueVectors_eq_convexHull _ _ _ (fun _ => zero_le_one), ← convexHull_pair]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨d, rfl⟩
    have hd : ∀ i, valueVector (oneState (Fin 2)) 0 (oneState_stochastic _) le_rfl
        (by norm_num) (fun _ => 1) zeroOne (detPolicy d) (isRowStochastic_detPolicy d) i =
        zeroOne () () (d ()) := fun i => by
      rw [valueVector_oneState]; simp [detPolicy]
    generalize hk : d () = k at hd
    fin_cases k
    · exact Or.inl (funext fun i => by rw [hd]; simp [zeroOne])
    · exact Or.inr (funext fun i => by rw [hd]; simp [zeroOne])
  · rintro (rfl | rfl)
    · refine ⟨fun _ => 0, funext fun i => ?_⟩
      rw [valueVector_oneState]; simp [detPolicy, zeroOne]
    · refine ⟨fun _ => 1, funext fun i => ?_⟩
      rw [valueVector_oneState]; simp [detPolicy, zeroOne]

/-- **With one state, one action, start weight $1$, finitely many rewards and $0 \le \gamma < 1$,
the values of the stationary policies form one point.** -/
theorem one_action_point {κ : Type*} [Finite κ] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (r : κ → Unit → Unit → ℝ) :
    {x | ∃ (π : Unit → Unit → ℝ) (hπ : IsRowStochastic π),
      valueVector (oneState Unit) γ (oneState_stochastic _) hγ0 hγ1 (fun _ => 1) r π hπ = x} =
      {fun i => r i () () / (1 - γ)} := by
  rw [valueVectors_eq_convexHull _ _ _ (fun _ => zero_le_one)]
  have : {x | ∃ d : Unit → Unit, valueVector (oneState Unit) γ (oneState_stochastic _) hγ0 hγ1
      (fun _ => 1) r (detPolicy d) (isRowStochastic_detPolicy d) = x} =
      {fun i => r i () () / (1 - γ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩
      exact funext fun i => by rw [valueVector_oneState]; simp [detPolicy]
    · rintro rfl
      exact ⟨fun _ => (), funext fun i => by rw [valueVector_oneState]; simp [detPolicy]⟩
  rw [this, convexHull_singleton]

end CSLibExtTest.Algorithms.Lean.MDP.SeveralRewards
