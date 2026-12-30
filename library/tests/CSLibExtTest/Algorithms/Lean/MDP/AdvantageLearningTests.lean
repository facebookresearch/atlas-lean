/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.AdvantageLearning
import Mathlib.Tactic.NormNum

/-! # Tests for `CSLibExt.Algorithms.Lean.MDP.AdvantageLearning` -/

namespace CSLibExtTest.Algorithms.Lean.MDP.AdvantageLearning

open Cslib.Algorithms.Lean.MarkovDecision

-- Test section: the operator need not be a contraction. With one state, two actions, zero rewards,
-- `γ = 0` and `α = 3/4`, the action-value functions `0` and `(1, -1)` are at distance `1`, while
-- their images differ by `3/2` at the second action.
noncomputable def oneState : MDP Unit Bool ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

example :
    (∀ p : Unit × Bool, |(fun p : Unit × Bool => if p.2 then (1 : ℝ) else -1) p - 0| ≤ 1) ∧
      (1 : ℝ) < |advantageLearning oneState 0 (3 / 4)
          (fun p : Unit × Bool => if p.2 then (1 : ℝ) else -1) ((), false) -
        advantageLearning oneState 0 (3 / 4) 0 ((), false)| := by
  have hmax : qMax (fun p : Unit × Bool => if p.2 then (1 : ℝ) else -1) () = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun b _ => by cases b <;> norm_num
    · exact Finset.le_sup' (fun b => if b then (1 : ℝ) else -1) (Finset.mem_univ true)
  have hmax0 : qMax (0 : Unit × Bool → ℝ) () = 0 := by
    simp [qMax]
  refine ⟨fun p => by obtain ⟨u, b⟩ := p; cases b <;> norm_num, ?_⟩
  simp only [advantageLearning, qBellman_apply, oneState, hmax, hmax0]
  norm_num

-- Test section: with `α = 0` the operator is the Bellman optimality operator on action values, and
-- its only fixed point is the optimal action-value function.
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A ℝ) (hM : M.Stochastic)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (Q : S × A → ℝ) (hQ : advantageLearning M γ 0 Q = Q) :
    Q = optimalQ M γ hM hγ0 hγ1 := by
  have h := ((advantageLearning_spec hM hγ0 hγ1 (α := 0) (by norm_num)).1 Q).1 hQ
  simpa using h

-- Test section: with `α = 1/2` every action gap doubles.
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A ℝ) (hM : M.Stochastic)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) (a : A) :
    optimalValue M γ hM hγ0 hγ1 s - (optimalQ M γ hM hγ0 hγ1 (s, a) -
        (1 / 2) / (1 - 1 / 2) * (optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a))) =
      2 * (optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a)) := by
  rw [(advantageLearning_spec hM hγ0 hγ1 (α := 1 / 2) (by norm_num)).2.2.2.1 s a]
  ring

end CSLibExtTest.Algorithms.Lean.MDP.AdvantageLearning
