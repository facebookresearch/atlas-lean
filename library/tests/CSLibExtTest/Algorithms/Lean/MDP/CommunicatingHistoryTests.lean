/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.CommunicatingHistory

/-!
# Tests for communicating Markov decision processes

A process with one state and one action is communicating: after one transition the state is the
only state, with probability $1$. No example assumes a hypothesis.
-/

open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.CommunicatingHistory

-- One state, one action, reward zero and the only transition.
private noncomputable def single : MDP Unit Unit ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

-- The transitions are probabilities.
private theorem single_stochastic : single.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [single]⟩

-- The policy that plays the only action.
private noncomputable def onlyAction : HistoryPolicy (fun _ : Unit => (Set.univ : Set Unit)) :=
  ⟨fun _ _ => PMF.pure (), fun _ _ _ h => absurd (Set.mem_univ _) h⟩

/-- The process is communicating. -/
example : IsCommunicatingByHistories single single_stochastic := by
  intro s s'
  refine ⟨onlyAction, 2, le_rfl, (reachProb_pos_iff _ _ _ _).2 ⟨((), (), ()), rfl, ?_⟩⟩
  intro h0
  have h1 := HistoryPolicy.law_toReal_apply_succ single single_stochastic onlyAction s 0 () () ()
  rw [h0, HistoryPolicy.law_toReal_apply] at h1
  simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, onlyAction, single] at h1

end CSLibExtTest.Algorithms.Lean.MDP.CommunicatingHistory
