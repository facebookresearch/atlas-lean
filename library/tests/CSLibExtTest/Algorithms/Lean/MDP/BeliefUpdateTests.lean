/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BeliefUpdate
import Mathlib.Tactic.NormNum

/-!
# Tests for the belief update

Two states that do not move and a sensor that reads the state exactly: from the uniform belief,
observing one of them has predictive probability $1/2$, and it gives the belief that puts all mass
on that state. The last example applies the general statements; it assumes a stochastic POMDP, a
probability distribution on its states and a positive predictive probability.
-/

@[expose] public section

open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.BeliefUpdate

/-- Two states, two observations and one action; the state stays and is observed exactly. -/
noncomputable def exactSensor : POMDP Bool Unit Bool ℝ where
  reward _ _ := 0
  prob s _ s' := if s = s' then 1 else 0
  obs _ s' o := if s' = o then 1 else 0

/-- From the uniform belief, observing the state true has predictive probability $1/2$. -/
theorem predictiveProb_true : exactSensor.predictiveProb (fun _ => 1 / 2) () true = 1 / 2 := by
  simp [POMDP.predictiveProb, exactSensor]

/-- Observing the state true moves all the mass to it. -/
example : exactSensor.beliefUpdate (fun _ => 1 / 2) () true (by rw [predictiveProb_true]; norm_num)
    = fun s => if s = true then 1 else 0 := by
  funext s
  simp only [POMDP.beliefUpdate, predictiveProb_true]
  cases s <;> norm_num [exactSensor]

/-- For a stochastic POMDP and a probability distribution, the predictive probabilities sum to one
and every update with positive predictive probability is a probability distribution. -/
example {S A O : Type} [Fintype S] [Fintype O] (M : POMDP S A O ℝ) (hM : M.Stochastic)
    (b : S → ℝ) (hb0 : ∀ s, 0 ≤ b s) (hb1 : ∑ s, b s = 1) (a : A) (o : O)
    (h : 0 < M.predictiveProb b a o) :
    ∑ o', M.predictiveProb b a o' = 1 ∧ (∀ s, 0 ≤ M.beliefUpdate b a o h s) ∧
      ∑ s, M.beliefUpdate b a o h s = 1 :=
  ⟨POMDP.sum_predictiveProb hM hb1 a, POMDP.beliefUpdate_nonneg hM hb0 h,
    POMDP.sum_beliefUpdate h⟩

end CSLibExtTest.Algorithms.Lean.MDP.BeliefUpdate
