/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.PerDecisionVariance
import Mathlib.Tactic.NormNum

/-!
# Tests for per-decision against trajectory importance sampling

* With no step both estimates are $0$, and with one step they are equal, for all weights and
  rewards.
* In the example with one state, two actions false and true and two steps, the per-decision
  estimate has the larger variance for the rewards $1$ and then $1$ when the second action is true
  and for the rewards $1$ and $-1$, and the smaller one for the rewards $1$ and $0$.

The first two examples hold for all weights and rewards, taken as variables; the last one has no
hypothesis.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.PerDecision

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.PerDecision
open HistoryPolicy MathlibExt.Probability.FiniteProbability

/-- With no step both estimates are $0$. -/
example {S A : Type} (w : (t : ℕ) → History S A t → ℝ)
    (r : (t : ℕ) → History S A (t + 1) → ℝ) (h : History S A 0) :
    trajectoryEstimate w r 0 h = 0 ∧ perDecisionEstimate w r 0 h = 0 := by
  simp [trajectoryEstimate, returnUpTo, perDecisionEstimate]

/-- With one step the trajectory and per-decision estimates are equal. -/
example {S A : Type} (w : (t : ℕ) → History S A t → ℝ) (r : (t : ℕ) → History S A (t + 1) → ℝ) :
    trajectoryEstimate w r 1 = perDecisionEstimate w r 1 := by
  funext h
  simp [trajectoryEstimate, returnUpTo, perDecisionEstimate]

/-- In the example, the per-decision estimate has the larger variance for the first two rewards and
the smaller one for the third. -/
example :
    let M : MDP Unit Bool ℝ := ⟨fun _ _ => 0, fun _ _ _ => 1⟩
    let r₁ : (t : ℕ) → History Unit Bool (t + 1) → ℝ := fun t h =>
      if t = 0 then 1 else if h.2.1 then 1 else 0
    let r₂ : (t : ℕ) → History Unit Bool (t + 1) → ℝ := fun t _ => if t = 0 then 1 else -1
    let r₃ : (t : ℕ) → History Unit Bool (t + 1) → ℝ := fun t _ => if t = 0 then 1 else 0
    ∃ (hM : M.Stochastic) (π b : HistoryPolicy fun _ : Unit => (Set.univ : Set Bool))
      (w : (t : ℕ) → History Unit Bool t → ℝ), (∀ h, w 0 h = 1) ∧
      (∀ t (h : History Unit Bool (t + 1)), w (t + 1) h =
        w t h.1 * ((π.actionLaw t h.1 h.2.1).toReal / (b.actionLaw t h.1 h.2.1).toReal)) ∧
      variance (fun h => (law M hM b () 2 h).toReal)
          (trajectoryEstimate w r₁ 2) <
        variance (fun h => (law M hM b () 2 h).toReal)
          (perDecisionEstimate w r₁ 2) ∧
      variance (fun h => (law M hM b () 2 h).toReal)
          (trajectoryEstimate w r₂ 2) <
        variance (fun h => (law M hM b () 2 h).toReal)
          (perDecisionEstimate w r₂ 2) ∧
      variance (fun h => (law M hM b () 2 h).toReal)
          (perDecisionEstimate w r₃ 2) <
        variance (fun h => (law M hM b () 2 h).toReal)
          (trajectoryEstimate w r₃ 2) := by
  intro M r₁ r₂ r₃
  obtain ⟨hM, π, b, w, -, -, hw0, hw, h1, h2, h3, h4, h5, h6⟩ := perDecision_examples
  refine ⟨hM, π, b, w, hw0, hw, ?_, ?_, ?_⟩
  · rw [h1, h2]
    norm_num
  · rw [h3, h4]
    norm_num
  · rw [h5, h6]
    norm_num

end CSLibExtTest.Algorithms.Lean.MDP.PerDecision
