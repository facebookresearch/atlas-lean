/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ConsistentBellman
import Mathlib.Tactic

/-!
# Tests for the consistent Bellman operator

* One state with rewards `r(a)`: every transition returns to the state, so the consistent operator
  never maximizes and its fixed point is `r(a) / (1 - γ)`. The gap between two actions is
  `(r(a) - r(b)) / (1 - γ)`, the gap of the optimal action values multiplied by `1 / (1 - γ)`.
* Two states and two actions: the consistent operator moves two action-value functions closer by
  the factor `γ`.
-/

open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.ConsistentBellman

variable {A : Type*} [Fintype A] [Nonempty A]

/-- One state, rewards `r(a)`, and the only transition is to that state. -/
private def oneState (r : A → ℝ) : MDP Unit A ℝ := ⟨fun _ a => r a, fun _ _ _ => 1⟩

omit [Fintype A] [Nonempty A] in
private theorem oneState_stochastic (r : A → ℝ) : (oneState r).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

/-- With one state, the fixed point of the consistent operator is `r(a) / (1 - γ)`. -/
example (r : A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    consistentQ (oneState r) γ (oneState_stochastic r) hγ0 hγ1 = fun p => r p.2 / (1 - γ) := by
  have h1γ : (1 - γ) ≠ 0 := by linarith
  refine ((consistentBellman_spec (oneState_stochastic r) hγ0 hγ1).2.2.1 _ ?_).symm
  funext p
  simp only [consistentBellman, oneState, Finset.univ_unique, Finset.sum_singleton,
    Subsingleton.elim (default : Unit) p.1, ↓reduceIte, one_mul]
  field_simp
  ring

/-- With one state, the gap between two actions under the consistent operator is the reward gap
multiplied by `1 / (1 - γ)`. -/
example (r : A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (a b : A) :
    consistentQ (oneState r) γ (oneState_stochastic r) hγ0 hγ1 ((), a) -
      consistentQ (oneState r) γ (oneState_stochastic r) hγ0 hγ1 ((), b) =
        (r a - r b) / (1 - γ) := by
  have h1γ : (1 - γ) ≠ 0 := by linarith
  have hQ : ∀ c : A, consistentQ (oneState r) γ (oneState_stochastic r) hγ0 hγ1 ((), c) =
      r c / (1 - γ) := fun c => by
    have := congrFun ((consistentBellman_spec (oneState_stochastic r) hγ0 hγ1).2.2.1
      (fun p => r p.2 / (1 - γ)) (by
        funext p
        simp only [consistentBellman, oneState, Finset.univ_unique, Finset.sum_singleton,
          Subsingleton.elim (default : Unit) p.1, ↓reduceIte, one_mul]
        field_simp
        ring)) ((), c)
    exact this.symm
  rw [hQ a, hQ b, sub_div]

/-- With two states and two actions, the consistent operator brings two action-value functions
closer by the factor `γ`. -/
example (M : MDP Bool Bool ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (Q Q' : Bool × Bool → ℝ) :
    dist (consistentBellman M γ Q) (consistentBellman M γ Q') ≤ γ * dist Q Q' := by
  have h := (consistentBellman_spec hM hγ0 hγ1).1.dist_le_mul Q Q'
  rwa [Real.coe_toNNReal γ hγ0] at h

end CSLibExtTest.Algorithms.Lean.MDP.ConsistentBellman
