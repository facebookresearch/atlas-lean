/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.TDLambdaEquivalence
import Mathlib.Tactic

/-!
# Tests for the forward and backward views of offline TD(λ)

* With `λ = 1` the λ-return is the return to the end of the trajectory, and with `λ = 0` the
  recursion gives the one-step target `r t + γ V (s (t + 1))`.
* A trajectory of two transitions that visits the state `true` twice: `s 0 = s 1 = true`,
  `s 2 = false`, rewards `1` and `2`, `V = 0`, `γ = 1` and `λ = 1/2`. The λ-return of time `0` is
  `(1/2) · 1 + (1/2) · 3 = 2`. The traces of `true` are `1` and `3/2`, so the TD errors `1` and `2`
  weighted by the traces add up to `4`, which the backward view equates with the λ-return errors
  `2` and `2` at the two visits of `true`.
-/

open Finset
open Cslib.Algorithms.Lean.MarkovDecision.TDLambda

namespace CSLibExtTest.Algorithms.Lean.MDP.TDLambdaEquivalence

/-! ### The two extreme values of λ -/

-- With `λ = 1` the λ-return is the return to the end of the trajectory.
example {S : Type*} (V : S → ℝ) (γ : ℝ) (s : ℕ → S) (r : ℕ → ℝ) (n t : ℕ) :
    lambdaReturn V γ 1 s r n t = nStepReturn V γ s r t (n - t) := by
  simp [lambdaReturn]

-- With `λ = 0` the recursion gives the one-step target of TD(0).
example {S : Type*} [DecidableEq S] (V : S → ℝ) (γ : ℝ) (s : ℕ → S) (r : ℕ → ℝ) {n t : ℕ}
    (h : t < n) : lambdaReturn V γ 0 s r n t = r t + γ * V (s (t + 1)) := by
  rw [(lambdaReturn_forward_backward V γ 0 s r n).1 t h]
  ring

/-! ### A trajectory that visits a state twice -/

/-- The states `true, true, false, false, …`. -/
def s2 : ℕ → Bool := fun k => decide (k < 2)

/-- The rewards `1, 2, 3, …`. -/
noncomputable def r2 : ℕ → ℝ := fun k => k + 1

/-- The value function `0`. -/
noncomputable def V0 : Bool → ℝ := fun _ => 0

-- The λ-return of time `0`: `(1/2) · 1 + (1/2) · 3 = 2`.
example : lambdaReturn V0 1 (1 / 2) s2 r2 2 0 = 2 := by
  simp [lambdaReturn, nStepReturn, sum_range_succ, V0, r2]
  norm_num

-- The TD errors weighted by the accumulating traces of `true`: `1 · 1 + 2 · (3/2) = 4`.
private theorem backward_sum :
    ∑ k ∈ range 2, tdError V0 1 s2 r2 k * accumulatingTrace 1 (1 / 2) s2 k true = 4 := by
  simp [tdError, accumulatingTrace, sum_range_succ, V0, r2, s2]
  norm_num

-- The backward view: the λ-return errors at the two visits of `true` add up to `4` as well.
example : ∑ t ∈ range 2,
    (lambdaReturn V0 1 (1 / 2) s2 r2 2 t - V0 (s2 t)) * (if s2 t = true then 1 else 0) = 4 := by
  rw [← (lambdaReturn_forward_backward V0 1 (1 / 2) s2 r2 2).2.2 true, backward_sum]

end CSLibExtTest.Algorithms.Lean.MDP.TDLambdaEquivalence
