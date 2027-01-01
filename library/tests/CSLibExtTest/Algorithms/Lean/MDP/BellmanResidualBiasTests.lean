/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBias

/-! # Tests for Bellman-residual single- and double-sample identities -/

@[expose] public section

namespace CSLibExtTest.Algorithms.Lean.MDP.BellmanResidualBias

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.Simplex

/-- A two-state, one-action MDP whose next state is uniform and whose reward is zero. -/
noncomputable def twoStateMDP : MDP Bool Unit ℝ where
  reward _ _ := 0
  prob _ _ _ := 1 / 2

private theorem twoStateMDP_stochastic : twoStateMDP.Stochastic := by
  constructor
  · intro _ _ _
    norm_num [twoStateMDP]
  · intro _ _
    simp [twoStateMDP]

/-- The only policy on the one-action space. -/
noncomputable def onlyAction : StochasticPolicy Bool Unit := StochasticPolicy.ofDet fun _ => ()

/-- A Q-function equal to `1` at `true` and `-1` at `false`. -/
noncomputable def signedQ (p : Bool × Unit) : ℝ := if p.1 then 1 else -1

-- At `false` and discount `1`, the sampled residual is `0` or `2`. Its expected square is `2`,
-- while the expected product of two independent copies is the squared Bellman residual, `1`.
example :
    (∑ y, twoStateMDP.prob false () y *
        (twoStateMDP.reward false () + 1 * onlyAction.expect signedQ y -
          signedQ (false, ())) ^ 2) = 2 ∧
      (∑ y, ∑ y', twoStateMDP.prob false () y * twoStateMDP.prob false () y' *
        ((twoStateMDP.reward false () + 1 * onlyAction.expect signedQ y -
          signedQ (false, ())) *
          (twoStateMDP.reward false () + 1 * onlyAction.expect signedQ y' -
            signedQ (false, ())))) = 1 := by
  have h := bellmanResidual_single_double_sampling (γ := 1) twoStateMDP_stochastic
    onlyAction signedQ false ()
  constructor
  · calc
      _ = (stochQBellman twoStateMDP 1 onlyAction signedQ (false, ()) -
          signedQ (false, ())) ^ 2 +
          1 ^ 2 * ∑ y, twoStateMDP.prob false () y *
            (onlyAction.expect signedQ y -
              ∑ z, twoStateMDP.prob false () z * onlyAction.expect signedQ z) ^ 2 := h.1
      _ = 2 := by
        norm_num [twoStateMDP, onlyAction, signedQ, StochasticPolicy.expect,
          StochasticPolicy.ofDet_prob, stochQBellman_apply, qValue]
  · calc
      _ = (stochQBellman twoStateMDP 1 onlyAction signedQ (false, ()) -
          signedQ (false, ())) ^ 2 := h.2
      _ = 1 := by
        norm_num [twoStateMDP, onlyAction, signedQ, StochasticPolicy.expect,
          StochasticPolicy.ofDet_prob, stochQBellman_apply, qValue]

end CSLibExtTest.Algorithms.Lean.MDP.BellmanResidualBias
