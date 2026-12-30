/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Polynomial

/-! Compare a nonpolynomial test across universes after one observation. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

universe u v

example {R : Regime} {X : Realization.{u} R} {Y : Realization.{v} R}
    (G : BoundedContinuousFunction (Unit → ℝ) ℝ)
    (h : X.P.map (X.vector (fun _ : Unit => 0)) = Y.P.map (Y.vector (fun _ : Unit => 0))) :
    X.weighted (fun _ : Unit => 0) G Real.exp 1 = Y.weighted (fun _ : Unit => 0) G Real.exp 1 :=
  Realization.weighted_eq G h () (fun _ => le_rfl) (t := 1) zero_le_one Real.continuous_exp

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
