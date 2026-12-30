/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.FiniteLaws

/-! Test equality in law at repeated times and convergence at a positive time. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching


universe u v

example {R : Regime} (X : Realization.{u} R) (Y : Realization.{v} R) :
    X.P.map (X.vector ![1, 0, 1]) = Y.P.map (Y.vector ![1, 0, 1]) :=
  X.vector_eq Y _

example {R : Regime} (X : Realization R) :
    TendstoInDistribution (fun k ω (_ : Unit) => R.localized k 1 ω) atTop
      (fun ω _ => X.W 1 ω) R.inputs X.P :=
  X.finiteConvergence (fun _ : Unit => 1)

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
