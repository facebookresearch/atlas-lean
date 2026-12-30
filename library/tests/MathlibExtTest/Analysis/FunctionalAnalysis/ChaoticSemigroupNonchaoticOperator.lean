/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.ChaoticSemigroupNonchaoticOperator

/-!
# Test of non-chaotic operators in chaotic `C₀`-semigroups

The refutation gives a chaotic semigroup and a positive time whose operator is not chaotic.
-/

open MathlibExt.Analysis.ChaoticSemigroupOperatorsOWR1323Problem013Wanted

/-- Some chaotic `C₀`-semigroup has an operator that is not chaotic. -/
example : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
    (_ : TopologicalSpace.SeparableSpace X) (T : NNReal → X →L[ℂ] X),
    IsCZeroSemigroup T ∧ IsChaoticSemigroup T ∧ ∃ t > 0, ¬ IsChaoticOperator (T t) := by
  by_contra! h
  exact chaoticSemigroupEveryOperatorChaotic_refuted fun X _ _ _ _ T hT hc =>
    h X _ _ inferInstance inferInstance T hT hc
