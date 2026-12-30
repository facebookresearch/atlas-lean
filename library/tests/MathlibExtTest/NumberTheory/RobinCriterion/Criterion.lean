/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.Criterion

/-! # Tests of the two implications in Robin's criterion -/

namespace MetaMathlibExt

example (h : RiemannHypothesis) :
    (ArithmeticFunction.sigma 1 5041 : ℝ) <
      Real.exp Real.eulerMascheroniConstant * (5041 : ℝ) * Real.log (Real.log 5041) := by
  simpa only [Nat.cast_ofNat] using robin_criterion_for_riemann_hypothesis.mp h 5041 (by decide)

example : ¬RiemannHypothesis ↔
    ∃ n : ℕ, 5040 < n ∧ Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) ≤
      (ArithmeticFunction.sigma 1 n : ℝ) := by
  simp [robin_criterion_for_riemann_hypothesis, not_forall]

end MetaMathlibExt
