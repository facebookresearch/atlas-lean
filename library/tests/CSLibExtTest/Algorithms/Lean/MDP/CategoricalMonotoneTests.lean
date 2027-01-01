/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.CategoricalMonotone
import Mathlib.Tactic

/-!
# Tests for stochastic dominance under the categorical operators

Deterministic returns `r ≤ r'` at every pair give return-distribution functions with
`η ⪯ μ`; for finite sets of states and actions, every kernel, every policy, `γ = 1/2` and every
grid, their Bellman updates and their projected updates keep the order.

The examples assume that $r \le r'$ at every pair.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.CategoricalMonotoneTests

open MeasureTheory Set Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.QuantileFixedPoint
  Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution
  MathlibExt.Analysis.Integration

variable {X A : Type*} [MeasurableSpace X] [Fintype X] [Fintype A] [MeasurableSingletonClass X]

omit [MeasurableSpace X] [Fintype X] [Fintype A] [MeasurableSingletonClass X] in
/-- Deterministic returns `r ≤ r'` at every pair are ordered element-wise. -/
theorem deterministic_isStochasticallyDominated {r r' : X → A → ℝ} (h : ∀ x a, r x a ≤ r' x a) :
    (deterministic r).IsStochasticallyDominated (deterministic r') := by
  intro x a U hU hUu
  change Measure.dirac (r x a) U ≤ Measure.dirac (r' x a) U
  rw [Measure.dirac_apply' _ hU, Measure.dirac_apply' _ hU]
  by_cases hr : r x a ∈ U
  · rw [indicator_of_mem hr, indicator_of_mem (hUu (h x a) hr)]
    exact le_rfl
  · rw [indicator_of_notMem hr]
    exact zero_le

example (κ : RewardTransitionKernel X A) (π : Simplex.StochasticPolicy X A) {r r' : X → A → ℝ}
    (h : ∀ x a, r x a ≤ r' x a) :
    (distBellman κ π (1 / 2) (deterministic r)).IsStochasticallyDominated
      (distBellman κ π (1 / 2) (deterministic r')) :=
  (deterministic_isStochasticallyDominated h).distBellman κ π (by norm_num)

example (κ : RewardTransitionKernel X A) (π : Simplex.StochasticPolicy X A) {r r' : X → A → ℝ}
    (h : ∀ x a, r x a ≤ r' x a) {a b : ℝ} (P : Partition a b) :
    ((distBellman κ π (1 / 2) (deterministic r)).categoricalProjection P).IsStochasticallyDominated
      ((distBellman κ π (1 / 2) (deterministic r')).categoricalProjection P) :=
  (deterministic_isStochasticallyDominated h).categoricalProjection_distBellman κ π (by norm_num) P

end CSLibExtTest.Algorithms.Lean.MDP.CategoricalMonotoneTests
