/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.LeastSquaresFlowEstimate

/-!
# Least-squares flow estimate regression checks

Checks that the estimate unfolds to a feasible pressure assignment that minimizes the deviation
over the feasible set.
-/

namespace WantedExt.Biology.LeastSquaresFlowEstimateWanted

open FluidDynamics.Hydraulics.PoiseuilleSeries (Tube)

-- The estimate's deviation is at most that of any feasible `q`, with the shear term written out.
example {N S : Type*} [Fintype N] [Fintype S] [DecidableEq N] (start finish : S → N)
    (tube : S → Tube) (h₁ : ∀ j, start j ≠ finish j)
    (h₂ : (SimpleGraph.fromRel (fun i k : N => ∃ j : S, start j = i ∧ finish j = k)).Connected)
    (I B P : Finset N) (h₃ : Disjoint I B) (h₄ : P ⊆ B) (Q₀ pB p₀ : N → ℝ)
    (h₅ : ∀ i ∈ I, Q₀ i = 0) (τ₀ : S → ℝ) (μ kP kS : ℝ) (h₆ : 0 < kP) (h₇ : 0 ≤ kS)
    (h₈ : (feasiblePressures start finish tube I B P Q₀ pB).Nonempty) (q : N → ℝ)
    (hq : q ∈ feasiblePressures start finish tube I B P Q₀ pB) :
    let p := (leastSquaresFlowEstimate N S start finish tube h₁ h₂ I B P h₃ h₄ Q₀ pB p₀ h₅ τ₀ μ
      kP kS h₆ h₇ h₈).1
    let w := fun i : N => (1 / 2 : ℝ) *
      ∑ j : S, if start j = i ∨ finish j = i then (tube j).length else 0
    let D := fun r : N → ℝ => (1 / 2 : ℝ) * kP * (∑ i, w i * (r i - p₀ i) ^ 2) +
      (1 / 2 : ℝ) * kS * ∑ j, (tube j).length * ((4 * μ / (Real.pi * (tube j).radius ^ 3)) *
        (flowMatrix start finish tube).mulVec r j - τ₀ j) ^ 2
    p ∈ feasiblePressures start finish tube I B P Q₀ pB ∧ D p ≤ D q :=
  ⟨(leastSquaresFlowEstimate N S start finish tube h₁ h₂ I B P h₃ h₄ Q₀ pB p₀ h₅ τ₀ μ kP kS h₆ h₇
      h₈).2.1,
    (leastSquaresFlowEstimate N S start finish tube h₁ h₂ I B P h₃ h₄ Q₀ pB p₀ h₅ τ₀ μ kP kS h₆ h₇
      h₈).2.2 hq⟩

end WantedExt.Biology.LeastSquaresFlowEstimateWanted
