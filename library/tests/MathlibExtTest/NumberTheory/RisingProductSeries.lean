/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RisingProductSeries

open Filter
open MathlibExt.NumberTheory.RisingProductSeriesIrrationalErdosProblem270Wanted

-- The public definition uses the original index shift and product interval.
example (f : ℕ → ℕ) : risingProductSeries f =
    ∑' m : ℕ, 1 / ∏ i ∈ Finset.Ioc (m + 1) (m + 1 + f (m + 1)), (i : ℝ) := rfl

-- The refutation gives an actual rational sum with lengths tending to infinity.
example : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∃ q : ℚ, risingProductSeries f = (q : ℝ) := by
  by_contra h
  apply risingProductSeriesIrrational_refuted
  intro f hf hrat
  obtain ⟨q, hq⟩ := hrat
  exact h ⟨f, hf, q, hq.symm⟩
