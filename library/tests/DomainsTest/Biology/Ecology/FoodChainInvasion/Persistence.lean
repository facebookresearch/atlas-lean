/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FoodChainInvasion.Persistence

open Filter MeasureTheory Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain FoodChainParams
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : FoodChainParams} (D : p.Driver P)

-- No rank assumption on the covariance is needed even for tightness of the full chain.
example (hc : p.InvasionCut p.n) (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z, ∀ᶠ t : ℝ≥0 in atTop,
      ENNReal.ofReal (1 - ε) ≤ D.law t z {y | ∀ i, |y i| ≤ R} := by
  obtain ⟨V, K, η, h⟩ := hc.block_control le_rfl
  simpa using D.tight h ε he
