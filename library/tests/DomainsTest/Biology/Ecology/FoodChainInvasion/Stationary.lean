/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FoodChainInvasion.Stationary

open MeasureTheory Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain FoodChainParams

-- Two invariant probabilities agree without any assumption on their moments.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : FoodChainParams} (D : p.Driver P) (hc : p.InvasionCut p.n) (hp : p.cov.PosDef)
    (μ ν : Measure (State p)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ t, μ.bind (D.law t) = μ) (hn : ∀ t, ν.bind (D.law t) = ν) : μ = ν := by
  obtain ⟨_, _, _, hu, _⟩ := D.log_stationary hc hp
  exact (hu _ inferInstance hm).trans (hu _ inferInstance hn).symm
