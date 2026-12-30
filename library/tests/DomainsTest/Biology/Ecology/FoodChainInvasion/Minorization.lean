/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FoodChainInvasion.Minorization

open MeasureTheory Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain FoodChainParams
open scoped NNReal

-- A common component gives a strictly positive lower bound on mass even at radius zero.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : FoodChainParams} (D : p.Driver P) (hp : p.cov.PosDef) {t : ℝ≥0} (ht : 0 < t) :
    ∃ ν : Measure (State p), 0 < ν Set.univ ∧ ν ≤ D.law t 0 := by
  obtain ⟨ν, hn, hl⟩ := D.common_measure hp ht (le_refl (0 : ℝ))
  exact ⟨ν, pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hn), hl 0 (by simp)⟩
