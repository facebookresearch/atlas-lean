/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FoodChainInvasion.Noise

open Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain FoodChainParams MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : FoodChainParams} (D : p.Driver P)

-- Composition in either order gives the same law, including zero-length steps.
example (s t : ℝ≥0) (z : State p) :
    (D.law s z).bind (D.law t) = (D.law t z).bind (D.law s) := by
  rw [← D.law_add, ← D.law_add, add_comm]

example (z : State p) (S : Set (State p)) (hs : MeasurableSet S) (hz : z ∈ S) :
    D.law 0 z S = 1 := by
  simp [D.law_zero, Measure.dirac_apply' _ hs, hz]
