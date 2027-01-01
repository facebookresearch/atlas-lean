/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FoodChainInvasion.Mixing

open MeasureTheory Filter Topology Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain
open FoodChainParams
open scoped NNReal

-- The common limit applies to arbitrary measurable events and arbitrary initial levels.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : FoodChainParams}
    {D : p.Driver P} {L : ℝ≥0} {r : ℝ} {B : State p → ℝ} (h : GeometricLimit D L r B)
    {S : Set (State p)} (hS : MeasurableSet S) :
    ∃ c : ℝ, ∀ z, Tendsto (fun n : ℕ => (D.law (n • L) z).real S) atTop (𝓝 c) := by
  obtain ⟨c, hc⟩ := h.approx S hS
  refine ⟨c, fun z => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (hc z)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.rate.1.le h.rate.2).const_mul (B z)
