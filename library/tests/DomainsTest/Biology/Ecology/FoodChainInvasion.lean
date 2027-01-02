/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FoodChainInvasion

open Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain
open WantedExt.Biology.StochasticLotkaVolterraFoodChainWanted
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {p : FoodChainParams} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin p.n → ℝ≥0 → Ω → ℝ}
    {X : State p → Ω → ℝ≥0 → State p}
    (hB : ∀ k, IsBrownianReal (B k) P) (hi : iIndepFun (fun k ω t => B k t ω) P)
    (hs : ∀ x, (∀ i, 0 < x i) → IsFoodChainSolution p B P (X x) x)
    {x : State p} (hx : ∀ i, 0 < x i)

include hB hi hs hx

-- Negative corrected prey growth forces all time averages to vanish.
example (hg : p.rateGrowth < 0) : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun t => p.timeAvg (X x) ω i t)
    atTop (𝓝 0) := by
  have hn : 0 < p.n := by have := p.hn; omega
  have h := (invasion_rate_classification p P B X hB hi hs).2.2 x hx
  simpa using (h.2 0 hn (.inl rfl) (by simpa [FoodChainParams.invasionRate] using hg)).2.2

-- Full persistence uses no nonsingularity condition on the covariance.
example (hr : 0 < p.invasionRate (p.n - 1) (by have := p.hn; omega)) :
    persistentInProb p X P p.n le_rfl :=
  (((invasion_rate_classification p P B X hB hi hs).2.2 x hx).1 hr).1
