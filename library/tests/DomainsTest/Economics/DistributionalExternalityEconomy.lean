/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.DistributionalExternalityEconomy

/-!
# Tests for the distributional economy with consumption externalities

The inclusion of each `𝒟ₙ(τ)` into `𝒟(τ)` is continuous for the direct limit topology.
-/

open MeasureTheory Domains.Economics.DistributionalExternalityEconomy

/-- The inclusion `𝒟ₙ(τ) → 𝒟(τ)` is continuous. -/
private theorem continuous_boundedDistributions_inclusion {T : Type*} [MetricSpace T]
    [CompleteSpace T] [TopologicalSpace.SeparableSpace T] [MeasurableSpace T] [BorelSpace T]
    (τ : ProbabilityMeasure T) (L M n : ℕ) :
    Continuous
      (fun σ : boundedDistributions τ L M n => (⟨σ.1, σ.2.1⟩ : Distribution τ L M)) :=
  continuous_iSup_rng continuous_coinduced_rng
