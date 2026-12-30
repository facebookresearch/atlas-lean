/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.OptimalTransport.EntropicOT

open MeasureTheory MathlibExt.MeasureTheory.OptimalTransport.EntropicOT
open MathlibExt.Analysis.OptimalTransportWanted.Analysis (Couplings)
open scoped ENNReal NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

-- With zero cost, the product coupling has zero Kullback–Leibler divergence from itself, so the
-- entropic optimal transport cost vanishes.
example (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (ε : {ε : ℝ // 0 < ε}) :
    entropicOTCost μ ν ⟨fun _ => 0, measurable_const⟩ ε = 0 := by
  refine le_antisymm ?_ zero_le
  rw [entropicOTCost_eq]
  have hmem : (μ : Measure X).prod (ν : Measure Y) ∈ Couplings (μ : Measure X) (ν : Measure Y) :=
    ⟨inferInstance, Measure.fst_prod, Measure.snd_prod⟩
  refine (iInf₂_le _ hmem).trans ?_
  simp [InformationTheory.klDiv_self]

-- A constant cost is integrable against the product measure, so the cost is finite.
example (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (ε : {ε : ℝ // 0 < ε}) :
    entropicOTCost μ ν ⟨fun _ => 1, measurable_const⟩ ε < ∞ :=
  entropicOTCost_lt_top μ ν _ ε (integrable_const _)

-- The entropic cost is at most the transport cost of the product coupling.
example (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : {c : X × Y → ℝ≥0 // Measurable c}) (ε : {ε : ℝ // 0 < ε}) :
    entropicOTCost μ ν c ε ≤ ∫⁻ p, (c.1 p : ℝ≥0∞) ∂((μ : Measure X).prod (ν : Measure Y)) := by
  rw [entropicOTCost_eq]
  have hmem : (μ : Measure X).prod (ν : Measure Y) ∈ Couplings (μ : Measure X) (ν : Measure Y) :=
    ⟨inferInstance, Measure.fst_prod, Measure.snd_prod⟩
  refine (iInf₂_le _ hmem).trans ?_
  simp [InformationTheory.klDiv_self]
