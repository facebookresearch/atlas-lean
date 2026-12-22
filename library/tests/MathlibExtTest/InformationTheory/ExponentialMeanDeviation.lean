/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExponentialMeanDeviation

open InformationTheory ProbabilityTheory MeasureTheory Real Finset

-- With one sample and threshold two, the Erlang tail reduces to exp(-2).
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X P) (hl : ∀ i, HasLaw (X i) (expMeasure 1) P) :
    P.real {ω | 2 ≤ X 0 ω} = exp (-2) := by
  have h := (exponential_mean_deviation X hi hl 2 (by norm_num)).1 1 (by decide)
  simpa using h
