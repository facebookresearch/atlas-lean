/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LaplacePearsonRisk

open InformationTheory MeasureTheory ProbabilityTheory

-- Binomial marginals for two equally likely categories give a 1/(n+1) uniform risk bound.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (N : Bool → Ω → ℕ) (h : ∀ i, HasLaw (N i) (binomial n ⟨1/2, by constructor <;> norm_num⟩) μ)
    (tot : ∀ᵐ z ∂μ, ∑ i, N i z = n) :=
  (laplace_pearson_risk μ n (fun _ : Bool => ⟨1/2, by constructor <;> norm_num⟩)
    (by norm_num) N h tot).2
