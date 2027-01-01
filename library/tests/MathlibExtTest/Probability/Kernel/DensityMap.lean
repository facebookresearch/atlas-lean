/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Kernel.DensityMap
import Mathlib.Probability.Kernel.Integral

/-!
# Tests for the action of Markov kernels on densities

The identity kernel acts as the identity, and a constant kernel spreads the total mass along the
density of its value.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.Kernel.DensityMap

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

example [SigmaFinite μ] (h : (Kernel.id : Kernel α α) ∘ₘ μ ≪ μ) (f : Lp ℝ 1 μ) :
    Kernel.id.densityMap h f = f := by
  refine L1.ext_of_forall_integral_mul_eq fun g hg hg1 => ?_
  rw [Kernel.integral_mul_densityMap _ h f hg hg1]
  simp_rw [Kernel.id_apply, integral_dirac' _ _ hg.stronglyMeasurable]

-- For a kernel with constant value `ρ`, the image of a density `f` depends only on its integral.
example [SigmaFinite ν] (ρ : Measure β) [IsProbabilityMeasure ρ]
    (h : Kernel.const α ρ ∘ₘ μ ≪ ν) (f : Lp ℝ 1 μ) {g : β → ℝ} (hg : Measurable g)
    (hg1 : ∀ y, |g y| ≤ 1) :
    ∫ y, g y * (Kernel.const α ρ).densityMap h f y ∂ν = (∫ y, g y ∂ρ) * ∫ x, f x ∂μ := by
  rw [Kernel.integral_mul_densityMap _ h f hg hg1]
  simp_rw [Kernel.const_apply, integral_const_mul]

-- Probability densities are mapped to probability densities.
example [SigmaFinite ν] (κ : Kernel α β) [IsMarkovKernel κ] (h : κ ∘ₘ μ ≪ ν) (f : Lp ℝ 1 μ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hf1 : ‖f‖ = 1) :
    (∀ᵐ y ∂ν, 0 ≤ κ.densityMap h f y) ∧ ‖κ.densityMap h f‖ = 1 :=
  ⟨κ.densityMap_nonneg h hf, (κ.norm_densityMap_of_nonneg h hf).trans hf1⟩

end MathlibExtTest.Probability.Kernel.DensityMap
