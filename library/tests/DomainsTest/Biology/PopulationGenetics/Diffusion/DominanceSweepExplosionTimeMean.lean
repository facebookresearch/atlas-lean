/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepExplosionTimeMean

/-! Tests for integrability and the mean of the explosion time. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepExplosionTimeMean

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℝ≥0 → Ω → ℝ≥0∞}

-- The remaining lifetime after a deterministic observation time is integrable.
example (hY : IsExplodingSolution ℱ μ Y) (h0 : ∀ᵐ ω ∂μ, Y 0 ω = 0) (t : ℝ≥0) :
    Integrable (fun ω => max ((explosionTime Y ω : ℝ) - t) 0) μ :=
  ((explosionTime_mean Ω ℱ μ Y hY h0).1.sub (integrable_const (t : ℝ))).pos_part

example (hY : IsExplodingSolution ℱ μ Y) (h0 : ∀ᵐ ω ∂μ, Y 0 ω = 0) :
    0 < ∫ ω, (explosionTime Y ω : ℝ) ∂μ := by
  rw [(explosionTime_mean Ω ℱ μ Y hY h0).2]
  exact div_pos (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num)
    catalanConstant_mem_Icc.1)) (Real.sqrt_pos.2 Real.pi_pos)

end DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepExplosionTimeMean
