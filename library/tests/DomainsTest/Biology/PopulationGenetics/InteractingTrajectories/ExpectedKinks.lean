/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.InteractingTrajectories.ExpectedKinks

/-! # Tests of the Poissonian kink bound -/

open MeasureTheory ProbabilityTheory
open Domains.Biology.PopulationGenetics.InteractingTrajectories
open WantedExt.Biology.PoissonianInteractingTrajectoriesWanted
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {r : ℝ≥0} (hr : 0 < r) (γ : Measure ℝ) [IsProbabilityMeasure γ] (hγ : γ (Set.Iic 0) = 0)
  (G A : ℕ → Ω → ℝ) (hG : ∀ i, HasLaw (G i) (expMeasure r) P) (hGind : iIndepFun G P)
  (hA : ∀ i, HasLaw (A i) γ P) (hAind : iIndepFun A P)
  (hGA : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P)

include hr hγ hG hGind hA hAind hGA

-- Measurability is not restricted to nonnegative horizons.
example : AEMeasurable (fun ω => (pitKinks G A (-1) ω : ℝ≥0∞)) P :=
  (pit_lintegral_kinks_le P hr γ hγ G A hG hGind hA hAind hGA).1 (-1)

-- The two conclusions together give integrability of the real count, including at zero.
example (T : ℝ) (hT : 0 ≤ T) : Integrable (fun ω => (pitKinks G A T ω : ℝ)) P := by
  obtain ⟨hm, C, hC⟩ := pit_lintegral_kinks_le P hr γ hγ G A hG hGind hA hAind hGA
  have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)) (hC T hT)
  simpa only [ENNReal.toReal_natCast] using integrable_toReal_of_lintegral_ne_top (hm T) hfin
