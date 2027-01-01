/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.TimeCompactness

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E mixedDeriv)
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

-- The time derivative may use the lower nutrient exponent and need not be square integrable.
example {T c : ℝ} (hT : 0 < T) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (F G : ℕ → ℝ → ℝ) (hF : ∀ n, IntegrableOn (F n) (Ioo 0 T))
    (hb : ∀ n, eLpNorm (G n) (5 / 4) (volume.restrict (Ioo 0 T)) ≤ C)
    (hweak : ∀ A : Set ℝ, MeasurableSet A →
      Tendsto (fun n => ∫ t in A, F n t ∂volume.restrict (Ioo 0 T)) atTop (𝓝 0))
    (h : ∀ n, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Iio T →
      -(∫ t in Ioo 0 T, deriv θ t * F n t) - θ 0 * c = ∫ t in Ioo 0 T, θ t * G n t) :
    Tendsto (fun n => ∫ t in Ioo 0 T, F n t ^ 2) atTop (𝓝 0) := by
  have hs : 1 < (5 / 4 : ℝ≥0∞) := by
    rw [← not_le, ENNReal.div_le_iff (by simp) (by simp)]
    norm_num
  have hfin : (5 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  simpa using scalar_time_compactness (f := fun _ => 0) hT hs hfin hC (integrable_zero _ _ _)
    hF hb (fun A hA => by simpa using hweak A hA) h

-- A smooth test that meets the boundary gives the required nutrient test and trace.
example (Ω : Set (E 3)) (hΩ : IsBoundedC3Domain Ω) {ζ : E 3 → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) :
    IsSobolevWitness 1 5 Ω ζ (fun m => mixedDeriv m ζ) ∧
    IsTraceOn 5 Ω ζ (fun m => mixedDeriv m ζ) ζ := by
  have := finite_surfaceMeasure hΩ
  refine ⟨smooth_witness Ω 5 hζ hc, hζ.continuous.memLp_of_hasCompactSupport hc,
    fun _ => ζ, fun _ => ⟨hζ, hc⟩, ?_, fun i => ?_, ?_⟩
  all_goals simp [Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.mixedDeriv_single]
