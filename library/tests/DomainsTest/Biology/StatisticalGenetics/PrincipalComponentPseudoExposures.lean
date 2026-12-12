/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PrincipalComponentPseudoExposures
import Mathlib.Tactic.NormNum

/-!
# Checks for functional pseudo-exposures
-/

@[expose] public section

open MeasureTheory MendelianRandomization.TimeVarying
open scoped InnerProductSpace

private noncomputable abbrev unitTime := volume.restrict (Set.Icc (0 : ℝ) 1)

private noncomputable def flat (c : ℝ) : ExposureCurve 1 :=
  (memLp_const (μ := unitTime) (p := 2) c).toLp _

private theorem flat_ae (c : ℝ) : ⇑(flat c) =ᵐ[unitTime] fun _ => c :=
  (memLp_const (μ := unitTime) (p := 2) c).coeFn_toLp

-- On an interval of length one, the unit loading picks out the centered level, not the raw level.
example : pseudoExposure (fun _ : Unit => flat 1) (flat 2) (flat 5) () = 3 := by
  rw [pseudoExposure_eq_integral]
  calc
    _ = ∫ _t in Set.Icc (0 : ℝ) 1, (3 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [flat_ae 1, flat_ae 2, flat_ae 5] with t h₁ h₂ h₅
      rw [h₁, h₂, h₅]
      norm_num
    _ = _ := by norm_num [Real.volume_Icc, Measure.real]

-- If no directions are retained the omitted trajectory is the entire centered signal.
example {T : ℝ} (m x : ExposureCurve T) :
    omittedTrajectory (fun k : Fin 0 => Fin.elim0 k) m x = x - m := by
  simp [omittedTrajectory]

-- An orthogonal perturbation remains invisible even with a nonzero retained coefficient.
example {φ d : ExposureCurve 1} (hφ : ‖φ‖ = 1) (hd : ⟪φ, d⟫_ℝ = 0) :
    ⟪φ, (4 : ℝ) • φ + d⟫_ℝ = 4 := by
  have hv : Orthonormal ℝ (fun _ : Unit => φ) := orthonormal_subsingleton_iff.mpr (fun _ => hφ)
  simpa using effectCoordinates_reconstruction hv (fun _ => 4) (fun _ => hd) ()
