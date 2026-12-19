/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.SeedLossBound
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import MathlibExt.MeasureTheory.Measure.Hausdorff.Circle

/-! On the unit disk the two perimeter bounds reduce to `μ` and `2μ / π`, respectively. -/

open MeasureTheory Metric Real
open scoped ENNReal
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn IsRadial)
open Domains.Biology.Ecology.SeedLoss
open WantedExt.Biology.SeedLossWanted (seedLossProb_le)

namespace DomainsTest.Biology.Ecology.SeedLossBound

private noncomputable abbrev disk := ball (0 : Rn 2) 1

private lemma disk_bounds {f : Rn 2 → ℝ} (hf : IsDispersalDensity f)
    (hμ : Integrable (fun x => ‖x‖ * f x) volume) :
    seedLossProb disk π f ≤ meanDispersalDist f ∧
      (IsRadial f → seedLossProb disk π f ≤ 2 * meanDispersalDist f / π) := by
  have hA : volume disk = ENNReal.ofReal π := by simp [disk, Rn]
  have hL : μH[1] (frontier disk) = ENNReal.ofReal (2 * π) := by
    rw [disk, frontier_ball _ one_ne_zero,
      hausdorffMeasure_sphere_of_finrank_eq_two (V := Rn 2) (by simp [Rn])]
    simp
  have h := seedLossProb_le disk isOpen_ball π (by rw [hA, ENNReal.toReal_ofReal pi_pos.le])
    (hA ▸ ENNReal.ofReal_lt_top) pi_pos (2 * π) (by rw [hL, ENNReal.toReal_ofReal (by positivity)])
    (hL ▸ ENNReal.ofReal_lt_top) f hf _ rfl hμ
  constructor
  · convert h.1 using 1; field_simp
  · intro hr
    convert h.2 hr using 1; field_simp

-- The first estimate does not assume rotational symmetry of the kernel.
example {f : Rn 2 → ℝ} (hf : IsDispersalDensity f) (hμ : Integrable (fun x => ‖x‖ * f x) volume) :
    seedLossProb disk π f ≤ meanDispersalDist f := (disk_bounds hf hμ).1

-- A uniform disk kernel realizes the hypotheses of the sharper bound.
example : let f := disk.indicator (fun _ => π⁻¹)
    seedLossProb disk π f ≤ 2 * meanDispersalDist f / π := by
  classical
  let f := disk.indicator (fun _ => π⁻¹)
  have hf : IsDispersalDensity f := by
    refine ⟨fun x => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr pi_pos.le) _,
      measurable_const.indicator measurableSet_ball,
      (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball, ?_⟩
    rw [show f = _ from rfl, integral_indicator_const _ measurableSet_ball]
    simp [Rn, measureReal_def, ENNReal.toReal_ofReal pi_pos.le, pi_ne_zero]
  have hμ : Integrable (fun x => ‖x‖ * f x) volume := by
    have hi : IntegrableOn (fun x : Rn 2 => ‖x‖ * π⁻¹) disk :=
      ((continuous_norm.mul continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Rn 2) 1)).mono_set ball_subset_closedBall
    convert hi.integrable_indicator measurableSet_ball using 1
    ext x
    by_cases hx : x ∈ disk <;> simp [f, Set.indicator, hx]
  apply (disk_bounds hf hμ).2
  intro x y hxy
  simp [f, disk, Set.indicator, mem_ball, hxy]

end DomainsTest.Biology.Ecology.SeedLossBound
