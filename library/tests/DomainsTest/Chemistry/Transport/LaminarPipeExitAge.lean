/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Transport.LaminarPipeExitAge

/-! # Cutoff and weighting checks for the laminar pipe -/

open MeasureTheory ProbabilityTheory Set FlowCoordinateBernoulli

-- At the first arrival the axis carries zero mass. By one residence time, three
-- quarters of the flow has exited, although only half the area has done so.
example :
    let u := fun r : ℝ => pipePoiseuilleVelocity 8 1 1 (crossSectionPoint 0 (r, 0)) 2
    let T := fun r : ℝ => 2 / u r
    let A : Measure ℝ := (volume.restrict (Ico 0 1)).withDensity
      (fun r => ENNReal.ofReal (2 * r))
    let P : Measure ℝ := (volume.restrict (Ico 0 1)).withDensity
      (fun r => ENNReal.ofReal (u r * 2 * r))
    cdf (P.map T) 1 = 0 ∧ cdf (P.map T) 2 = 3 / 4 ∧ cdf (A.map T) 2 = 1 / 2 := by
  intro u T A P
  have hU : pipeMeanVelocity 8 1 1 0 = 1 := by
    rw [pipeMeanVelocity_eq one_pos one_pos]
    norm_num
  obtain ⟨_, _, _, _, _, _, _, ⟨hp, _⟩, _, _, _, _, _, _, _, _, _, ⟨_, hf, _, _⟩,
      ⟨_, ha⟩, _⟩ := WantedExt.Chemistry.laminarPipe_exitAge 8 1 2 0 one_pos one_pos two_pos
    one_pos hU
  rw [hp] at hf
  have h1 := congrFun hf 1
  have h2 := congrFun hf 2
  have h3 := congrFun ha 2
  norm_num only [one_pow, mul_one, div_one] at h1 h2 h3
  change cdf (P.map T) 1 = _ at h1
  change cdf (P.map T) 2 = _ at h2
  change cdf (A.map T) 2 = _ at h3
  rw [h1, h2, h3]
  norm_num
