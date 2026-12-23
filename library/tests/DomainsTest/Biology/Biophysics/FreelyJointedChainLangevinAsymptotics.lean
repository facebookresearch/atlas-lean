/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.FreelyJointedChainLangevinAsymptotics
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Tests for the force–extension limits of the freely jointed chain
-/

namespace DomainsTest.Biology.Biophysics.FreelyJointedChainLangevinAsymptotics

open WantedExt.Biology.Biophysics.FreelyJointedChainWanted Asymptotics Filter Topology

private noncomputable def direction : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private lemma direction_unit : ‖direction‖ = 1 := by simp [direction]

-- Two segments with ℓ = 3 and kB = T = 2 give reciprocal slopes 3/2 and 2/3.
example :
    (fun f => meanExtension 2 2 2 3 direction f - 3 / 2 * f) =O[𝓝 0] (fun f => f ^ 3) ∧
    (fun f => f - 2 / 3 * meanExtension 2 2 2 3 direction f) =O[𝓝 0]
      (fun f => meanExtension 2 2 2 3 direction f ^ 3) := by
  have h := langevin_asymptotics 2 2 2 3 (by norm_num) (by norm_num) (by norm_num)
    direction direction_unit
  constructor
  · apply h.2.1.congr_left
    intro f
    push_cast
    ring
  · apply (h.2.2.1 (by decide)).congr_left
    intro f
    push_cast
    ring

-- The forward estimate does not require a positive segment count.
example : (fun f => meanExtension 0 1 1 1 direction f) =O[𝓝 0] (fun f => f ^ 3) := by
  simpa using (langevin_asymptotics 0 1 1 1 zero_lt_one zero_lt_one zero_lt_one
    direction direction_unit).2.1

-- The deficit from saturation has leading coefficient one.
example : Tendsto (fun x => x * (1 - langevin x)) atTop (𝓝 1) := by
  have h := (langevin_asymptotics 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one
    direction direction_unit).2.2.2
  have hlim := (isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [hx.ne'])).mp h
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  rw [sub_zero] at hsub
  apply hsub.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne']
  ring

end DomainsTest.Biology.Biophysics.FreelyJointedChainLangevinAsymptotics
