/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.ForcedVortex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Test for the free surface of a forced vortex

With density `1`, angular velocity `-2` and gravity `2`, the pressure level `2` passes
through the axis at height `-1`. Its component there has unit quadratic coefficient.
-/

open FlowCoordinateBernoulli FluidDynamics Space Filter Topology

namespace PhyslibExtTest.FluidDynamics.ForcedVortex

example : ∀ x ∈ connectedComponentIn {x | rotPressure 1 (-2) 2 x = 2} (⟨![0, 0, -1]⟩ : Space),
    x 2 = -1 + (x 0 ^ 2 + x 1 ^ 2) := by
  let q := rotPressure 1 (-2) 2
  let D := {x | 2 < q x}
  let b : Space := ⟨![0, 0, -1]⟩
  let S := connectedComponentIn {x | q x = 2} b
  have hb : b ∈ {x | q x = 2} := by norm_num [q, rotPressure, b]
  have hS : IsConnected S := isConnected_connectedComponentIn_iff.mpr hb
  have hq : Differentiable ℝ q := by unfold q rotPressure; fun_prop
  have hD : IsOpen D := isOpen_lt continuous_const hq.continuous
  have hfree : ∀ x ∈ S, ∃ y ∈ D, x ∈ frontier (connectedComponentIn D y) ∧
      Tendsto q (𝓝[connectedComponentIn D y] x) (𝓝 2) := by
    intro x hx
    have hxq : q x = 2 := connectedComponentIn_subset {x | q x = 2} b hx
    -- The vertical ray below each surface point lies in a single liquid component.
    let f : ℝ → Space := fun s => x - s • basis 2
    have hf : Continuous f := by unfold f; fun_prop
    have hfD : Set.MapsTo f (Set.Ioi 0) D := by
      intro s hs
      have he : q (f s) = q x + 2 * s := by
        simp [q, rotPressure, f, basis_apply]
        ring
      change 2 < q (f s)
      rw [he, hxq]
      exact lt_add_of_pos_right _ (mul_pos two_pos hs)
    have h1 : (1 : ℝ) ∈ Set.Ioi 0 := zero_lt_one
    refine ⟨f 1, hfD h1, ⟨?_, ?_⟩, ?_⟩
    · have hsub := (isPreconnected_Ioi.image f hf.continuousOn).subset_connectedComponentIn
        (Set.mem_image_of_mem f h1) hfD.image_subset
      have hzero : (0 : ℝ) ∈ closure (Set.Ioi 0) := by simp
      simpa only [f, zero_smul, sub_zero] using
        closure_mono hsub (mem_closure_image hf.continuousAt hzero)
    · intro h
      exact hxq.not_gt (connectedComponentIn_subset D (f 1) (interior_subset h))
    · rw [← hxq]
      exact hq.continuous.continuousWithinAt
  obtain ⟨_, C, hC⟩ := forced_vortex_free_surface (Ω := -2) (g := 2) zero_lt_one
    (by norm_num) two_pos hD hq.differentiableOn (by
      intro x _
      have h := rotFlow_euler 1 (-2) 2
      have he := h.2.1 ⟨0⟩ x
      rw [CauchyFlow.matrixDiv_stress_eq_neg_grad_pressure_of_is_inviscid 3 _ _ h.2.2,
        Pi.neg_apply] at he
      simp only [FluidFlow.momentumDensity, rotFlow, Time.deriv_const, zero_add] at he
      exact he) hS hfree
  have haxis : -1 = C := by simpa [b] using hC b (mem_connectedComponentIn hb)
  intro x hx
  rw [hC x hx, ← haxis]
  ring

end PhyslibExtTest.FluidDynamics.ForcedVortex
