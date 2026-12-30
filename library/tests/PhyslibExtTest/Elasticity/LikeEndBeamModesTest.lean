/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Elasticity.LikeEndBeamModes
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Checks for beams with matching ends

## i. Overview

Test the interior equation and distinguish the two boundary conditions on a unit beam.

## ii. Key examples

A shape equal to one on the beam is a free mode at zero, regardless of its extension.
Values outside the beam cannot by themselves witness nontriviality.

## iii. Table of contents

- A. Constant displacement and free ends
- B. Excluded profiles and parameters

## iv. References

- `PhyslibExt.Elasticity.LikeEndBeamModes`
-/

open BeamModes Set
open scoped Topology

/-! ## A. Constant displacement and free ends -/

example (t : ℝ) : SatisfiesBeamEquation 1 1 (fun _ _ => 1) t := by
  refine ⟨zero_lt_one, zero_lt_one, fun x _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact Filter.Eventually.of_forall fun _ => differentiableAt_const _
  · rw [deriv_const']; exact differentiableAt_const _
  · exact fun n _ => contDiff_const.differentiable_iteratedDeriv' n x
  · simp [iteratedDeriv_const]

-- The first time derivative must exist near t, not just at t.
example {L K t x : ℝ} {u : ℝ → ℝ → ℝ} (h : SatisfiesBeamEquation L K u t)
    (hx : x ∈ Ioo 0 L) : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (u x) s :=
  (h.2.2 x hx).1

-- The extension need not even be continuous across the endpoints.
example (X : ℝ → ℝ) (h : EqOn X (fun _ => 1) (Icc 0 1)) : IsSpatialMode .free 1 0 X := by
  have traces (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : BeamEnd.free.HoldsAt 1 X x := by
    simp [BeamEnd.HoldsAt, iteratedDerivWithin_congr (n := 2) h hx,
      iteratedDerivWithin_congr (n := 3) h hx, iteratedDerivWithin_const]
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  refine ⟨zero_lt_one, contDiffOn_const.congr (fun _ hx => h hx),
    ⟨0, h₀, by rw [h h₀]; exact one_ne_zero⟩, ?_, traces 0 h₀,
    traces 1 (right_mem_Icc.mpr zero_le_one)⟩
  intro x hx
  have heq : X =ᶠ[𝓝 x] (fun _ => 1) := Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) h
  simp [heq.iteratedDeriv_eq, iteratedDeriv_const]

example : IsSpatialEigenvalue .free 1 0 := by
  refine ⟨fun _ => 1, zero_lt_one, contDiffOn_const,
    ⟨0, left_mem_Icc.mpr zero_le_one, one_ne_zero⟩, ?_, ?_, ?_⟩ <;>
    simp [BeamEnd.HoldsAt, iteratedDerivWithin_const, iteratedDeriv_const]

/-! ## B. Excluded profiles and parameters -/

example (X : ℝ → ℝ) (h : EqOn X 0 (Icc 0 1)) (μ : ℝ) : ¬ IsSpatialMode .free 1 μ X := by
  intro hm
  obtain ⟨x, hx, hne⟩ := hm.nonzero
  exact hne (h hx)

-- The value of the identity vanishes at the left clamp but its slope does not.
example : ¬ BeamEnd.clamped.HoldsAt 1 id 0 := by
  intro h
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 0 (left_mem_Icc.mpr zero_le_one)
  exact one_ne_zero ((derivWithin_id _ _ hu).symm.trans h.2)

example : ¬ IsSpatialMode .clamped 1 0 (fun _ => 1) := fun h => one_ne_zero h.right.1

example (bc : BeamEnd) (μ : ℝ) : ¬ IsSpatialEigenvalue bc 0 μ := by
  rintro ⟨_, h⟩
  exact (lt_irrefl _) h.span_pos

example (u : ℝ → ℝ → ℝ) (t : ℝ) : ¬ SatisfiesBeamEquation 1 0 u t :=
  fun h => (lt_irrefl _) h.2.1
