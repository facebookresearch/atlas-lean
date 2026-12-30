/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.VortexMoments
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Checks for the planar impulse and its moment

Changing vorticity at one point can change the integrand there without changing the impulse.

## i. Overview

The velocity is zero on a single smooth piece, the entire plane. Take a representative of
its vorticity that is one at a single point and zero elsewhere. This checks the almost
everywhere convention without introducing a point mass.

## ii. Key results

The examples check the direction of the integrand, the zero impulse of the stationary fluid,
and the factor of one half in the moment about the origin.

## iii. Table of contents

- A. A fluid at rest
- B. The moment about the origin

## iv. References

- `PhyslibExt.FluidDynamics.VortexMoments`
-/

open Set MeasureTheory FluidDynamics.VortexMoments

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-! ## A. A fluid at rest -/

/-- The zero velocity with one exceptional value of the vorticity. -/
private noncomputable def still (a : Plane) : Fluid := by
  classical
  let ζ : Plane → ℝ := fun x => if x = a then 1 else 0
  have hz : ζ =ᵐ[volume] (0 : Plane → ℝ) := by
    filter_upwards [(volume : Measure Plane).ae_ne a] with x hx
    simp [ζ, hx]
  refine { ρ := 1, density := one_pos, u := fun _ => 0, cont := continuous_const,
           smooth := ?_, decay := tendsto_const_nhds, incompressible := ?_, ζ := ζ,
           curl := ?_, bounded := ?_, support := ?_, strength := ?_ }
  · refine ⟨{univ}, locallyFinite_of_finite _, ?_, ?_, ?_⟩
    · exact Set.eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⟨univ, rfl⟩, mem_univ x⟩
    · rintro ⟨s, hs⟩
      obtain rfl := Set.mem_singleton_iff.mp hs
      exact ⟨by simp, contDiffOn_const⟩
    · exact fun s t h => (h (Subsingleton.elim s t)).elim
  · exact ae_of_all _ fun _ => ⟨differentiableAt_const _, by simp⟩
  · filter_upwards [hz] with x hx
    simp [hx]
  · refine ⟨1, fun x => ?_⟩
    by_cases h : x = a <;> simp [ζ, h]
  · refine ⟨‖a‖, fun x hx => ?_⟩
    have h : x = a := by
      by_contra h
      exact hx (by simp [ζ, h])
    simp [h, Metric.mem_closedBall]
  · exact ⟨Integrable.congr (by simp) hz.symm, (integral_congr_ae hz).trans (by simp)⟩

/-- The exceptional value fixes the two signs of the integrand. -/
example (a : Plane) : integrand (still a) a = ![a 1, -a 0] := by
  simp [integrand, still]

/-- A change on a singleton contributes no impulse. -/
example (a : Plane) : impulse (still a) = 0 := by
  have h : integrand (still a) =ᵐ[volume] (0 : Plane → Fin 2 → ℝ) := by
    filter_upwards [(volume : Measure Plane).ae_ne a] with x hx
    ext i
    fin_cases i <;> simp [integrand, still, hx]
  rw [impulse, integral_congr_ae h, integral_zero', smul_zero]

/-! ## B. The moment about the origin -/

/-- Twice the moment is minus the density times the squared-radius integral. -/
example (f : Fluid) : 2 * moment f = -f.ρ * ∫ x : Plane, ‖x‖ ^ 2 * f.ζ x := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  unfold moment
  ring
