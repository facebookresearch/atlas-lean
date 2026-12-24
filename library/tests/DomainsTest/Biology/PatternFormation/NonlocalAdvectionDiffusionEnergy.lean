/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.NonlocalAdvectionDiffusionEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests for the nonlocal advection–diffusion energy

The unit density and unit kernel on a one-dimensional unit torus give a positive
classical solution for one species. Its mass is one, its dissipation is zero, and the
energy is zero without interactions and one when the interaction coefficient is two.
-/

namespace DomainsTest.Biology.PatternFormation.NonlocalAdvectionDiffusionEnergy

open MeasureTheory Filter
open Domains.Biology.PatternFormation.NonlocalAdvectionDiffusionEnergy
open WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted

private def sides : Fin 1 → ℝ := fun _ => 1

private def kernel : Space 1 → ℝ := fun _ => 1

private def diffusion : Fin 1 → ℝ := fun _ => 1

private def profile : Space 1 → Fin 1 → ℝ := fun _ _ => 1

private def trajectory : ℝ → Space 1 → Fin 1 → ℝ := fun _ => profile

private theorem unitBox_volume : volume (periodBox sides) = 1 := by
  have h := (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
    ((measurableSet_Icc : MeasurableSet (Set.Icc (0 : Fin 1 → ℝ) sides)).nullMeasurableSet)
  have hs : WithLp.ofLp ⁻¹' Set.Icc (0 : Fin 1 → ℝ) sides = periodBox sides := by
    ext x
    simp [periodBox, Set.mem_Icc, Pi.le_def, forall_and]
  rw [hs, Real.volume_Icc_pi] at h
  simpa [sides] using h

example : IsDetectionKernel sides kernel := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ => zero_le_one,
    integrableOn_const (by simp [unitBox_volume]), ?_⟩
  simp [kernel, Measure.real_def, unitBox_volume]

example : (∫ x in periodBox sides, profile x 0) = 1 := by
  simp [profile, Measure.real_def, unitBox_volume]

example : HasInitialL1Trace sides trajectory := by
  intro i
  refine ⟨integrableOn_const (by simp [unitBox_volume]), ?_⟩
  simp [trajectory, profile]

example (γ : Matrix (Fin 1) (Fin 1) ℝ) :
    IsPositiveClassicalTrajectory sides kernel diffusion γ trajectory := by
  refine ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => zero_lt_one⟩,
    contDiffOn_const, fun _ _ _ => contDiff_const, ?_⟩
  intro t _ x i
  have hc : torusConvolution sides kernel (fun _ => (1 : ℂ)) =
      fun _ => ∫ y in periodBox sides, (kernel y : ℂ) * (1 : ℂ) := rfl
  have hr : nonlinearRHS sides kernel diffusion γ (fun y j => (trajectory t y j : ℂ)) x i = 0 := by
    simp [nonlinearRHS, trajectory, profile, hc]
  rw [hr]
  exact hasDerivAt_const t (1 : ℂ)

example : interactionEnergy sides kernel diffusion (0 : Matrix (Fin 1) (Fin 1) ℝ) profile = 0 := by
  simp [interactionEnergy, profile, interactionPotential]

example : interactionEnergy sides kernel diffusion (fun _ _ => 2) profile = 1 := by
  simp [interactionEnergy, interactionPotential, profile, torusConvolution, kernel,
    Measure.real_def, unitBox_volume]

example (γ : Matrix (Fin 1) (Fin 1) ℝ) :
    energyDissipation sides kernel diffusion γ profile = 0 := by
  have h (i : Fin 1) : (fun y => chemicalPotential sides kernel diffusion γ profile y i) =
      fun _ => ∑ j, γ i j * (∫ y in periodBox sides, (kernel y : ℂ) * (1 : ℂ)).re := by
    simp [chemicalPotential, interactionPotential, torusConvolution, profile]
  simp [energyDissipation, h]

end DomainsTest.Biology.PatternFormation.NonlocalAdvectionDiffusionEnergy
