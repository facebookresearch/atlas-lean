/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.HindmarshRoseModes
import Mathlib.Tactic.NormNum

open Domains.Biology.Neuroscience.HindmarshRoseModes
open UnitEdge
open scoped NNReal

namespace DomainsTest.Biology.Neuroscience.HindmarshRoseModes

-- The diffusively neutral mode is a genuine eigenfunction, not just the scalar zero.
private theorem homogeneous_diffusion (i : Fin 2) : diffusion network (RingHom.id ℝ) homogeneous.profile i = 0 := by
  simpa [homogeneous] using homogeneous.eigen i

-- The two rows of the unit edge give opposite responses to the same spatial perturbation.
private theorem alternating_diffusion : diffusion network (RingHom.id ℝ) alternating.profile 0 = -2 ∧
    diffusion network (RingHom.id ℝ) alternating.profile 1 = 2 := by
  constructor <;> rw [alternating.eigen] <;> norm_num [alternating]

-- Vary the current and delayed slow components independently. The voltage response at the
-- first vertex uses 4 (old slow variable), not 3 (present slow variable).
private noncomputable def perturbation : Fin 3 → Fin 2 → ℝ :=
  ![![1, -1], ![2, -2], ![3, -3]]

private theorem independent_lag : variation network params rest (RingHom.id ℝ) perturbation ![4, -4] 0 =
    ![-38/25, -24, -11/4] := by
  funext k
  fin_cases k <;> norm_num [variation, diffusion, network, params, rest, perturbation,
    Fin.sum_univ_two]

private theorem homogeneous_coefficients : coefficients params rest homogeneous.eigenvalue = (3/2, 9/4, 7/4) := by
  norm_num [coefficients, voltageShift, recoveryShift, params, rest, homogeneous]

-- A singular diagonal factor cannot be cancelled: when diffusion is absent and the two
-- recovery rates agree, -1 is a modal root even at positive delay.
private noncomputable def noDiff : Parameters :=
  { params with d₁ := 0, d₂ := 0, voltage_nonneg := le_rfl, recovery_nonneg := le_rfl }

private noncomputable def noDiffRest : Rest noDiff :=
  ⟨1, 0, 0, rest.voltage, rest.recovery, rest.slow⟩

private theorem singular_factor_exponent (τ : ℝ≥0) : IsExponent alternating noDiff noDiffRest τ (-1) := by
  apply (isExponent_iff _ _ _ _ _).mpr
  norm_num [recoveryShift, noDiff, params]

-- Zero amplitude solves the linear equations but is not by itself evidence of an exponent.
private theorem zero_amplitude (τ : ℝ≥0) (z : ℂ) : SolvesVariation network params rest τ (wave alternating z 0) := by
  rw [wave_solves_iff, Matrix.mulVec_zero]

private theorem nonzero_growing_wave : ∃ (x : ℝ) (b : Fin 3 → ℂ), 0 < x ∧ wave alternating x b 0 ≠ 0 ∧
    SolvesVariation network params rest 0 (wave alternating x b) := by
  obtain ⟨x, hx, b, hb, hs⟩ := spectral_contrast.2.2
  exact ⟨x, b, hx, wave_ne_zero _ _ hb, hs⟩

end DomainsTest.Biology.Neuroscience.HindmarshRoseModes
