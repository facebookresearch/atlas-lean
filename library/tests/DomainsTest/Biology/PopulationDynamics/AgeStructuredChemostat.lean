/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.PopulationDynamics.AgeStructuredChemostat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section

-- On the unit interval the two exponential factors in the viability integral cancel.
private def unitModel : AgeStructuredChemostat where
  A := 1
  μ := fun _ => 0
  k := Real.exp
  p := fun _ => 1
  Dstar := 1
  age_pos := zero_lt_one
  continuous_μ := continuousOn_const
  nonneg_μ := fun _ _ => le_rfl
  continuous_k := Real.continuous_exp.continuousOn
  nonneg_k := fun a _ => (Real.exp_pos a).le
  smooth_p := contDiffOn_const
  nonneg_p := fun _ _ => zero_le_one
  mass_pos := by simp
  dilution_pos := zero_lt_one
  viability := by simp [← Real.exp_add]

example (t : ℝ) : unitModel.IsSolutionAt (fun _ => unitModel.equilibrium 1)
    (fun _ => 1) (fun _ => 0) t :=
  unitModel.equilibrium_isSolutionAt zero_lt_one t

example (k₁ k₂ : ℝ) :
    let y := unitModel.output (unitModel.equilibrium 1)
    0 < y ∧ unitModel.outputFeedback k₁ k₂ y 1 y = 0 := by
  have h := unitModel.equilibrium_output_pos zero_lt_one
  exact ⟨h, unitModel.outputFeedback_at_reference k₁ k₂ h⟩

-- At constant output with balanced boundary term only the error term remains.
example (S : AgeStructuredChemostat) (g : ℝ → ℝ) (k₁ k₂ D : ℝ) (hy : 0 < S.output g)
    (hB : S.boundaryCorrection g = -D * S.output g) :
    S.backstepping k₁ k₂ (S.output g) D g = -k₂ * (D - S.Dstar) := by
  rw [AgeStructuredChemostat.backstepping.eq_def, AgeStructuredChemostat.dilutionError.eq_def,
    hB, div_self hy.ne', Real.log_one, mul_zero, add_zero]
  field_simp
  ring
