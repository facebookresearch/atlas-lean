/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.RefractoryMeanField
import Mathlib.Tactic.NormNum

/-!
# Tests for the refractory mean-field equations

One population with two neurons, unit weight, and unequal deactivation and recovery rates.
-/

noncomputable section

open Domains.Biology.Neuroscience.RefractoryMeanField
open WantedExt.Biology.WilsonCowanStabilityWanted (input)

private def exampleModel : Model 1 where
  size := fun _ => 2
  W := Matrix.of fun _ _ => 1
  Q := fun _ => 3 / 2
  α := fun _ => 1
  β := fun _ => 2
  γ := fun _ => 1
  F := fun _ x => max 0 x
  size_pos := by intro i; norm_num
  α_nonneg := by intro i; norm_num
  β_pos := by intro i; norm_num
  γ_pos := by intro i; norm_num
  F_nonneg := fun _ _ => le_max_left _ _
  F_mono := fun _ _ _ h => max_le_max le_rfl h

-- Both the population size and the external drive contribute to the activation rate.
example : exampleModel.activation (fun _ => 1 / 4) 0 = 2 := by
  norm_num [Model.activation, exampleModel, input, Fin.sum_univ_one, max_def]

-- The refractory nullcline meets the saturated face here. The field is not tangent.
example : let z : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ => 1 / 3, fun _ => 2 / 3)
    z ∈ domain 1 ∧ (exampleModel.field z).2 0 = 0 ∧
      (exampleModel.field z).1 0 = -2 / 3 ∧ exampleModel.reduced z.1 0 = -2 / 3 := by
  norm_num [domain, Model.field, Model.reduced, exampleModel]

-- Activity alone does not identify a full equilibrium: the refractory fraction matters.
example : exampleModel.field ((fun _ => 1 / 4), (fun _ => 1 / 2)) = 0 ∧
    exampleModel.field ((fun _ => 1 / 4), (fun _ => 0)) ≠ 0 := by
  rw [ne_eq, Model.field_eq_zero_iff, Model.field_eq_zero_iff]
  norm_num [funext_iff, Model.reduced, Model.activation, exampleModel, input, Fin.sum_univ_one,
    max_def]
