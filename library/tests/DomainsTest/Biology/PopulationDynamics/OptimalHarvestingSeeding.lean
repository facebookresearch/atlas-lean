/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.OptimalHarvestingSeeding
import Mathlib.Tactic.NormNum

/-! # Checks for the bounded harvesting and seeding Hamiltonian -/

open OptimalHarvestingSeeding

-- Asymmetric caps distinguish the two signs; equality chooses inaction at either price.
example : thresholdRate 2 5 3 7 1 = -2 ∧ thresholdRate 2 5 3 7 9 = 5 ∧
    thresholdRate 2 5 3 7 3 = 0 ∧ thresholdRate 2 5 3 7 7 = 0 := by
  norm_num [thresholdRate]

-- The selection is not the only optimum at a tie.
example : controlTerm 3 7 3 (-1) = controlTerm 3 7 3 0 ∧
    controlTerm 3 7 7 4 = controlTerm 3 7 7 0 := by
  norm_num [controlTerm]

-- Both trading directions can occur at once for different species.
example : (∑ i : Fin 2, controlTerm 3 7 (if i = 0 then 1 else 9)
    (thresholdRate 2 5 3 7 (if i = 0 then 1 else 9))) = 14 := by
  norm_num [Fin.sum_univ_two, thresholdRate, controlTerm]

-- For a constant test only the discount and the harvest price survive.
example : hjbResidual (fun _ _ => 0) (fun _ _ _ => 0) 3 (fun _ => 2)
    (fun _ => 5) (fun _ _ => 4) (fun _ _ => 7) (fun _ => 2) (0 : Fin 1 → ℝ) = 2 := by
  norm_num [hjbResidual, Fin.sum_univ_one]

open MeasureTheory
open scoped NNReal

-- A zero seeding cap allows the zero cumulative control, including at the initial time.
example {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 m) :
    HasRateCap P F (0 : Fin 2 → ℝ) (fun _ _ => 0) := by
  refine ⟨fun _ _ => 0, adapted_const F _, Filter.Eventually.of_forall fun _ t => ?_⟩
  refine ⟨⟨le_rfl, le_rfl⟩, fun _ => ?_⟩
  simp

-- With zero seeding the drift (x₂, 0) would produce (t, 1) from (0, 1), violating absorption.
example : ¬ NoSpontaneousRepopulation 0
    (fun (t : ℝ≥0) (i : Fin 2) => if i = 0 then (t : ℝ) else 1) := by
  intro h
  have h' := h 0 0 1 zero_le_one (by norm_num) rfl
  norm_num at h'

-- Seeding only the second species does not license revival of the first.
example : ¬ NoSpontaneousRepopulation
    (fun (t : ℝ≥0) (i : Fin 2) => if i = 0 then 0 else (t : ℝ))
    (fun (t : ℝ≥0) (i : Fin 2) => if i = 0 then (t : ℝ) else 1) := by
  intro h
  have h' := h 0 0 1 zero_le_one (by norm_num) (by norm_num)
  norm_num at h'

-- Repopulation by seeding the extinct species itself is allowed.
example (z : ℝ≥0 → Fin 2 → ℝ) : NoSpontaneousRepopulation z z := by
  intro i s t _ hs hz
  exact hz.trans hs
