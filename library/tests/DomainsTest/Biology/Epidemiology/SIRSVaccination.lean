/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRSVaccination
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for pointwise SIRS vaccination with a quadratic running cost -/

open Domains.Biology.Epidemiology.SIRSVaccination Set

example : drift 6 1 1 (1 / 2, 1 / 4) (1 / 2) = (-3 / 4, 1 / 2) := by
  norm_num [drift]

-- The interior minimizer is independent of the infected costate.
example (pᵢ : ℝ) :
    ∃! u, u ∈ Icc (0 : ℝ) 1 ∧
      IsMinOn (hamiltonianAt 6 1 1 (fun _ w => w ^ 2) (1 / 2, 1 / 4) (2, pᵢ)) (Icc 0 1) u := by
  simp only [isMinOn_hamiltonianAt_iff]
  exact existsUnique_vaccinationRate (C := fun _ w => w ^ 2) (x := (1 / 2, 1 / 4))
    zero_le_one (continuousOn_pow 2)
    ((strictConvexOn_pow le_rfl).subset Icc_subset_Ici_self (convex_Icc _ _)) 2

example : hamiltonian 6 1 1 (fun _ w => w ^ 2) (1 / 2, 1 / 4) (2, -3) 1 = -11 / 4 := by
  have hmin : IsMinOn (fun w : ℝ => w ^ 2 - w * (1 / 2) * 2) (Icc 0 1) (1 / 2) := by
    refine isMinOn_iff.mpr fun w _ => ?_
    nlinarith [sq_nonneg (w - 1 / 2)]
  rw [hamiltonian_eq_of_isMinOn 6 1 1 (2, -3) (u := 1 / 2) (by norm_num) hmin]
  norm_num [hamiltonianAt, drift]

-- A zero upper bound allows only the control zero, even with positive susceptible costate.
example : hamiltonian 6 1 1 (fun _ w => w ^ 2) (1 / 2, 1 / 4) (2, -3) 0 = -5 / 2 := by
  rw [hamiltonian_eq_of_isMinOn 6 1 1 (2, -3) (u := 0) (by simp) (by simp [isMinOn_iff])]
  norm_num [hamiltonianAt, drift]
