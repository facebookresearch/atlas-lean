/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HospitalColonization
import Mathlib.Tactic.NormNum

/-! Tests for the chemostat hospital colonization model with infection-control spending. -/

open Domains.Biology.Epidemiology.HospitalColonization
open Set
open scoped NNReal

namespace DomainsTest.Biology.Epidemiology.HospitalColonization

-- Without spending the transmission rate is `a`.
example : transmissionRate 4 1 0 = 4 := by
  rw [transmissionRate_def]
  norm_num

-- With discharge rate 1, half of the admissions colonized, no clearance and transmission rate 1,
-- the equilibrium is `√2 / 2`.
example : equilibrium 1 (1 / 2) 0 ⟨1, one_pos⟩ = Real.sqrt 2 / 2 := by
  rw [equilibrium_def]
  norm_num

-- With no colonized admissions, discharge rate 1, no clearance and `β = 4`, so that `R₀ = 4`, the
-- equilibrium is `1 - 1 / 4`.
example : equilibrium 1 0 0 ⟨transmissionRate 4 1 0, transmissionRate_pos four_pos 1 0⟩ =
    3 / 4 := by
  have h := (chemostat_hospital_colonization (σ := 1) (κ := 0) (γ := 0) (a := 4) (b := 1)
    one_pos one_pos four_pos one_pos).2.1 rfl 0
  have h2 : equilibrium 1 0 0 ⟨transmissionRate 4 1 0, transmissionRate_pos four_pos 1 0⟩ =
      max 0 (1 - 1 / (transmissionRate 4 1 0 / (((1 : ℝ≥0) : ℝ) + ((0 : ℝ≥0) : ℝ)))) :=
    h.2.1
  rw [h2, transmissionRate_def]
  norm_num

-- The constant trajectory at the equilibrium solves the equation, so the convergence statements
-- concern actual solutions.
example : IsSolution ((1 : ℝ≥0) : ℝ) ((1 / 2 : ℝ≥0) : ℝ) ((0 : ℝ≥0) : ℝ) (transmissionRate 1 1 0)
    (fun _ => equilibrium 1 (1 / 2) 0
      ⟨transmissionRate 1 1 0, transmissionRate_pos one_pos 1 0⟩) := by
  have h := (chemostat_hospital_colonization (σ := 1) (κ := 1 / 2) (γ := 0) (a := 1) (b := 1)
    one_pos (by norm_num) one_pos one_pos).1 (by norm_num) 0
  have h2 : colonizationRate ((1 : ℝ≥0) : ℝ) ((1 / 2 : ℝ≥0) : ℝ) ((0 : ℝ≥0) : ℝ)
      (transmissionRate 1 1 0)
      (equilibrium 1 (1 / 2) 0 ⟨transmissionRate 1 1 0, transmissionRate_pos one_pos 1 0⟩) = 0 :=
    h.2.1
  rw [isSolution_iff]
  intro t _
  rw [h2]
  exact hasDerivWithinAt_const _ _ _

-- Spending does not raise the equilibrium.
example : equilibrium 1 (1 / 2) 0 ⟨transmissionRate 1 1 1, transmissionRate_pos one_pos 1 1⟩ ≤
    equilibrium 1 (1 / 2) 0 ⟨transmissionRate 1 1 0, transmissionRate_pos one_pos 1 0⟩ :=
  (chemostat_hospital_colonization (σ := 1) (κ := 1 / 2) (γ := 0) (a := 1) (b := 1) one_pos
    (by norm_num) one_pos one_pos).2.2.1 zero_le_one

end DomainsTest.Biology.Epidemiology.HospitalColonization
