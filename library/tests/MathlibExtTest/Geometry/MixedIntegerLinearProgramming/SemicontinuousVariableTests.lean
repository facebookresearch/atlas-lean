/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MixedIntegerLinearProgramming.SemicontinuousVariable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for `binary_formulation_semicontinuous_variable`. -/

open MathlibExt.Geometry MathlibExt.Geometry.MixedIntegerLinearProgram

private abbrev semiMILP (a b : ℝ) (c : Fin 2 → ℝ) : MixedIntegerLinearProgram 2 3 :=
  { relaxation := { c := c, b := ![0, 0, 1], A := !![-1, a; 1, -b; 0, 1] }
    integralCoordinates := {1} }

-- Concrete interval [2, 5]: 0, endpoints 2 and 5, and interior 3.5 are in the MILP projection.
example : (0 : ℝ) ∈ (fun v : Fin 2 → ℝ ↦ v 0) '' (semiMILP 2 5 ![1, -10]).feasible ∧
    (2 : ℝ) ∈ (fun v : Fin 2 → ℝ ↦ v 0) '' (semiMILP 2 5 ![1, -10]).feasible ∧
    (7 / 2 : ℝ) ∈ (fun v : Fin 2 → ℝ ↦ v 0) '' (semiMILP 2 5 ![1, -10]).feasible ∧
    (5 : ℝ) ∈ (fun v : Fin 2 → ℝ ↦ v 0) '' (semiMILP 2 5 ![1, -10]).feasible := by
  rw [(binary_formulation_semicontinuous_variable (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 5)).2 ![1, -10]]
  refine ⟨by simp, ?_, ?_, ?_⟩ <;> right <;> constructor <;> norm_num

-- Gap point 1 ∈ (0, 2), negative point -1, and point 6 > 5 are excluded from the projection.
example : (1 : ℝ) ∉ (fun v : Fin 2 → ℝ ↦ v 0) '' (semiMILP 2 5 ![-3, 7]).feasible ∧
    (-1 : ℝ) ∉ (fun v : Fin 2 → ℝ ↦ v 0) '' (semiMILP 2 5 ![-3, 7]).feasible ∧
    (6 : ℝ) ∉ (fun v : Fin 2 → ℝ ↦ v 0) '' (semiMILP 2 5 ![-3, 7]).feasible := by
  rw [(binary_formulation_semicontinuous_variable (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 5)).2 ![-3, 7]]
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc, not_or, not_and_or, not_le]
  norm_num

-- Binary formulation statement 1 on the same interval [2, 5].
example : (∃ z ∈ ({0, 1} : Set ℝ), 2 * z ≤ (3 : ℝ) ∧ (3 : ℝ) ≤ 5 * z) ∧
    ¬(∃ z ∈ ({0, 1} : Set ℝ), 2 * z ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 5 * z) := by
  have h1 := (binary_formulation_semicontinuous_variable (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 5)).1
  rw [← h1 3, ← h1 1]
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · right; norm_num
  · rintro (h | ⟨h, _⟩) <;> norm_num at h

-- Degenerate interval a = b = 3: the semicontinuous domain is exactly {0, 3}.
example : (fun v : Fin 2 → ℝ ↦ v 0) '' (semiMILP 3 3 0).feasible = {0, 3} := by
  rw [(binary_formulation_semicontinuous_variable (by norm_num : (0 : ℝ) < 3) le_rfl).2 0]
  ext x
  simp [or_comm]

-- Negative-lower-bound counterexample: when a = -1 < 0 and b = 2, -1/2 belongs to {0} ∪ [-1, 2]
-- but cannot be a first coordinate of a standard-form feasible point (since x ≥ 0 is required).
example : (-1 / 2 : ℝ) ∈ ({0} ∪ Set.Icc (-1 : ℝ) 2 : Set ℝ) ∧
    (-1 / 2 : ℝ) ∉ (fun v : Fin 2 → ℝ ↦ v 0) '' (semiMILP (-1) 2 0).feasible := by
  constructor
  · right; norm_num
  · rintro ⟨v, ⟨⟨_, h0⟩, _⟩, hv⟩
    have hv0 : 0 ≤ v 0 := h0 0
    change v 0 = -1 / 2 at hv
    linarith
