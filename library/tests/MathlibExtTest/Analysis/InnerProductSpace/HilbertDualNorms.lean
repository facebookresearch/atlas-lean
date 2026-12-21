/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.HilbertDualNorms
import Mathlib.Analysis.InnerProductSpace.PiL2

open InnerProductSpace

-- The `ℓ¹` functional is strict even on a standard basis vector.
example : ∃ φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
    ‖φ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 1)‖ <
      ‖φ‖ * ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 1‖ := by
  obtain ⟨φ, hφ⟩ := HilbertDualNorms.exists_l1_functional_norm_apply_lt
  refine ⟨φ, hφ _ fun h ↦ ?_⟩
  have := congrArg (fun g : lp (fun _ : ℕ ↦ ℝ) 1 ↦ g 0) h
  simp at this

-- On the complex Hilbert space `ℂ²` no functional is strictly below its norm everywhere.
example (φ : StrongDual ℂ (EuclideanSpace ℂ (Fin 2))) :
    ∃ f : EuclideanSpace ℂ (Fin 2), f ≠ 0 ∧ ‖φ‖ * ‖f‖ ≤ ‖φ f‖ := by
  by_contra h
  push Not at h
  exact HilbertDualNorms.not_forall_norm_apply_lt φ h

-- A functional and its double satisfy the triangle equality, so the criterion aligns them.
example (φ : StrongDual ℂ (EuclideanSpace ℂ (Fin 2))) :
    (∃ c : ℂ, φ = c • ((2 : ℂ) • φ)) ∨ ∃ c : ℂ, (2 : ℂ) • φ = c • φ := by
  refine HilbertDualNorms.exists_smul_of_norm_add_eq ?_
  rw [show φ + (2 : ℂ) • φ = (3 : ℂ) • φ by module, norm_smul, norm_smul]
  norm_num
  ring

-- For the max norm on `ℝ²` the triangle equality does not force alignment.
example : ∃ φ ψ : StrongDual ℝ (ℝ × ℝ), ‖φ + ψ‖ = ‖φ‖ + ‖ψ‖ ∧ ¬ ∃ c : ℝ, φ = c • ψ := by
  obtain ⟨φ, ψ, h, h₁, -⟩ := HilbertDualNorms.exists_norm_add_eq_not_smul
  exact ⟨φ, ψ, h, h₁⟩
