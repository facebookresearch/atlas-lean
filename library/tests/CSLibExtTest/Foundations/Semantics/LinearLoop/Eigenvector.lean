/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LinearLoop.Eigenvector
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! Boundary cases for eigenvector witnesses of homogeneous linear loops. -/

open HomogeneousLinearLoop

private abbrev shear : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
private abbrev second : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

private theorem second_apply (v : Fin 2 → ℝ) : second.mulVec v 0 = v 1 := by
  simp [second, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- The shear preserves the second coordinate, so (0,1) passes the guard at every iteration.
private theorem shear_runs : RunsForever shear second ![0, 1] := by
  intro k i
  rw [Subsingleton.elim i 0, second_apply]
  induction k with
  | zero => norm_num
  | succ k ih => simpa [pow_succ', mul_apply_eq_comp, Matrix.toLin'_apply, shear,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] using ih

-- Every eigenvector, unlike the running state, lies on the boundary of the guard.
private theorem shear_boundary {μ : ℝ} {v : Fin 2 → ℝ}
    (hv : Module.End.HasEigenvector shear.toLin' μ v) : second.mulVec v 0 = 0 := by
  rw [second_apply]
  have h₀ := congrFun hv.apply_eq_smul 0
  have h₁ := congrFun hv.apply_eq_smul 1
  simp [Matrix.toLin'_apply, shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
  by_contra hy
  have hμ : μ = 1 := mul_right_cancel₀ hy (by simpa using h₁.symm)
  exact hy (by simpa [hμ] using h₀)

example : ∃ (μ : ℝ) (v : Fin 2 → ℝ),
    0 < μ ∧ Module.End.HasEigenvector shear.toLin' μ v ∧ second.mulVec v 0 = 0 := by
  obtain ⟨μ, v, hμ, hv, _⟩ :=
    (nonterminating_eigenvector_witness shear second (by decide)).1 ⟨_, shear_runs⟩
  exact ⟨μ, v, hμ, hv, shear_boundary hv⟩

example : ¬ ∃ (μ : ℝ) (v : Fin 2 → ℝ),
    Module.End.HasEigenvector shear.toLin' μ v ∧ RunsForever shear second v := by
  rintro ⟨μ, v, hv, hr⟩
  have h := hr 0 0
  simp [shear_boundary hv] at h

private abbrev scalarGuard : Matrix (Fin 1) (Fin 1) ℝ := 1

-- In one dimension the identity guard is strict on every nonzero nonnegative vector.
example (A : Matrix (Fin 1) (Fin 1) ℝ) : Nonterminating A scalarGuard ↔
    ∃ (μ : ℝ) (v : Fin 1 → ℝ),
      Module.End.HasEigenvector A.toLin' μ v ∧ RunsForever A scalarGuard v := by
  apply (nonterminating_eigenvector_witness A scalarGuard (by decide)).2
  intro μ v _ hv h i
  simp only [scalarGuard, Matrix.one_mulVec] at h ⊢
  refine (h i).lt_of_ne fun hi => hv.2 ?_
  exact funext fun j => (Subsingleton.elim j i) ▸ hi.symm

-- A guard with no rows accepts even the all-zero orbit.
example : RunsForever (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 0) (Fin 1) ℝ) 0 :=
  fun _ i => Fin.elim0 i
