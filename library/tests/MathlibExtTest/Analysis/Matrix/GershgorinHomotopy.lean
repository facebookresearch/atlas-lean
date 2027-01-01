/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.GershgorinHomotopy
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for closed Gerschgorin discs along the diagonal homotopy
-/

open Matrix Finset Metric

namespace GershgorinHomotopyTests

-- A single row has zero radius. Its block region still contains the center.
example :
    let A := !![(5 : ℂ)]
    (A.submatrix (Sigma.fst (β := fun _ : Fin 1 => Unit)) Sigma.fst).blockGershgorinRegion 0 =
      {5} := by
  intro A
  rw [blockGershgorinRegion_unit_eq_gershgorinDisc]
  simp [A, gershgorinDisc]

private noncomputable def swap : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

-- At the diagonal endpoint the original unit discs shrink to a point.
example : (AffineMap.lineMap (diagonal swap.diag) swap (0 : ℝ)).gershgorinDisc 0 = {0} := by
  have h := ((gershgorinDiscs_lineMap_diagonal swap).1 0 (by simp)).1 0
  unfold gershgorinDisc
  rw [h.1, h.2.2.1]
  simp [swap]

-- The first row has a nonreal center and one nonzero off-diagonal entry.
-- At the midpoint its radius is one half, while the first column has radius zero.
example :
    let A := !![Complex.I, Complex.I; 0, 1]
    (AffineMap.lineMap (diagonal A.diag) A (1 / 2 : ℝ)).gershgorinDisc 0 =
      closedBall Complex.I (1 / 2) := by
  intro A
  have h := ((gershgorinDiscs_lineMap_diagonal A).1 (1 / 2) (by norm_num)).1 0
  unfold gershgorinDisc
  rw [h.1, h.2.2.1]
  simp [A, sum_erase_eq_sub, Fin.sum_univ_two]

-- At t = 1 the eigenvalue 1 lies on the boundary of both original discs.
example : (1 : ℂ) ∈ ⋃ i, swap.gershgorinDisc i := by
  apply ((gershgorinDiscs_lineMap_diagonal swap).1 1 (by simp)).2
  rw [AffineMap.lineMap_apply_one]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, 1])
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [swap, mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    simpa using congrFun h 0

-- Two distinct diagonal entries give separated singleton discs.
example : ∃ η : ℝ, 0 < η ∧ ∀ u ∈ ({0} : Set ℂ), ∀ v ∈ ({1} : Set ℂ), η ≤ ‖u - v‖ := by
  let A := !![(0 : ℂ), 0; 0, 1]
  have h := (gershgorinDiscs_lineMap_diagonal A).2 {0} ⟨0, rfl⟩ ⟨1, by simp⟩
  have hc : ({0} : Set (Fin 2))ᶜ = {1} := by
    ext i
    fin_cases i <;> simp
  simp only [hc, Set.biUnion_singleton] at h
  simp [A, gershgorinDisc, sum_erase_eq_sub, Fin.sum_univ_two] at h
  simpa using h

end GershgorinHomotopyTests
