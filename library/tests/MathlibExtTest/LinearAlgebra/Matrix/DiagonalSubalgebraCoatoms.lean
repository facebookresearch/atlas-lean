/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.DiagonalSubalgebraCoatoms
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases

namespace Matrix.DiagonalCoatomTests

private abbrev Max (K : Type*) [Field K] (n : ℕ) :=
  {B : Subalgebra K (Matrix (Fin n) (Fin n) K) //
    (diagonalAlgHom (n := Fin n) (α := K) K).range ≤ B ∧ IsCoatom B}

example (K : Type*) [Field K] : Nat.card (Max K 2) = 2 ∧ Nat.card (Max K 3) = 6 :=
  ⟨natCard_coatom_subalgebras_containing_diagonal K (n := 2) (by decide),
    natCard_coatom_subalgebras_containing_diagonal K (n := 3) (by decide)⟩

-- The two proper cuts in dimension two distinguish upper from lower triangular matrices.
example (A : Matrix (Fin 2) (Fin 2) ℚ) :
    (A ∈ coordinateCutSubalgebra ℚ ({0} : Finset (Fin 2)) ↔ A 1 0 = 0) ∧
    (A ∈ coordinateCutSubalgebra ℚ ({1} : Finset (Fin 2)) ↔ A 0 1 = 0) := by
  simp [coordinateCutSubalgebra, Matrix.BlockTriangular, Fin.forall_fin_two]

-- In dimension three the upper triangular algebra is properly contained in the cut for {0}:
-- that cut also contains E₂₁. It is still proper because it excludes E₁₀.
example (K : Type*) [Field K] :
    ¬ IsCoatom (blockTriangularSubalgebra K K (id : Fin 3 → Fin 3)) := by
  let s : Finset (Fin 3) := {0}
  let C := coordinateCutSubalgebra K s
  let U := blockTriangularSubalgebra K K (id : Fin 3 → Fin 3)
  have hUC : U ≤ C := by
    intro A hA i j hji
    apply hA; change j < i
    change (if j ∈ s then 0 else 1 : ℕ) < (if i ∈ s then 0 else 1) at hji
    fin_cases i <;> fin_cases j <;> simp_all [s]
  have extra : single (2 : Fin 3) 1 (1 : K) ∈ C := blockTriangular_single (by decide) _
  have notU : single (2 : Fin 3) 1 (1 : K) ∉ U := fun h => (one_ne_zero : (1 : K) ≠ 0) (by
    simpa using h (i := 2) (j := 1) (by decide))
  have proper : C ≠ ⊤ := by
    intro he
    have h : single (1 : Fin 3) 0 (1 : K) ∈ C := by rw [he]; trivial
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using h (i := 1) (j := 0) (by decide))
  intro h
  exact proper (h.2 C (lt_of_le_not_ge hUC (fun hle => notU (hle extra))))

end Matrix.DiagonalCoatomTests
