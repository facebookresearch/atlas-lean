/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LinearProgrammingPhaseOne

/-!
# Tests for the Phase I auxiliary program

1. The entries of the constraint matrix and of the objective; the constraint matrix maps
   $(x, x^a)$ to $Ax + x^a$, and the objective takes the value $-\sum_i x^a_i$.
2. On every feasible solution, and in fact on every solution of $Ax + Ix^a = b$, the objective
   equals $-e^\top b + (e^\top A) x$, where $e$ is the vector of ones.
3. For $b \ge 0$ the artificial variables form a feasible basis: its basic coordinates are $b$
   and its basic solution is $x = 0$, $x^a = b$. The artificial basis is feasible exactly when
   $b \ge 0$, and an embedding of the rows into the columns alone need not be a basis.
-/

open Matrix MathlibExt.Analysis.Convex.LPPhaseOne MathlibExt.Combinatorics.SimplexDictionaryWanted

namespace MathlibExtTest.Analysis.Convex.LinearProgrammingPhaseOne

variable {m n : ℕ}

-- 1. The first `n` columns of the constraint matrix are those of `A`.
example (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (k : Fin n) :
    phaseOneMatrix A i (Fin.castAdd m k) = A i k := by
  simp [phaseOneMatrix]

-- 1. The last `m` columns of the constraint matrix are those of the identity matrix.
example (A : Matrix (Fin m) (Fin n) ℝ) (i k : Fin m) :
    phaseOneMatrix A i (Fin.natAdd n k) = (1 : Matrix (Fin m) (Fin m) ℝ) i k := by
  simp [phaseOneMatrix]

-- 1. The objective vector is `(0, -e)`.
example (k : Fin n) : phaseOneObjective n m (Fin.castAdd m k) = 0 := by
  simp [phaseOneObjective]

example (k : Fin m) : phaseOneObjective n m (Fin.natAdd n k) = -1 := by
  simp [phaseOneObjective]

-- 1. The constraint matrix maps `(x, xa)` to `A x + xa`.
example (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (xa : Fin m → ℝ) :
    phaseOneMatrix A *ᵥ Fin.append x xa = A *ᵥ x + xa := by
  funext i
  simp [phaseOneMatrix, mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply]

-- 1. The objective is the negated sum of the artificial variables.
example (x : Fin n → ℝ) (xa : Fin m → ℝ) :
    phaseOneObjective n m ⬝ᵥ Fin.append x xa = -∑ i, xa i := by
  simp [phaseOneObjective, dotProduct, Fin.sum_univ_add]

-- 2. On every feasible solution the objective equals `-eᵀ b + (eᵀ A) x`, and the identity holds
-- on every solution of `A x + I xa = b`.
example (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (xa : Fin m → ℝ)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hxa : 0 ≤ xa) (h : phaseOneMatrix A *ᵥ Fin.append x xa = b) :
    phaseOneObjective n m ⬝ᵥ Fin.append x xa = -(1 ⬝ᵥ b) + ((1 : Fin m → ℝ) ᵥ* A) ⬝ᵥ x :=
  phaseOneObjective_dotProduct_eq_of_feasible hb hx hxa h

example (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (xa : Fin m → ℝ)
    (h : phaseOneMatrix A *ᵥ Fin.append x xa = b) :
    phaseOneObjective n m ⬝ᵥ Fin.append x xa = -(1 ⬝ᵥ b) + ((1 : Fin m → ℝ) ᵥ* A) ⬝ᵥ x :=
  phaseOneObjective_dotProduct_eq h

-- 3. For `b ≥ 0` the artificial basis is feasible, with basic coordinates `b` and basic solution
-- `x = 0`, `xa = b`.
example (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (hb : 0 ≤ b) :
    ∃ (hfull : (phaseOneMatrix A).rank = m)
      (hB : IsUnit ((phaseOneMatrix A).submatrix id (artificialVariables n m)).det),
      IsFeasibleBasis (simplexDictionary m (n + m) (Nat.le_add_left m n) (phaseOneMatrix A) b
        (phaseOneObjective n m) hfull (artificialVariables n m) hB).val.1 := by
  obtain ⟨hfull, hB, -, h, -⟩ := exists_isFeasibleBasis_artificialVariables A hb
  exact ⟨hfull, hB, h⟩

example (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (hb : 0 ≤ b) :
    ∃ (hfull : (phaseOneMatrix A).rank = m)
      (hB : IsUnit ((phaseOneMatrix A).submatrix id (artificialVariables n m)).det),
      (simplexDictionary m (n + m) (Nat.le_add_left m n) (phaseOneMatrix A) b
        (phaseOneObjective n m) hfull (artificialVariables n m) hB).val.2.1 = Fin.append 0 b := by
  obtain ⟨hfull, hB, -, -, h⟩ := exists_isFeasibleBasis_artificialVariables A hb
  exact ⟨hfull, hB, h⟩

-- 3. The basic coordinates of the artificial basis are `b`, so it is feasible exactly when
-- `b ≥ 0`.
example (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsFeasibleBasis (((phaseOneMatrix A).submatrix id (artificialVariables n m))⁻¹ *ᵥ b) ↔
      0 ≤ b := by
  have hI : (phaseOneMatrix A).submatrix id (artificialVariables n m) = 1 := by
    ext i k
    simp [phaseOneMatrix, artificialVariables]
  rw [hI, inv_one, one_mulVec]
  rfl

-- 3. An embedding of the rows into the columns need not be a basis: for `A = [0]`, the first
-- column of `[0 | 1]` has a singular minor.
example : ¬IsUnit ((phaseOneMatrix !![(0 : ℝ)]).submatrix id (Fin.castAddEmb 1)).det := by
  have h0 : (phaseOneMatrix !![(0 : ℝ)]).submatrix id (Fin.castAddEmb 1) = 0 := by
    ext i k
    fin_cases i
    fin_cases k
    rfl
  simp [h0]

end MathlibExtTest.Analysis.Convex.LinearProgrammingPhaseOne
