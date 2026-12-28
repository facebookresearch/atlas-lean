/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Determinant of a rank-two update

For a two-column update, the trace of the adjugate pairing accounts for the two individual
rank-one terms. The determinant with both borders present and a zero corner accounts for their
interaction. Keeping this term as a determinant avoids dividing by the original determinant.
-/

namespace Matrix

private lemma det_two_row_differences {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) {i j : n} (hij : i ≠ j) (a b c d : n → R) :
    let f := fun x y => ((M.updateRow i x).updateRow j y).det
    f (a - b) (c - d) = f a c - f a d - f b c + f b d := by
  dsimp only
  have sub (N : Matrix n n R) (k : n) (v w : n → R) :
      (N.updateRow k (v - w)).det = (N.updateRow k v).det - (N.updateRow k w).det :=
    detRowAlternating.map_update_sub N k v w
  rw [sub]
  simp only [updateRow_comm M hij, sub]
  abel

/-- For a square matrix `A` over a commutative ring, a two-column matrix `U` and a two-row
matrix `V`, the determinant of `A + U * V` is the sum of `det A`, the trace of `V * adj(A) * U`,
and the determinant of the block matrix with rows `(A, U)` and `(V, 0)`. No invertibility or
nonvanishing assumption on `A` is needed. -/
public theorem det_add_mul_fin_two {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (U : Matrix n (Fin 2) R) (V : Matrix (Fin 2) n R) :
    (A + U * V).det = A.det + (V * (A.adjugate * U)).trace + (fromBlocks A U V 0).det := by
  let M := fromBlocks A U (0 : Matrix (Fin 2) n R) (1 : Matrix (Fin 2) (Fin 2) R)
  let N (r s : n ⊕ Fin 2 → R) := (M.updateRow (.inr 0) r).updateRow (.inr 1) s
  let row (k : Fin 2) (v : n → R) : n ⊕ Fin 2 → R := Sum.elim (-v) ((1 : Matrix _ _ R) k)
  have split (W : Matrix (Fin 2) n R) :
      U * W = vecMulVec (U.col 0) (W 0) + vecMulVec (U.col 1) (W 1) := by
    ext i j
    exact Fin.sum_univ_two (fun k : Fin 2 => U i k * W k j)
  -- With an identity corner, the Schur complement evaluates all four row choices.
  have pivot (v w : n → R) : (N (row 0 v) (row 1 w)).det =
      (A + (vecMulVec (U.col 0) v + vecMulVec (U.col 1) w)).det := by
    have h : N (row 0 v) (row 1 w) = fromBlocks A U (-(of ![v, w])) 1 := by
      ext i j
      rcases i with i | k
      · cases j <;> simp [N, M, updateRow_apply]
      · fin_cases k <;> cases j <;> simp [N, row, updateRow_apply]
    rw [h, det_fromBlocks_one₂₂, Matrix.mul_neg, sub_neg_eq_add, split]
    apply congrArg Matrix.det
    ext i j
    simp [vecMulVec_apply]
  -- Subtract the two row choices in each slot: the identity corner disappears.
  have border : N (row 0 0 - row 0 (V 0)) (row 1 0 - row 1 (V 1)) = fromBlocks A U V 0 := by
    ext i j
    rcases i with i | k
    · cases j <;> simp [N, M, updateRow_apply]
    · fin_cases k <;> cases j <;> simp [N, row, updateRow_apply]
  have h := det_two_row_differences M (i := .inr 0) (j := .inr 1) (by simp)
    (row 0 0) (row 0 (V 0)) (row 1 0) (row 1 (V 1))
  change (N _ _).det = (N _ _).det - (N _ _).det - (N _ _).det + (N _ _).det at h
  simp only [border, pivot, vecMulVec_zero, add_zero, zero_add] at h
  rw [det_add_vecMulVec A (U.col 0) (V 0), det_add_vecMulVec A (U.col 1) (V 1)] at h
  rw [split, trace_fin_two]
  change _ = A.det + (V 0 ⬝ᵥ (A.adjugate *ᵥ U.col 0) + V 1 ⬝ᵥ (A.adjugate *ᵥ U.col 1)) + _
  linear_combination -h

end Matrix
