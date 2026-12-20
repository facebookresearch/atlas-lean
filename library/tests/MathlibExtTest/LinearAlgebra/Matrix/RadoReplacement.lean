/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RadoReplacement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix Polynomial
open scoped Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.RadoReplacement

-- Brauer's rank-one identity, in ordinary vector notation; the dot product is bilinear.
example {K n : Type*} [Field K] [Fintype n] [DecidableEq n] (A : Matrix n n K)
    (u v : n → K) (a : K) (hu : A *ᵥ u = a • u) :
    (A + vecMulVec u v).charpoly * (X - C a) = A.charpoly * (X - C (a + v ⬝ᵥ u)) := by
  let L := replicateCol (Fin 1) u
  let R := replicateRow (Fin 1) v
  let D : Matrix (Fin 1) (Fin 1) K := diagonal (fun _ => a)
  have h : A * L = L * D := by
    rw [show L = replicateCol (Fin 1) u from rfl, ← replicateCol_mulVec, hu]
    ext i j; simp [D, mul_diagonal, mul_comm]
  have one_char (B : Matrix (Fin 1) (Fin 1) K) : B.charpoly = X - C (B 0 0) := by
    rw [charpoly, det_unique, charmatrix_apply_eq]; rfl
  have huv : vecMulVec u v = L * R := vecMulVec_eq (ι := Fin 1) u v
  have hd : D 0 0 = a := diagonal_apply_eq _ _
  have hnew : (D + R * L) 0 0 = a + v ⬝ᵥ u := by
    change D 0 0 + (R * L) 0 0 = _; rw [hd]; rfl
  rw [huv]
  have hp := A.charpoly_rado_update L D h R
  rw [one_char D, one_char (D + R * L), hd, hnew] at hp
  exact hp

-- A defective two-dimensional block and its one-dimensional quotient have the same eigenvalue 2.
-- Replace the block by a rational rotation, whose characteristic polynomial does not split over ℚ.
-- The coupling to the quotient is arbitrary; exactly one old factor X - 2 remains.
example (T : Matrix (Fin 2) (Fin 1) ℚ) (V : Matrix (Fin 2) (Fin 1) ℚ) :
    let Ω : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 0, 2]
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]
    let A := fromBlocks Ω T 0 (diagonal (fun _ : Fin 1 => (2 : ℚ)))
    let L := fromRows (1 : Matrix (Fin 2) (Fin 2) ℚ) (0 : Matrix (Fin 1) (Fin 2) ℚ)
    (A + L * fromCols (B - Ω) V).charpoly = (X ^ 2 + 1) * (X - C 2) := by
  intro Ω B A L
  have inter : A * L = L * Ω := by simp [A, L, fromBlocks_mul_fromRows, fromRows_mul]
  have inj : Function.Injective L.mulVec := by
    intro x y h
    funext i
    simpa [L, fromRows_mulVec] using congrFun h (Sum.inl i)
  obtain ⟨q, _, hA, hchange⟩ := A.exists_monic_charpoly_rado_factor L Ω inter
    (mulVec_injective_iff.mp inj)
  have hq : q = X - C 2 := by
    apply mul_left_cancel₀ Ω.charpoly_monic.ne_zero
    rw [← hA, show A = fromBlocks Ω T 0 (diagonal (fun _ : Fin 1 => (2 : ℚ))) from rfl,
      charpoly_fromBlocks_zero₂₁, charpoly_diagonal]; simp
  have hB : B.charpoly = X ^ 2 + 1 := by
    rw [charpoly_fin_two]; norm_num [B, trace, Fin.sum_univ_two, det_fin_two]
  rw [hchange, hq]
  have he : Ω + fromCols (B - Ω) V * L = B := by simp [L, fromCols_mul_fromRows]
  rw [he, hB]

end MathlibExtTest.LinearAlgebra.Matrix.RadoReplacement
