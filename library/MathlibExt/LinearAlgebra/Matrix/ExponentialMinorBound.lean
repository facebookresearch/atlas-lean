/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import MathlibExt.LinearAlgebra.Matrix.HadamardDeterminant
import Mathlib.Tactic.Positivity

/-! # An exponential bound on integer minors from the sum of absolute entries -/

public section

open Finset Real
open MathlibExt.LinearAlgebra.Matrix.HadamardDeterminant

namespace Matrix

/-- Let $A$ be an integer matrix with $m$ rows and $r\ge 1$ columns. If $c$ is the sum of the
absolute values of all entries of $A$, then every minor of order $0\le k\le\min(m,r)$ has
absolute value at most $\exp(c/e)$, where $e=\exp(1)$. The row and column selections are strictly
increasing. Empty sums are zero and the empty determinant is one.

The size bound `_hk` follows from the selections. The argument also works for zero columns,
so it does not use the lower bound `_hr` on the number of columns.

Source: [Artur Jeż, *Recompression: a simple and powerful technique for word equations*
(arXiv:1203.3705v3, Section 8, proof of Lemma 36, determinant estimate for square submatrices of
the coefficient matrix)][jez2014recompressionv3] (not read; unverified). -/
lemma abs_det_submatrix_le_exp_sum_abs {m r : ℕ} (_hr : 1 ≤ r) (A : Matrix (Fin m) (Fin r) ℤ)
    {k : ℕ} (_hk : k ≤ min m r) {row : Fin k → Fin m} {col : Fin k → Fin r}
    (hrow : StrictMono row) (hcol : StrictMono col) :
    |((A.submatrix row col).det : ℝ)| ≤ exp ((∑ i, ∑ j, |(A i j : ℝ)|) / exp 1) := by
  rw [← Complex.norm_intCast, ← show ((A.map (Int.castRingHom ℂ)).submatrix row col).det =
      ((A.submatrix row col).det : ℂ) from ((Int.castRingHom ℂ).map_det_submatrix A row col).symm,
    Finset.sum_div, Real.exp_sum]
  apply (hadamard_determinant_inequality _).trans
  refine prod_le_prod_of_injOn₀ row hrow.injective.injOn (subset_univ _) ?_
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ _ => Real.one_le_exp (by positivity))
  intro i _
  -- Bound each row length by the absolute sum of the entire corresponding row of A.
  let s := ∑ j, |(A (row i) j : ℝ)|
  have hs : s ≤ exp (s / exp 1) := by
    have h := Real.add_one_le_exp (s / exp 1 - 1)
    rw [sub_add_cancel, Real.exp_sub] at h
    exact (div_le_div_iff_of_pos_right (exp_pos 1)).mp h
  refine le_trans ?_ hs
  refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  refine le_trans ?_ (sum_sq_le_sq_sum_of_nonneg (f := fun j => |(A (row i) j : ℝ)|)
    (fun _ _ => abs_nonneg _))
  refine sum_le_sum_of_injOn col hcol.injective.injOn (subset_univ _) ?_ (fun _ _ _ => sq_nonneg _)
  intro j _
  simp [Complex.normSq_eq_norm_sq]

end Matrix
