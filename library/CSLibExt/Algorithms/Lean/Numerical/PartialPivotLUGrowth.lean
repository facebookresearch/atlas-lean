/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.PartialPivotLU
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Element growth in Gaussian elimination with partial pivoting -/

namespace Cslib.Algorithms.Lean.Numerical.PartialPivotLU

open Finset

/-- **Element growth in Gaussian elimination with partial pivoting.** For any real
$n \times n$ matrix $A$, including singular matrices, `factor` performs elimination in exact
arithmetic. In each pivot column it selects the first entry of largest absolute value among
those on or below the diagonal and swaps its row into the pivot position. It then subtracts
multiples of the pivot row to clear the entries below it, doing nothing at a zero pivot.

The resulting permutation matrix $P$, unit lower triangular $L$ and upper triangular $U$
satisfy $PA = LU$, $|l_{ij}| \le 1$ for all $i,j$, and
$\max_i |u_{ij}| \le 2^{n-1} \max_i |a_{ij}|$ for every column $j$.

This is the real-matrix corollary of `factor_spec`, `abs_factor_lower_le_one` and
`columnMax_factor_upper_le`, in permutation-matrix form.

Source: [J. W. Demmel, *Math 221: Applied Numerical Linear Algebra* (Lecture 5, 19 September
2024, theorem on pivot growth for GEPP)][demmel2024math221] (not read; unverified). -/
public theorem factor_spec_and_growth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    let F := factor A
    F.perm.permMatrix ℝ * A = F.lower * F.upper ∧
      F.lower.IsLowerTriangular ∧ (∀ i, F.lower i i = 1) ∧ F.upper.IsUpperTriangular ∧
      (∀ i j, |F.lower i j| ≤ 1) ∧
      ∀ j : Fin n,
        let h : (univ : Finset (Fin n)).Nonempty := ⟨j, mem_univ j⟩
        univ.sup' h (fun i => |F.upper i j|) ≤
          (2 : ℝ) ^ (n - 1) * univ.sup' h (fun i => |A i j|) := by
  obtain ⟨hL, hd, hU, hLU⟩ := factor_spec A
  refine ⟨(PEquiv.toMatrix_toPEquiv_mul _ A).trans hLU.symm, hL, hd, hU,
    abs_factor_lower_le_one A, ?_⟩
  intro j
  cases n with
  | zero => exact Fin.elim0 j
  | succ n => exact columnMax_factor_upper_le A j

end Cslib.Algorithms.Lean.Numerical.PartialPivotLU
