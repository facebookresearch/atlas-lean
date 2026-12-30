/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.MinorBoundIdentityRows

/-!
# Tests for appending identity rows to a matrix with bounded minors

The zero matrix has all its minors in $\{0, 1\}$, so stacking the identity below it gives a matrix
whose square submatrices all have determinants of absolute value at most $1$; and the
$1 \times 1$ matrix $(2)$ with the identity below it has the minor $2$ at the top.
-/

public section

namespace CSLibExtTest.AutomatedReasoning.WordEquationAlgorithms.MinorBoundIdentityRows

open Cslib.AutomatedReasoning.MinimalSolutions

example (m r k : ℕ) (f : Fin k → Fin (m + r)) (g : Fin k → Fin r) (hf : StrictMono f)
    (hg : StrictMono g) :
    |(((Matrix.of (Fin.append (0 : Matrix (Fin m) (Fin r) ℤ)
      (1 : Matrix (Fin r) (Fin r) ℤ))).submatrix f g).det : ℝ)| ≤ 1 := by
  refine abs_det_submatrix_append_one_le 0 le_rfl (fun k f g _ _ => ?_) k f g hf hg
  cases k with
  | zero => simp [Matrix.det_isEmpty]
  | succ k => simp [Matrix.submatrix_zero, Matrix.det_zero]

-- The top row of the stacked matrix is the row of `A`, so the bound cannot drop below `2`.
example : ((Matrix.of (Fin.append (!![2] : Matrix (Fin 1) (Fin 1) ℤ)
    (1 : Matrix (Fin 1) (Fin 1) ℤ))).submatrix (fun _ : Fin 1 => 0) id).det = 2 := by
  rw [Matrix.det_unique]
  exact (congrFun (Fin.append_left (!![2] : Matrix (Fin 1) (Fin 1) ℤ)
    (1 : Matrix (Fin 1) (Fin 1) ℤ) 0) 0).trans (by simp)

end CSLibExtTest.AutomatedReasoning.WordEquationAlgorithms.MinorBoundIdentityRows
