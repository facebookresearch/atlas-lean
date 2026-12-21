/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerronBounds
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the lower bounds on the Perron root of a Metzler matrix

Concrete `2 × 2` checks of `MathlibExt.LinearAlgebra.Matrix.MetzlerPerronBounds`:

* `!![-3, 1; 2, -4]` has the left eigenvector `(2, 1)` for the eigenvalue `-2`, which bounds both
  diagonal entries `-3` and `-4`;
* the rate matrix `Q = !![-3, 3; 1, -1]` has the stationary vector `(1, 3)`, and
  `diag(4, 0) + Q = !![1, 3; 1, -1]` has the right eigenvector `(3, 1)` for the eigenvalue `2`, so
  the `(1, 3)`-average `1` of `(4, 0)` is at most `2`.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.Matrix.MetzlerPerronBounds

open MetaMathlibExt.Matrix

example (k : Fin 2) : (!![-3, 1; 2, -4] : Matrix (Fin 2) (Fin 2) ℝ) k k ≤ -2 := by
  refine diag_le_of_vecMul_eq_smul (u := ![2, 1]) (fun i j hij => ?_) (fun i => ?_) ?_ k
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> simp
  · ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

example : (∑ i, (![1, 3] : Fin 2 → ℝ) i * (![4, 0] : Fin 2 → ℝ) i) ≤
    2 * ∑ i, (![1, 3] : Fin 2 → ℝ) i := by
  refine sum_mul_le_mul_sum_of_mulVec_eq_smul (Q := !![-3, 3; 1, -1]) (v := ![3, 1])
    (fun i j hij => ?_) (fun i => ?_) (fun i => ?_) ?_ _ (fun i => ?_) ?_
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> simp [Fin.sum_univ_two]
  · fin_cases i <;> simp
  · ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

end MathlibExtTest.LinearAlgebra.Matrix.MetzlerPerronBounds
