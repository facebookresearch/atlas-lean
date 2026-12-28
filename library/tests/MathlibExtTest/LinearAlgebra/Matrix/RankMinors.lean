/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RankMinors

/-! Tests for the rank of a matrix as the largest order of a nonzero minor, for rank at most `r`
as the vanishing of the minors of order `r + 1`, and for the generic rank of a polynomial
matrix. -/

namespace MathlibExtTest.LinearAlgebra.Matrix.RankMinors

open _root_.Matrix Polynomial

/-- The identity minor of the `2 × 2` identity matrix shows that its rank is at least `2`. -/
example : 2 ≤ (1 : Matrix (Fin 2) (Fin 2) ℚ).rank :=
  le_rank_of_det_submatrix_ne_zero _ id id (by simp)

/-- For the zero matrix, the largest order of a nonzero minor is `0` (the empty minor). -/
example : IsGreatest
    {k : ℕ | ∃ (r : Fin k ↪ Fin 2) (c : Fin k ↪ Fin 3),
      ((0 : Matrix (Fin 2) (Fin 3) ℚ).submatrix r c).det ≠ 0} 0 := by
  simpa using isGreatest_rank_minors (0 : Matrix (Fin 2) (Fin 3) ℚ)

/-- The all-ones `2 × 2` matrix has rank at most `1`, as its only `2 × 2` minor vanishes. -/
example : (Matrix.of fun _ _ => (1 : ℚ) : Matrix (Fin 2) (Fin 2) ℚ).rank ≤ 1 := by
  rw [rank_le_iff_forall_det_submatrix_eq_zero]
  intro f g
  simp [det_fin_two]

/-- The identity minor of the `2 × 2` identity matrix shows that its rank is not at most `1`. -/
example : ¬ (1 : Matrix (Fin 2) (Fin 2) ℚ).rank ≤ 1 := by
  rw [rank_le_iff_forall_det_submatrix_eq_zero]
  intro h
  simpa using h (Function.Embedding.refl _) (Function.Embedding.refl _)

/-- The rank of `diag(x, 1)` is generically constant. -/
example : ∃ r : ℕ,
    (∀ x : ℚ, ((!![X, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ[X]).map (eval x)).rank ≤ r) ∧
      {x : ℚ | ((!![X, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ[X]).map (eval x)).rank < r}.Finite :=
  exists_rank_map_eval_le_and_finite _

end MathlibExtTest.LinearAlgebra.Matrix.RankMinors
