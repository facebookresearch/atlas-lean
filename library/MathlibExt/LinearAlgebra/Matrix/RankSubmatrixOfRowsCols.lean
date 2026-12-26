/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A nonsingular submatrix from full-rank rows and columns

Let `A` be an `m × n` matrix of rank `r` over a field. If `r` rows of `A` (indexed by `ri`) span a
row space of rank `r` and `r` columns (indexed by `ci`) span a column space of rank `r`, then the
`r × r` submatrix at those rows and columns also has rank `r`, i.e. it is nonsingular.

The chosen columns span the column space of `A`, so restricting to the chosen rows does not lose
rank.

## Main results

* `Matrix.rank_submatrix_eq_of_rank_submatrix_rows_cols`: the rank statement.
-/

@[expose] public section

open Module Submodule

namespace Matrix

/-- If `A` has rank `r` and both the `r` rows `ri` and the `r` columns `ci` of `A` have rank `r`,
then the `r × r` submatrix `A.submatrix ri ci` has rank `r`. -/
theorem rank_submatrix_eq_of_rank_submatrix_rows_cols {F : Type*} [Field F] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (hrank : A.rank = r) (ri : Fin r → Fin m)
    (ci : Fin r → Fin n) (hrows : (A.submatrix ri id).rank = r)
    (hcols : (A.submatrix id ci).rank = r) :
    (A.submatrix ri ci).rank = r := by
  apply le_antisymm
  · exact (A.submatrix ri ci).rank_le_height
  · have sub_ri_ci (v : Fin r → F) (i : Fin r) :
        (A.submatrix ri ci).mulVec v (i) = (A.submatrix id ci).mulVec v (ri i) := by
      simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have sub_ri_id (w : Fin n → F) (i : Fin r) :
        (A.submatrix ri id).mulVec w (i) = A.mulVec w (ri i) := by
      simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hle : LinearMap.range (A.submatrix id ci).mulVecLin ≤ LinearMap.range A.mulVecLin := by
      rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
      apply span_mono
      rintro x ⟨j, rfl⟩
      exact ⟨ci j, rfl⟩
    have hrange_eq : LinearMap.range (A.submatrix id ci).mulVecLin =
        LinearMap.range A.mulVecLin :=
      eq_of_le_of_finrank_eq hle (by simp only [Matrix.finrank_range_mulVecLin, hcols, hrank])
    have hrange_ri_ci : LinearMap.range (A.submatrix ri ci).mulVecLin =
        LinearMap.range (A.submatrix ri id).mulVecLin := by
      ext x
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨v, hv⟩
        have hmem : (A.submatrix id ci).mulVecLin v ∈ LinearMap.range A.mulVecLin := by
          rw [← hrange_eq]; exact LinearMap.mem_range_self _ _
        obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hmem
        refine ⟨w, funext fun i => ?_⟩
        rw [sub_ri_id]
        have := congr_fun hw (ri i)
        simp only [Matrix.mulVecLin_apply] at this
        rw [this, ← sub_ri_ci, hv]
      · rintro ⟨w, hw⟩
        have hmem : A.mulVecLin w ∈ LinearMap.range (A.submatrix id ci).mulVecLin := by
          rw [hrange_eq]; exact LinearMap.mem_range_self _ _
        obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hmem
        refine ⟨v, funext fun i => ?_⟩
        rw [sub_ri_ci]
        have := congr_fun hv (ri i)
        simp only [Matrix.mulVecLin_apply] at this
        rw [this, ← sub_ri_id, hw]
    rw [← Matrix.finrank_range_mulVecLin (A.submatrix ri ci), hrange_ri_ci,
      Matrix.finrank_range_mulVecLin, hrows]

end Matrix
