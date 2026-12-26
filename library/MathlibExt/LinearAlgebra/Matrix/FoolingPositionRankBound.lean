/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Fooling positions and the square of the rank

Select nonzero entries of a matrix so that for any two different positions, the two crossed
entries have product zero. In the Kronecker product with the transpose, the selected pairs
then pick out a nonsingular diagonal submatrix. This bounds their number by the squared rank.
-/

open Matrix
open scoped Kronecker

namespace Matrix

private lemma kron_transpose_rank_le {K X Y : Type*} [Field K] [Fintype X] [Fintype Y]
    (A : Matrix X Y K) : (A ⊗ₖ Aᵀ).rank ≤ A.rank ^ 2 := by
  classical
  let f := A.mulVecLin
  let b := Module.finBasis K f.range
  let B := LinearMap.toMatrix b (Pi.basisFun K X) f.range.subtype
  let C := LinearMap.toMatrix (Pi.basisFun K Y) b f.rangeRestrict
  have h : A = B * C := by
    dsimp only [B, C]
    rw [← LinearMap.toMatrix_comp]
    exact (LinearMap.toMatrix'_toLin' A).symm
  calc
    (A ⊗ₖ Aᵀ).rank = ((B * C) ⊗ₖ (B * C)ᵀ).rank :=
      congrArg (fun M : Matrix X Y K => (M ⊗ₖ Mᵀ).rank) h
    _ = ((B ⊗ₖ Cᵀ) * (C ⊗ₖ Bᵀ)).rank := by rw [Matrix.transpose_mul, Matrix.mul_kronecker_mul]
    _ ≤ (B ⊗ₖ Cᵀ).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin (Module.finrank K f.range) × Fin (Module.finrank K f.range)) :=
      Matrix.rank_le_card_width _
    _ = A.rank ^ 2 := by simp [f, Matrix.finrank_range_mulVecLin, pow_two]

private lemma card_le_kron_rank {K X Y I : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype I]
    (A : Matrix X Y K) (x : I → X) (y : I → Y) (hd : ∀ i, A (x i) (y i) ≠ 0)
    (hc : ∀ i j, i ≠ j → A (x i) (y j) * A (x j) (y i) = 0) :
    Fintype.card I ≤ (A ⊗ₖ Aᵀ).rank := by
  classical
  let r := fun i ↦ (x i, y i)
  let c := fun j ↦ (y j, x j)
  have he : (A ⊗ₖ Aᵀ).submatrix r c = diagonal (fun i ↦ A (x i) (y i) ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [r, c, pow_two]
    · simpa only [r, c, submatrix_apply, kronecker_apply, transpose_apply,
        diagonal_apply_ne _ hij] using hc i j hij
  have hdet : (diagonal (fun i ↦ A (x i) (y i) ^ 2)).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (hd i)
  simpa only [he, Matrix.rank_of_det_ne_zero hdet] using (A ⊗ₖ Aᵀ).rank_submatrix_le r c

/-- **Fooling-set rank bound.** Suppose positions $(x_i,y_i)$ in a matrix $A$ over a field
have nonzero selected entries, and for every $i\ne j$ at least one of $A_{x_i,y_j}$ and
$A_{x_j,y_i}$ is zero. Then the number of positions is at most $\operatorname{rank}(A)^2$.

Source: M. Pourmoradnasseri and D. O. Theis, *The (Minimum) Rank of Typical Fooling-Set
Matrices*, Computer Science – Theory and Applications, CSR 2017, Springer (2017), 273–284
([DOI](https://doi.org/10.1007/978-3-319-58747-9_24)), read in
[arXiv:1608.07038v2, Lemma 1, p. 1; Appendix A, p. 10](https://arxiv.org/pdf/1608.07038v2#page=1).
They attribute the earlier bound to Dietzfelbinger, Hromkovič and Schnitger. Their minimum-rank
statement is expressed here for an individual matrix with the given nonzero pattern. Restricting
to the selected rows and columns also permits an arbitrary row type. -/
public theorem card_le_rank_sq_of_fooling_positions {K X Y I : Type*} [Field K]
    [Fintype Y] [Fintype I] (A : Matrix X Y K) (x : I → X) (y : I → Y)
    (hd : ∀ i, A (x i) (y i) ≠ 0) (hc : ∀ i j, i ≠ j → A (x i) (y j) * A (x j) (y i) = 0) :
    Fintype.card I ≤ A.rank ^ 2 := by
  let B := A.submatrix x y
  calc
    Fintype.card I ≤ (B ⊗ₖ Bᵀ).rank := card_le_kron_rank B id id hd hc
    _ ≤ B.rank ^ 2 := kron_transpose_rank_le B
    _ ≤ A.rank ^ 2 := Nat.pow_le_pow_left (A.rank_submatrix_le x y) _

end Matrix
