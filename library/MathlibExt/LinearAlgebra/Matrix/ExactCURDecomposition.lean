/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Exact CUR reconstruction from selected columns and rows

The pseudoinverse of the overlap converts the selected entries of an output into coefficients
for the selected columns. When the overlap retains the original rank, these coefficients need
not be unique, but any two fitting the selected rows give the same output on all rows.
-/

public section

namespace Matrix

/-- **Exact CUR decomposition through a rank-preserving overlap.**
Select columns $C$ and rows $R$ of a real matrix $A$, and let $U$ be their intersection. Then
$A=CU^\dagger R$ if and only if $U$ has the same rank as $A$. The overlap can be rectangular
or singular. Here $U^\dagger$ is the Moore–Penrose inverse.

Source: K. Hamm and L. Huang, *Perturbations of CUR Decompositions*, SIAM Journal on Matrix
Analysis and Applications 42 (2021), 351–375, doi:10.1137/19M128394X, §2, Theorem 2.2(i)–(ii),
pp. 3–4 of arXiv:1908.08101v2 (https://arxiv.org/pdf/1908.08101v2), for selections by index
sets in finite matrices. Arbitrary ambient row types and repeated selection indices are derived
here. -/
theorem eq_cur_iff_rank_submatrix_eq {m n i j : Type*}
    [Fintype n] [Fintype i] [Fintype j]
    (A : Matrix m n ℝ) (row : i → m) (col : j → n) :
    A = A.submatrix id col * (A.submatrix row col).moorePenrose * A.submatrix row id ↔
      (A.submatrix row col).rank = A.rank := by
  let C := A.submatrix id col
  let R := A.submatrix row id
  let U := A.submatrix row col
  let V := U.moorePenrose
  have pen := isMoorePenroseInverse_moorePenrose U
  change A = C * V * R ↔ U.rank = A.rank
  constructor
  · intro eq
    apply le_antisymm (rank_submatrix_le A row col)
    calc
      A.rank = (C * V * R).rank := congrArg rank eq
      _ ≤ V.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      _ = (V * U * V).rank := congrArg rank pen.2.1.symm
      _ ≤ U.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · intro rankEq
    have hc : C.rank = A.rank := le_antisymm (rank_submatrix_le A id col)
      (rankEq ▸ rank_submatrix_le C row id)
    have cu : LinearMap.range C.mulVecLin ≤ LinearMap.range A.mulVecLin := by
      rw [range_mulVecLin, range_mulVecLin]; apply Submodule.span_mono
      rintro _ ⟨s, rfl⟩; exact ⟨col s, rfl⟩
    have spanEq := Submodule.eq_of_le_of_finrank_eq cu
      (by simpa only [Matrix.finrank_range_mulVecLin] using hc)
    have incl : LinearMap.ker C.mulVecLin ≤ LinearMap.ker U.mulVecLin := by
      intro z hz
      exact funext fun t ↦ congrFun (LinearMap.mem_ker.mp hz) (row t)
    have kerEq : LinearMap.ker C.mulVecLin = LinearMap.ker U.mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_eq incl
      have cdim := C.mulVecLin.finrank_range_add_finrank_ker
      have udim := U.mulVecLin.finrank_range_add_finrank_ker
      rw [Matrix.finrank_range_mulVecLin] at cdim udim
      omega
    apply Matrix.mulVec_injective; funext x
    obtain ⟨z, hz⟩ := spanEq.symm ▸ LinearMap.mem_range_self A.mulVecLin x
    change C *ᵥ z = A *ᵥ x at hz
    have restricted : U *ᵥ z = R *ᵥ x := funext fun t ↦ congrFun hz (row t)
    have residual : z - V *ᵥ (U *ᵥ z) ∈ LinearMap.ker U.mulVecLin := by
      change U *ᵥ (z - V *ᵥ (U *ᵥ z)) = 0
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, pen.1, sub_self]
    rw [← kerEq] at residual
    change C *ᵥ (z - V *ᵥ (U *ᵥ z)) = 0 at residual
    simpa only [← mulVec_mulVec, ← restricted, ← hz, mulVec_sub, sub_eq_zero] using residual

end Matrix
