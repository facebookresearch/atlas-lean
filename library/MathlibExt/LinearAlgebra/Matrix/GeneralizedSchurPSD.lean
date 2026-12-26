/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import MathlibExt.Probability.Distributions.GaussianConditioning

/-! # The Schur complement at a singular positive semidefinite pivot

The off-diagonal block of a positive semidefinite Gram matrix has its range in that of the
pivot. Once this range condition is known, the Penrose equations give a solution to the block
elimination equation without any invertibility assumption.
-/

public section

open LinearMap
open scoped MatrixOrder

namespace Matrix
namespace SingularSchur

variable {m n : Type*} [Fintype m] [Fintype n]

-- Write the pivot and the cross block as FᵀF and FᵀG. The image of FᵀF is all of im Fᵀ,
-- even when the Gram matrix is singular, by equality of their finite ranks.
private lemma range_le (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (hM : (fromBlocks A B Bᵀ C).PosSemidef) : range B.mulVecLin ≤ range A.mulVecLin := by
  classical
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  let F := T.toCols₁
  let G := T.toCols₂
  have eq : fromBlocks A B Bᵀ C = fromBlocks (Fᵀ * F) (Fᵀ * G) (Gᵀ * F) (Gᵀ * G) := by
    calc
      _ = Tᵀ * T := by
        simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hT
      _ = (fromCols F G)ᵀ * fromCols F G := by rw [show fromCols F G = T from fromCols_toCols T]
      _ = _ := by rw [transpose_fromCols, fromRows_mul_fromCols]
  have ha : A = Fᵀ * F := congrArg toBlocks₁₁ eq
  have hb : B = Fᵀ * G := congrArg toBlocks₁₂ eq
  have left (P : Matrix (m ⊕ n) m ℝ) : range (Fᵀ * P).mulVecLin ≤ range Fᵀ.mulVecLin := by
    rw [mulVecLin_mul]; exact range_comp_le_range ..
  have same : range (Fᵀ * F).mulVecLin = range Fᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq (left F)
    simp only [Matrix.finrank_range_mulVecLin, rank_transpose_mul_self, rank_transpose]
  rw [ha, hb, same, mulVecLin_mul]; exact range_comp_le_range ..

private lemma solve (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (h : range B.mulVecLin ≤ range A.mulVecLin) :
    A * (A.moorePenrose * B) = B := by
  apply Matrix.mulVec_injective; funext x
  obtain ⟨y, hy⟩ := h (LinearMap.mem_range_self B.mulVecLin x)
  change A *ᵥ y = B *ᵥ x at hy
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hy, mulVec_mulVec, mulVec_mulVec,
    (isMoorePenroseInverse_moorePenrose A).1]

end SingularSchur

/-- **Positive semidefinite block matrices and the generalized Schur complement.**
For real matrices $A$ ($m\times m$), $B$ ($m\times n$) and $C$ ($n\times n$), the block matrix
$\begin{pmatrix}A&B\\B^T&C\end{pmatrix}$ is positive semidefinite (which includes being
symmetric) if and only if $A$ is positive semidefinite,
$\operatorname{im}B\subseteq\operatorname{im}A$, and $C-B^TA^\dagger B$ is positive
semidefinite, where $A^\dagger$ denotes the Moore–Penrose inverse. The pivot $A$ may be
singular.

Source: J. Gallier, *The Schur Complement and Symmetric Positive Semidefinite (and Definite)
Matrices*, author notes, 24 August 2019, §4, Theorem 4.3, p. 12 and factorization on p. 13
(https://www.cis.upenn.edu/~jean/schur-comp.pdf), for a symmetric block matrix and the condition
$(I-AA^\dagger)B=0$; that this condition is equivalent to
$\operatorname{im}B\subseteq\operatorname{im}A$ follows from §3, p. 6 ($AA^\dagger$ is the
orthogonal projection onto the range of $A$), as also used on p. 10. Dropping the separate
symmetry hypothesis is derived here. -/
theorem posSemidef_fromBlocks_iff_range_le_schur {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ) :
    (fromBlocks A B Bᵀ C).PosSemidef ↔ A.PosSemidef ∧ range B.mulVecLin ≤ range A.mulVecLin ∧
      (C - Bᵀ * A.moorePenrose * B).PosSemidef := by
  classical
  let W := A.moorePenrose * B
  let D := C - Bᵀ * W
  have dEq : C - Bᵀ * A.moorePenrose * B = D := by rw [Matrix.mul_assoc]
  rw [dEq]
  constructor
  · intro hM
    have ha : A.PosSemidef := hM.submatrix Sum.inl
    have range_le := SingularSchur.range_le A B C hM
    have hW : A * W = B := SingularSchur.solve A B range_le
    refine ⟨ha, range_le, ?_⟩
    let K := fromRows (-W) (1 : Matrix n n ℝ)
    have hz : fromBlocks A B Bᵀ C * K = fromRows 0 D := by
      simp [K, D, fromBlocks_mul_fromRows, Matrix.mul_neg, hW, sub_eq_neg_add]
    have psd := hM.conjTranspose_mul_mul_same K
    rw [Matrix.mul_assoc, hz, conjTranspose_eq_transpose_of_trivial, show Kᵀ = _ from
      transpose_fromRows (-W) (1 : Matrix n n ℝ), fromCols_mul_fromRows] at psd
    simpa using psd
  · rintro ⟨ha, hr, hd⟩
    have hW : A * W = B := SingularSchur.solve A B hr
    have ht : Wᵀ * A = Bᵀ := by
      simpa only [transpose_mul, ha.isHermitian.isSymm.eq] using congrArg transpose hW
    have hC : Bᵀ * W + D = C := by dsimp only [D]; abel
    have psd := MetaMathlibExt.posSemidef_fromBlocks_linear ha hd Wᵀ
    simpa only [transpose_transpose, hW, ht, hC] using psd

end Matrix
