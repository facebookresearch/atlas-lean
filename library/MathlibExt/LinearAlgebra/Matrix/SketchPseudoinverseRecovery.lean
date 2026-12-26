/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Exact recovery of a pseudoinverse from two sketches

The left and right sketches need not have full rank on the ambient spaces. Each only has to
preserve the rank of the matrix being sketched. This requirement is necessary as well as
sufficient for the two-sided formula. The sketches are deterministic matrices.
-/

public section

open LinearMap

namespace Matrix
namespace SketchRecovery

-- If the right sketch preserves rank, any map fixing its columns fixes every column of A.
private lemma fix_columns {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (Q : Matrix n k ℝ) (T : Matrix m m ℝ)
    (hr : (A * Q).rank = A.rank) (ht : T * (A * Q) = A * Q) : T * A = A := by
  have sub : range (A * Q).mulVecLin ≤ range A.mulVecLin := by
    rw [mulVecLin_mul]; exact range_comp_le_range ..
  have same := Submodule.eq_of_le_of_finrank_eq sub (by
    simpa only [Matrix.finrank_range_mulVecLin] using hr)
  apply Matrix.mulVec_injective; funext x
  obtain ⟨z, hz⟩ := same.symm ▸ mem_range_self A.mulVecLin x
  change (A * Q) *ᵥ z = A *ᵥ x at hz
  rw [← mulVec_mulVec, ← hz, mulVec_mulVec, ht]

end SketchRecovery

/-- **Exact pseudoinverse recovery from rank-preserving left and right sketches.**
For real matrices $A,P,Q$ of compatible sizes, the sketched expression
$(P^TA)^\dagger (P^TAQ)(AQ)^\dagger$ equals $A^\dagger$ if and only if both $P^TA$ and
$AQ$ have the same rank as $A$. Here the dagger means the Moore–Penrose inverse. No
randomness, full-rank assumption on the sketches, or invertibility of the core is required.

Source: M. P. Karpowicz and G. Strang, *Generalized Inverses of Matrix Products: From Fundamental
Subspaces to Randomized Decompositions*, arXiv:2602.00386v1, §5.1, Theorem 4, (12)–(13), p. 10
(https://arxiv.org/pdf/2602.00386v1). -/
theorem sketch_moorePenrose_eq_iff_rank {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n ℝ) (P : Matrix m p ℝ) (Q : Matrix n q ℝ) :
    (Pᵀ * A).moorePenrose * (Pᵀ * A * Q) * (A * Q).moorePenrose = A.moorePenrose ↔
      (Pᵀ * A).rank = A.rank ∧ (A * Q).rank = A.rank := by
  let L := Pᵀ * A
  let R := A * Q
  let U := A.moorePenrose
  let X := L.moorePenrose
  let Y := R.moorePenrose
  let S := X * L
  let T := R * Y
  have a := isMoorePenroseInverse_moorePenrose A
  have l := isMoorePenroseInverse_moorePenrose L
  have r := isMoorePenroseInverse_moorePenrose R
  change X * (L * Q) * Y = U ↔ L.rank = A.rank ∧ R.rank = A.rank
  constructor
  · intro eq
    have bound : A.rank ≤ (L * Q).rank := calc
      A.rank = (A * U * A).rank := congrArg rank a.1.symm
      _ ≤ U.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      _ = (X * (L * Q) * Y).rank := congrArg rank eq.symm
      _ ≤ (L * Q).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    refine ⟨le_antisymm (rank_mul_le_right _ _) (bound.trans (rank_mul_le_left _ _)), ?_⟩
    rw [show L * Q = Pᵀ * R from Matrix.mul_assoc ..] at bound
    exact le_antisymm (rank_mul_le_left _ _) (bound.trans (rank_mul_le_right _ _))
  · rintro ⟨hl, hr⟩
    have tA : T * A = A := SketchRecovery.fix_columns A Q T hr r.1
    have sL : S * Lᵀ = Lᵀ := by
      have eq : L * S = L := by change L * (X * L) = L; rw [← Matrix.mul_assoc, l.1]
      simpa only [transpose_mul L, show Sᵀ = S from l.2.2.2] using congrArg transpose eq
    have tr : Lᵀ = Aᵀ * P := by simp [L, transpose_mul]
    have sA : S * Aᵀ = Aᵀ := by
      apply SketchRecovery.fix_columns Aᵀ P S
      · rw [← tr, rank_transpose, rank_transpose, hl]
      · rwa [← tr]
    have tAT : Aᵀ * T = Aᵀ := by
      simpa only [transpose_mul T, show Tᵀ = T from r.2.2.1] using congrArg transpose tA
    have row : Aᵀ * Uᵀ * U = U := by rw [← transpose_mul, a.2.2.2, a.2.1]
    have col : U * (Uᵀ * Aᵀ) = U := by rw [← transpose_mul, a.2.2.1, ← Matrix.mul_assoc, a.2.1]
    have sU : S * U = U := calc
      S * U = S * (Aᵀ * Uᵀ * U) := by rw [row]
      _ = U := by rw [← Matrix.mul_assoc S, ← Matrix.mul_assoc S, sA, row]
    have uT : U * T = U := calc
      U * T = U * (Uᵀ * Aᵀ) * T := by rw [col]
      _ = U := by rw [Matrix.mul_assoc, Matrix.mul_assoc Uᵀ Aᵀ, tAT, col]
    have core : L * U * R = L * Q := by
      calc
        _ = Pᵀ * (A * U * A) * Q := by simp only [L, R, Matrix.mul_assoc]
        _ = L * Q := by rw [a.1]
    calc
      _ = (S * U) * T := by rw [← core]; simp only [S, T, Matrix.mul_assoc]
      _ = U := by rw [sU, uT]

end Matrix
