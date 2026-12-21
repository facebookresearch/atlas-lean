/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Linarith

/-!
# Sylvester's criterion for positive definite matrices

For a real symmetric or complex Hermitian matrix, positivity of its leading principal minors
characterizes positive definiteness. The induction adds a last row and column: the determinant
of the one-entry Schur complement is the ratio of two successive leading principal minors.
-/

@[expose] public section

namespace Matrix

open scoped ComplexOrder

/-- The leading `k × k` principal submatrix of `A`: the submatrix on the
first `k` rows and columns. -/
def leadingPrincipalSubmatrix {α : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) α)
    (k : ℕ) (hk : k ≤ n) : Matrix (Fin k) (Fin k) α :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- The full leading principal submatrix is the matrix itself. -/
theorem leadingPrincipalSubmatrix_self {α : Type*} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) α) :
    leadingPrincipalSubmatrix A n (Nat.le_refl n) = A := by
  ext i j
  simp [leadingPrincipalSubmatrix, Matrix.submatrix_apply]

private theorem posDef_of_leadingPrincipalMinors_pos {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A.IsHermitian)
    (h : ∀ k : Fin n, 0 < (A.leadingPrincipalSubmatrix (k.val + 1) k.isLt).det) : A.PosDef := by
  induction n with
  | zero =>
    exact PosDef.of_dotProduct_mulVec_pos hA fun x hx => (hx (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    -- Split off the last row and column; B is the preceding leading block.
    let B := A.submatrix Fin.castSucc Fin.castSucc
    have hB : B.PosDef := ih B (hA.submatrix _) fun k => h k.castSucc
    let e := (finSumFinEquiv (m := n) (n := 1)).symm
    let M := A.reindex e e
    have hM : M.IsHermitian := hA.submatrix e.symm
    have hdetM : 0 < M.det := by
      rw [det_reindex_self]
      simpa [leadingPrincipalSubmatrix_self] using h (Fin.last n)
    have htop : M.toBlocks₁₁ = B := by
      ext i j
      change A (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = _
      simp only [finSumFinEquiv_apply_left]; rfl
    let U := M.toBlocks₁₂
    let D := M.toBlocks₂₂
    have hblocks : fromBlocks B U Uᴴ D = M := by
      have h := hM
      rw [← fromBlocks_toBlocks M, isHermitian_fromBlocks_iff] at h
      rw [← fromBlocks_toBlocks M, htop, h.2.1]
    let _ := hB.isUnit.invertible
    let S := D - Uᴴ * B⁻¹ * U
    have hdetS : 0 < S.det := by
      apply (mul_pos_iff_of_pos_left hB.det_pos).mp
      calc 0 < M.det := hdetM
           _ = B.det * S.det := by rw [← hblocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    have hS : S.PosSemidef := by
      have hdiag : S = diagonal (fun _ : Fin 1 => S.det) := by
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, diagonal_apply_eq, det_fin_one]
      rw [hdiag]
      exact PosSemidef.diagonal fun _ => hdetS.le
    -- The Schur complement gives semidefiniteness, and the full minor rules out a kernel.
    have hMpsd : M.PosSemidef := hblocks ▸ (PosDef.fromBlocks₁₁ U D hB).mpr hS
    have hMpd := hMpsd.posDef_iff_det_ne_zero.mpr hdetM.ne'
    simpa [M, reindex_apply, submatrix_submatrix] using hMpd.submatrix e.injective

/-- A block matrix with a positive definite top-left block and a positive
definite Schur complement is positive definite. This is the one-step
induction step of Sylvester's criterion, stated for a `1 × 1`
bottom-right block. -/
theorem PosDef.fromBlocks {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {u : Matrix (Fin n) (Fin 1) ℝ} {D : Matrix (Fin 1) (Fin 1) ℝ}
    (hB : B.PosDef) (hD : D.IsHermitian)
    (hS : (D - uᴴ * B⁻¹ * u).PosDef) :
    (Matrix.fromBlocks B u uᴴ D).PosDef := by
  let _ := hB.isUnit.invertible
  refine PosDef.of_dotProduct_mulVec_pos (IsHermitian.fromBlocks hB.isHermitian rfl hD)
    fun x hx => ?_
  have hx' : x = Sum.elim (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j)) := by
    funext i
    cases i <;> rfl
  rw [hx', Matrix.dotProduct_mulVec,
    Matrix.schur_complement_eq₁₁ u D _ _ hB.isHermitian]
  set y := fun i => x (Sum.inl i) with hy
  set z := fun j => x (Sum.inr j) with hz
  set w := y + (B⁻¹ * u) *ᵥ z with hw
  have h1 : 0 ≤ (star w) ᵥ* B ⬝ᵥ w := by
    rw [← Matrix.dotProduct_mulVec]
    exact hB.posSemidef.dotProduct_mulVec_nonneg w
  have h2 : 0 ≤ (star z) ᵥ* (D - uᴴ * B⁻¹ * u) ⬝ᵥ z := by
    rw [← Matrix.dotProduct_mulVec]
    exact hS.posSemidef.dotProduct_mulVec_nonneg z
  by_cases hz0 : z = 0
  · have hy0 : y ≠ 0 := by
      intro hy0
      apply hx
      funext i
      cases i <;> simp [hx', hy0, hz0]
    have hw_eq : w = y := by simp [hw, hz0]
    have h1pos : 0 < (star w) ᵥ* B ⬝ᵥ w := by
      rw [hw_eq, ← Matrix.dotProduct_mulVec]
      exact hB.dotProduct_mulVec_pos hy0
    have h2eq : (star z) ᵥ* (D - uᴴ * B⁻¹ * u) ⬝ᵥ z = 0 := by simp [hz0]
    linarith
  · have h2pos : 0 < (star z) ᵥ* (D - uᴴ * B⁻¹ * u) ⬝ᵥ z := by
      rw [← Matrix.dotProduct_mulVec]
      exact hS.dotProduct_mulVec_pos hz0
    linarith

/-- **Sylvester's criterion**: a Hermitian real matrix is positive
definite if and only if all of its leading principal minors are
positive. The Hermitian hypothesis is essential: `!![1, 2; 0, 1]` has
leading minors `1` and `1` but is not Hermitian, hence not positive
definite. -/
theorem posDef_iff_leadingPrincipalMinors_pos :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsHermitian →
      (A.PosDef ↔ ∀ (k : ℕ) (hk : k ≤ n),
        0 < (leadingPrincipalSubmatrix A k hk).det) := by
  intro n A hA
  exact ⟨fun h k hk => (h.submatrix (Fin.castLE_injective hk)).det_pos,
    fun h => posDef_of_leadingPrincipalMinors_pos A hA fun k => h _ k.isLt⟩

/-- **Sylvester's criterion for complex Hermitian matrices.** A complex Hermitian matrix of
size $n$ is positive definite if and only if the determinants of its upper-left square blocks
of sizes $1$ through $n$ are positive real numbers.

Source: S. Binder and Z. Jiang, *Two Theorems on Hermitian Matrices*, Archive of Formal Proofs,
`Sylvester_Criterion.thy`, definition and theorem `sylvester_criterion`
(https://www.isa-afp.org/browser_info/current/AFP/Two_Hermitian_Results/Sylvester_Criterion.html).
The definition tests sizes zero through $n$. Omitting the size-zero determinant, which equals
one, gives the formulation here, including the empty matrix.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 7, §4.1. -/
theorem IsHermitian.posDef_iff_leadingPrincipalMinors_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ k : Fin n, 0 < (A.leadingPrincipalSubmatrix (k.val + 1) k.isLt).det :=
  ⟨fun h k => (h.submatrix (Fin.castLE_injective k.isLt)).det_pos,
    posDef_of_leadingPrincipalMinors_pos A hA⟩

end Matrix
