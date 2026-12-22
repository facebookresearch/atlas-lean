/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import MathlibExt.LinearAlgebra.Matrix.DetDerivative

/-!
# Grinberg's principal-minor identity

Right and left eigenvectors for the same scalar relate a deleted principal minor to the
formal derivative of the characteristic polynomial. The proof uses no division: in particular
neither an eigenbasis nor a nonzero pairing of the two vectors is required.
-/

namespace Matrix

open Polynomial

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

-- Replace row i by the j-th coordinate functional. Cramer's rule then compares two
-- entries of column i of the original adjugate, without cancelling any scalar.
private lemma right_kernel_cross (B : Matrix ι ι R) (v : ι → R) (hv : B *ᵥ v = 0)
    (i j k : ι) : v j * B.adjugate k i = v k * B.adjugate j i := by
  let D := B.updateRow i (Pi.single j 1)
  have hD : D *ᵥ v = Pi.single i (v j) := by
    rw [updateRow_mulVec, hv, single_dotProduct, one_mul]
    rfl
  have h := congrArg (fun x : ι → R => D.adjugate *ᵥ x) hD
  change D.adjugate *ᵥ (D *ᵥ v) = D.adjugate *ᵥ Pi.single i (v j) at h
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_single] at h
  have e := congrFun h k
  change D.det * v k = D.adjugate k i * v j at e
  rw [adjugate_apply, show D.det = B.adjugate j i from (adjugate_apply B j i).symm] at e
  simpa only [D, updateRow_idem, ← adjugate_apply, mul_comm] using e.symm

/-- For right and left null vectors `v` and `w` over a commutative ring, the outer product
`v wᵀ` times the trace of the adjugate equals the adjugate times `wᵀ v`, entry by entry.
This identity requires no nonzero pairing. -/
public lemma trace_adjugate_kernel (B : Matrix ι ι R) (v w : ι → R)
    (hv : B *ᵥ v = 0) (hw : w ᵥ* B = 0) (i j : ι) :
    v i * w j * B.adjugate.trace = (w ⬝ᵥ v) * B.adjugate i j := by
  have ht : Bᵀ *ᵥ w = 0 := by rwa [mulVec_transpose]
  simp only [trace, diag_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hl := right_kernel_cross Bᵀ w ht k j k
  rw [← adjugate_transpose] at hl
  change w j * B.adjugate k k = w k * B.adjugate k j at hl
  calc
    _ = v i * (w j * B.adjugate k k) := mul_assoc ..
    _ = w k * (v i * B.adjugate k j) := by rw [hl, mul_left_comm]
    _ = _ := by rw [right_kernel_cross B v hv j i k, mul_assoc]

/-- At any scalar `r` over a commutative ring, the formal derivative of the characteristic
polynomial of `A` evaluates to the trace of the adjugate of `r I - A`. -/
public lemma eval_derivative_charpoly (A : Matrix ι ι R) (r : R) :
    A.charpoly.derivative.eval r = (scalar ι r - A).adjugate.trace := by
  have hder : (of fun i j => derivative (A.charmatrix i j)) = (1 : Matrix ι ι R[X]) := by
    ext i j
    by_cases e : i = j <;> simp [charmatrix_apply, diagonal_apply, Matrix.one_apply, e]
  have heval : (evalRingHom r).mapMatrix A.charmatrix = scalar ι r - A := by
    ext i j
    by_cases e : i = j <;> simp [scalar_apply, e]
  rw [charpoly, derivative_det_eq_trace_adjugate_mul, hder, Matrix.mul_one, ← coe_evalRingHom,
    AddMonoidHom.map_trace]
  change ((evalRingHom r).mapMatrix A.charmatrix.adjugate).trace = _
  rw [RingHom.map_adjugate, heval]

/-- **Grinberg's left and right eigenvector identity for principal minors.**
Let $A$ be a square matrix over a commutative ring, $Av=rv$, and $w^{\mathsf T}A=rw^{\mathsf T}$.
Write $p_A$ for the characteristic polynomial and $M_j$ for the minor obtained by deleting row
and column $j$. Then $v_jw_j p'_A(r)=(w^{\mathsf T}v)p_{M_j}(r)$. No diagonalizability,
simplicity, or normalization hypothesis is required.

Source: P. B. Denton, S. J. Parke, T. Tao and X. Zhang, *Eigenvectors from eigenvalues: a survey
of a basic identity in linear algebra*, Bull. Amer. Math. Soc. 59 (2022), 31–58
(https://doi.org/10.1090/bull/1722), read in
[arXiv:1908.03795v3](https://arxiv.org/pdf/1908.03795v3), §2.1, Remark 5, pp. 7–8,
attributed there to D. Grinberg. -/
public theorem eigenvector_principal_minor_identity {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (r : R) (v w : Fin (n + 1) → R) (hv : A *ᵥ v = r • v) (hw : w ᵥ* A = r • w)
    (j : Fin (n + 1)) :
    v j * w j * A.charpoly.derivative.eval r =
      (w ⬝ᵥ v) * (A.submatrix j.succAbove j.succAbove).charpoly.eval r := by
  let B := scalar (Fin (n + 1)) r - A
  have h₁ : B *ᵥ v = 0 := by
    simp [B, sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, hv]
  have h₂ : w ᵥ* B = 0 := by
    simp [B, vecMul_sub, scalar_apply, ← smul_one_eq_diagonal, vecMul_smul, hw]
  have hdiag : B.adjugate j j = (A.submatrix j.succAbove j.succAbove).charpoly.eval r := by
    rw [adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
      eval_charpoly]
    congr 1
    change (diagonal (fun _ => r)).submatrix j.succAbove j.succAbove - _ = _
    rw [submatrix_diagonal _ _ j.succAbove_right_injective]; rfl
  rw [eval_derivative_charpoly, ← hdiag]
  exact trace_adjugate_kernel B v w h₁ h₂ j j

end Matrix
