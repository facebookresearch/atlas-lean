/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import MathlibExt.LinearAlgebra.Matrix.DetDerivative

/-!
# A Hermitian compression determinant from a unit null vector

Append a unit null vector to the columns of a rectangular matrix. Compute the first variation
at zero of the resulting square congruence of the characteristic pencil in two ways: by
multiplicativity of determinants, and by differentiating a single surviving row. This works
even when the bordered matrix is singular or the zero eigenvalue has higher multiplicity.
-/

namespace Matrix

open Polynomial

-- Only the differentiated last row can survive at zero.
private lemma affine_first_variation {R : Type*} [CommRing R]
    (n : ℕ) (G H : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hrow : ∀ j, H (Fin.last n) j = 0) (hcol : ∀ i, H i (Fin.last n) = 0) :
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) R[X] :=
      of fun i j => X * C (G i j) - C (H i j)
    T.det.derivative.eval 0 =
      G (Fin.last n) (Fin.last n) * (-1 : R) ^ n * (H.submatrix Fin.castSucc Fin.castSucc).det := by
  classical
  intro T
  let A (i : Fin (n + 1)) := (-H).updateRow i (G i)
  have heval (i : Fin (n + 1)) :
      (evalRingHom (0 : R)) (T.updateRow i (fun j => (T i j).derivative)).det = (A i).det := by
    rw [RingHom.map_det]
    congr 1
    ext k j
    change eval 0 ((T.updateRow i (fun j => (T i j).derivative)) k j) = A i k j
    by_cases hk : k = i <;> simp [A, T, updateRow_apply, hk]
  have hminor : (A (Fin.last n)).submatrix Fin.castSucc Fin.castSucc =
      -(H.submatrix Fin.castSucc Fin.castSucc) := by
    ext i j
    simp [A, submatrix_apply, updateRow_apply, Fin.ne_of_lt (Fin.castSucc_lt_last i)]
  change (evalRingHom (0 : R)) T.det.derivative = _
  rw [derivative_det_eq_sum_det_updateRow, map_sum]
  simp_rw [heval]
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [det_succ_column _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · simp [Fin.succAbove_last, hminor, det_neg, A, ← two_mul, pow_mul, mul_assoc]
    · intro i _ hi
      simp [A, updateRow_apply, hi, hcol]
    · simp
  · intro i _ hi
    apply det_eq_zero_of_row_eq_zero (Fin.last n)
    intro j
    simp [A, updateRow_apply, Ne.symm hi, hrow]
  · simp

-- Taking determinants before differentiating introduces the squared norm of the border.
private lemma congruence_first_variation {N : Type*} [Fintype N] [DecidableEq N]
    (A S : Matrix N N ℂ) :
    let G := Sᴴ * S
    let H := Sᴴ * A * S
    let T := of fun i j => X * C (G i j) - C (H i j)
    T.det.derivative.eval 0 = A.charpoly.derivative.eval 0 * (Complex.normSq S.det : ℂ) := by
  intro G H T
  have pencil : T = C.mapMatrix Sᴴ * A.charmatrix * C.mapMatrix S := by
    simp only [charmatrix, RingHom.mapMatrix_apply, Matrix.mul_sub, Matrix.sub_mul, scalar_apply,
      ← smul_eq_mul_diagonal, smul_mul, ← Matrix.map_mul]
    rfl
  rw [pencil, det_mul, det_mul, ← C.map_det, ← C.map_det, ← charpoly, det_conjTranspose]
  simp only [derivative_mul, derivative_C, zero_mul, mul_zero, zero_add, add_zero, eval_mul,
    eval_C, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ac_rfl

/-- **Determinant of a Hermitian compression along a unit null vector.**
Let $A$ be a complex Hermitian matrix of order $n+1$ with $Av=0$ and $v^*v=1$. For any
$(n+1)\times n$ matrix $B$, let $S=[B\ v]$ be the square matrix obtained by appending $v$ as
its last column. Then $\det(B^*AB)=(-1)^n p_A'(0)\lvert\det S\rvert^2$, where $p_A$ is the
characteristic polynomial. There is no rank assumption on $B$ or simplicity assumption on zero.

Source: P. B. Denton, S. J. Parke, T. Tao and X. Zhang, *Eigenvectors from eigenvalues: a survey
of a basic identity in linear algebra*, Bull. Amer. Math. Soc. 59 (2022), 31–58
(https://doi.org/10.1090/bull/1722), read in
[arXiv:1908.03795v3](https://arxiv.org/pdf/1908.03795v3), §2.5, Lemma 13, p. 12. -/
public theorem IsHermitian.det_compression_of_unit_null {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.IsHermitian)
    (B : Matrix (Fin (n + 1)) (Fin n) ℂ) (v : Fin (n + 1) → ℂ)
    (hv : A *ᵥ v = 0) (hunit : star v ⬝ᵥ v = 1) :
    let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := of fun i => Fin.snoc (B i) (v i)
    (Bᴴ * A * B).det =
      (-1 : ℂ) ^ n * A.charpoly.derivative.eval 0 * (Complex.normSq S.det : ℂ) := by
  intro S
  have hSv : S.col (Fin.last n) = v := by ext i; simp [S, col]
  have hc : (Sᴴ * A * S).col (Fin.last n) = 0 := by
    rw [col_mul_eq_mulVec_col, hSv, ← mulVec_mulVec, hv, mulVec_zero]
  have hH : (Sᴴ * A * S).IsHermitian := by
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hr (j : Fin (n + 1)) : (Sᴴ * A * S) (Fin.last n) j = 0 := by
    rw [← hH.eq, conjTranspose_apply]; exact (congrArg star (congrFun hc j)).trans (star_zero _)
  have hG : (Sᴴ * S) (Fin.last n) (Fin.last n) = 1 := by
    simpa [Matrix.mul_apply, S, conjTranspose_apply, dotProduct] using hunit
  have hB : (Sᴴ * A * S).submatrix Fin.castSucc Fin.castSucc = Bᴴ * A * B := by
    ext i j
    simp [Matrix.mul_apply, submatrix_apply, S, conjTranspose_apply]
  have e := affine_first_variation n (Sᴴ * S) (Sᴴ * A * S) hr (fun i => congrFun hc i)
  dsimp only at e
  rw [congruence_first_variation A S, hG, one_mul, hB] at e
  calc
    _ = ((-1 : ℂ) ^ n * (-1) ^ n) * (Bᴴ * A * B).det := by rw [← mul_pow]; simp
    _ = _ := by rw [mul_assoc, ← e, mul_assoc]
end Matrix
