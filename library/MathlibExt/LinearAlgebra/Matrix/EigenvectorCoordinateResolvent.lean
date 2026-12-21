/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# An eigenvector coordinate from the resolvent of a principal submatrix

Deleting one row of the eigenvector equation leaves a linear system for the other coordinates.
When its coefficient matrix is invertible, solving that system and normalizing the vector
gives the squared magnitude of the deleted coordinate, without diagonalizing the submatrix.
-/

namespace Matrix

open Complex

-- Solve the eigenvector equation on the rows other than j. This does not use the j-th row
-- or any relation between the j-th row and the j-th column.
private lemma eigenvector_tail_eq {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (z : ℂ) (v : Fin (n + 1) → ℂ) (hv : A *ᵥ v = z • v) (j : Fin (n + 1))
    (hz : (A.submatrix j.succAbove j.succAbove).charpoly.eval z ≠ 0) :
    let R := scalar (Fin n) z - A.submatrix j.succAbove j.succAbove
    let x := fun k => A (j.succAbove k) j
    v ∘ j.succAbove = v j • (R⁻¹ *ᵥ x) := by
  intro R x
  let w := v ∘ j.succAbove
  have hsys : R *ᵥ w = v j • x := by
    rw [sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
    funext i
    have hi := congrFun hv (j.succAbove i)
    change ∑ k, A (j.succAbove i) k * v k = z * v (j.succAbove i) at hi
    rw [Fin.sum_univ_succAbove _ j] at hi
    change z * v (j.succAbove i) - ∑ k, A (j.succAbove i) (j.succAbove k) * v (j.succAbove k) =
      v j * A (j.succAbove i) j
    rw [← hi, add_sub_cancel_right, mul_comm]
  have hinv : IsUnit R.det := isUnit_iff_ne_zero.mpr (by rwa [eval_charpoly] at hz)
  simpa only [mulVec_mulVec, nonsing_inv_mul _ hinv, one_mulVec, mulVec_smul] using
    congrArg (fun t => R⁻¹ *ᵥ t) hsys

/-- **Squared eigenvector coordinate from the resolvent of a principal submatrix.**
Let $Av=zv$ for a complex matrix and a Euclidean unit vector. Delete row and column $j$ to
obtain $M$, and let $x$ be column $j$ with entry $j$ removed. If $p_M(z)\ne0$, then
$|v_j|^2=1/(1+\|(zI-M)^{-1}x\|_2^2)$.

Source: P. B. Denton, S. J. Parke, T. Tao and X. Zhang, *Eigenvectors from eigenvalues: a survey
of a basic identity in linear algebra*, Bull. Amer. Math. Soc. 59 (2022), 31–58
(https://doi.org/10.1090/bull/1722), read in
[arXiv:1908.03795v3](https://arxiv.org/pdf/1908.03795v3), §2.6, Lemma 15, pp. 13–14.
For a Hermitian matrix and the first coordinate, the proof gives the single squared norm here;
display (23) has an additional outer sum around the full quadratic form. The arbitrary complex
matrix and coordinate version is derived here. -/
public theorem eigenvector_coordinate_normSq_eq_resolvent {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (z : ℂ) (v : Fin (n + 1) → ℂ)
    (hv : A *ᵥ v = z • v) (hu : ∑ i, normSq (v i) = 1) (j : Fin (n + 1))
    (hz : (A.submatrix j.succAbove j.succAbove).charpoly.eval z ≠ 0) :
    let R := scalar (Fin n) z - A.submatrix j.succAbove j.succAbove
    let x := fun k => A (j.succAbove k) j
    normSq (v j) = 1 / (1 + ∑ k, normSq ((R⁻¹ *ᵥ x) k)) := by
  intro R x
  let y := R⁻¹ *ᵥ x
  have ht := eigenvector_tail_eq A z v hv j hz
  have he (k : Fin n) : v (j.succAbove k) = v j * y k := congrFun ht k
  rw [Fin.sum_univ_succAbove _ j] at hu
  simp only [he, normSq_mul, ← Finset.mul_sum] at hu
  have hnonneg : 0 ≤ ∑ k, normSq (y k) := Finset.sum_nonneg fun k _ => normSq_nonneg _
  apply (eq_div_iff (show 1 + ∑ k, normSq (y k) ≠ 0 by linarith)).mpr
  simpa only [mul_add, mul_one] using hu

end Matrix
