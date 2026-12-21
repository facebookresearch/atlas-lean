/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.Analysis.FunctionalAnalysis.SchurTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparsity and Jacobi scaling

A positive definite matrix with unit diagonal has entries of modulus at most one. Two estimates
on its Euclidean operator norm exploit its support: Schur's test uses the largest row count,
and Cauchy–Schwarz uses the square root of the total count. The remaining inverse-norm factor
is bounded by the condition number of any positive diagonal congruence of the original matrix.
-/

open Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix
namespace JacobiSparsity

variable {n : ℕ}
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private lemma corr_entry (A : M n) (hA : A.PosDef) (hu : ∀ i, A i i = 1) (i j : Fin n) :
    |A i j| ≤ 1 := by
  have h := hA.star_dotProduct_mulVec_mul_le (Pi.single i 1) (Pi.single j 1)
  have hs : A i j * A i j ≤ 1 := by simpa [hu] using h
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (A i j + 1)], by nlinarith [sq_nonneg (A i j - 1)]⟩

-- Scalar Cauchy–Schwarz in each row, followed by summation, is the squared Frobenius bound.
private lemma norm_le_of_rows_sq (A : M n) (r : Fin n → ℕ)
    (hr : ∀ i, ∑ j, (A i j) ^ 2 ≤ r i) : ‖A‖ ≤ Real.sqrt (↑(∑ i, r i) : ℝ) := by
  rw [l2_opNorm_def]; apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  change ‖toEuclideanLin A x‖ ^ 2 ≤ _
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_sum,
    EuclideanSpace.real_norm_sq_eq, sum_mul]
  apply sum_le_sum; intro i _
  change (∑ j, A i j * x j) ^ 2 ≤ _
  exact (sum_mul_sq_le_sq_mul_sq univ (A i) x.ofLp).trans <|
    mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun _ _ => sq_nonneg _)

private lemma norm_le_counts (A K : M n) (hA : A.PosDef) (hu : ∀ i, A i i = 1)
    (hz : ∀ i j, K i j = 0 → A i j = 0) :
    let r := fun i => (univ.filter fun j => K i j ≠ 0).card
    ‖A‖ ≤ min ((univ.sup r : ℕ) : ℝ) (Real.sqrt (↑(∑ i, r i) : ℝ)) := by
  intro r
  have entry (i j : Fin n) : ‖A i j‖ ≤ if K i j ≠ 0 then (1 : ℝ) else 0 := by
    by_cases h : K i j = 0
    · simp [h, hz i j h]
    · simpa [h, Real.norm_eq_abs] using corr_entry A hA hu i j
  have count (i : Fin n) : (∑ j, if K i j ≠ 0 then (1 : ℝ) else 0) = r i := sum_boole _ _
  have row (i : Fin n) : ∑ j, ‖A i j‖ ≤ (univ.sup r : ℕ) := by
    exact ((sum_le_sum fun j _ => entry i j).trans_eq (count i)).trans <|
      by exact_mod_cast (le_sup (f := r) (mem_univ i))
  have col (j : Fin n) : ∑ i, ‖A i j‖ ≤ (univ.sup r : ℕ) := by
    calc ∑ i, ‖A i j‖ = ∑ i, ‖A j i‖ := sum_congr rfl fun i _ => by
           rw [show A i j = A j i from hA.isHermitian.apply j i]
         _ ≤ _ := row j
  apply le_min
  · have h := MathlibExt.Analysis.FunctionalAnalysis.SchurTest.norm_matrix_l2_le A
      (by positivity) (by positivity) row col
    rwa [← sq, Real.sqrt_sq (by positivity)] at h
  · apply norm_le_of_rows_sq A r
    intro i; rw [← count]
    apply sum_le_sum; intro j _
    by_cases h : K i j = 0
    · simp [h, hz i j h]
    · simpa [h, sq_abs] using pow_le_pow_left₀ (abs_nonneg (A i j)) (corr_entry A hA hu i j) 2

-- For B = P A P with diagonal P and Aᵢᵢ = 1, pᵢ² = Bᵢᵢ ≤ ‖B‖. Thus the inverse
-- A⁻¹ = P B⁻¹ P has norm at most the condition number of B.
private lemma inverse_bound (A : M n) (hu : ∀ i, A i i = 1) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) :
    let P := diagonal p
    let B := P * A * P
    ‖A⁻¹‖ ≤ ‖B‖ * ‖B⁻¹‖ := by
  intro P B
  have hdiag (i : Fin n) : B i i = p i ^ 2 := by simp [B, P, mul_diagonal, diagonal_mul, hu, sq]
  have hP : ‖P‖ ≤ Real.sqrt ‖B‖ := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i; apply Real.le_sqrt_of_sq_le; rw [Real.norm_eq_abs, sq_abs, ← hdiag]
    let x : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i (1 : ℝ)
    let y := (EuclideanSpace.equiv (Fin n) ℝ).symm (B *ᵥ x.ofLp)
    have hy : y i = B i i := by change (B *ᵥ Pi.single i 1) i = _; rw [mulVec_single_one]; rfl
    have h := (PiLp.norm_apply_le y i).trans (B.l2_opNorm_mulVec x)
    exact (le_abs_self _).trans (by simpa [hy, x, Real.norm_eq_abs] using h)
  have hdet : IsUnit P.det := (P.isUnit_iff_isUnit_det).mp <|
    isUnit_diagonal.mpr <| Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (hp i).ne'
  have hback : P * B⁻¹ * P = A⁻¹ := by
    simp only [B, Matrix.mul_inv_rev, Matrix.mul_assoc, P.nonsing_inv_mul hdet, mul_one,
      P.mul_nonsing_inv_cancel_left _ hdet]
  rw [← hback]
  calc ‖P * B⁻¹ * P‖ ≤ ‖P * B⁻¹‖ * ‖P‖ := l2_opNorm_mul _ _
       _ ≤ (‖P‖ * ‖B⁻¹‖) * ‖P‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
       _ = ‖P‖ ^ 2 * ‖B⁻¹‖ := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right
         ((pow_le_pow_left₀ (norm_nonneg _) hP 2).trans_eq (Real.sq_sqrt (norm_nonneg _)))
         (norm_nonneg _)

end JacobiSparsity

open JacobiSparsity in
/-- **Sparsity bound for Jacobi diagonal scaling.** Let $K$ be real symmetric positive definite,
let $J$ be diagonal with $J_{ii}=1/\sqrt{K_{ii}}$, and let $D$ be any positive diagonal matrix.
If $m$ is the largest number of nonzero entries in a row of $K$ and $s$ is the total number of
nonzero entries, diagonal entries included, then $\kappa_2(JKJ)\le\min(m,\sqrt s)\kappa_2(DKD)$.
Here $\kappa_2(B)=\|B\|_2\|B^{-1}\|_2$ uses the Euclidean operator norm.

Source: A. Jambulapati, J. Li, C. Musco, A. Sidford and K. Tian, *Fast and Near-Optimal Diagonal
Preconditioning*, read in arXiv:2008.01722v2, §3, (4) and Proposition 1, printed p. 7
(https://arxiv.org/pdf/2008.01722v2#page=9). They compare to the optimal diagonal scaling,
strengthening the row-count bound attributed to van der Sluis. The comparison with every
competitor follows; the empty case with zero counts and zero norm product is derived here.

Source: A. Jambulapati, J. Li, C. Musco, K. Shiragur, A. Sidford and K. Tian, *Structured
Semidefinite Programming for Recovering Structured Preconditioners*, Advances in Neural Information
Processing Systems 36 (2023), 16991–17007 (https://doi.org/10.52202/075280-0743), the merger of
arXiv:2008.01722 with arXiv:1812.06295; its arXiv version, arXiv:2310.18265v1, Appendix C, (41)
and Proposition 6, printed p. 55 (https://arxiv.org/pdf/2310.18265v1#page=57), states the same
sparsity estimate. -/
public theorem jacobi_condition_le_sparsity_mul {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.PosDef) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    let r := fun i => (univ.filter fun j => K i j ≠ 0).card
    let J := diagonal (fun i => (Real.sqrt (K i i))⁻¹)
    let B := diagonal d * K * diagonal d
    ‖J * K * J‖ * ‖(J * K * J)⁻¹‖ ≤
      min ((univ.sup r : ℕ) : ℝ) (Real.sqrt (↑(∑ i, r i) : ℝ)) * (‖B‖ * ‖B⁻¹‖) := by
  intro r J B
  let A := J * K * J
  let p (i : Fin n) := d i * Real.sqrt (K i i)
  let P := diagonal p
  have hs (i : Fin n) : 0 < Real.sqrt (K i i) := Real.sqrt_pos.mpr hK.diag_pos
  have hJU : IsUnit J := isUnit_diagonal.mpr <| Pi.isUnit_iff.mpr fun i =>
    isUnit_iff_ne_zero.mpr (inv_pos.mpr (hs i)).ne'
  have hA : A.PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hJU).mpr hK
    simpa [A, J, star_eq_conjTranspose] using h
  have hu (i : Fin n) : A i i = 1 := by
    change (J * K * J) i i = 1; rw [mul_diagonal, diagonal_mul]
    field_simp [(hs i).ne']; nlinarith [Real.sq_sqrt (hK.diag_pos (i := i)).le]
  have hz (i j : Fin n) (h : K i j = 0) : A i j = 0 := by simp [A, J, mul_diagonal, diagonal_mul, h]
  have hPJ : P * J = diagonal d := by
    rw [diagonal_mul_diagonal]; apply congrArg diagonal; funext i
    exact mul_inv_cancel_right₀ (hs i).ne' _
  have hJP : J * P = diagonal d := by
    rw [diagonal_mul_diagonal]; apply congrArg diagonal; funext i
    change (Real.sqrt (K i i))⁻¹ * (d i * Real.sqrt (K i i)) = d i
    rw [mul_comm, mul_inv_cancel_right₀ (hs i).ne']
  have he : P * A * P = B := by
    change P * (J * K * J) * P = _
    rw [← Matrix.mul_assoc P (J * K) J, ← Matrix.mul_assoc P J K, hPJ, Matrix.mul_assoc, hJP]
  have hb := inverse_bound A hu p fun i => mul_pos (hd i) (hs i)
  change ‖A⁻¹‖ ≤ ‖P * A * P‖ * ‖(P * A * P)⁻¹‖ at hb
  rw [he] at hb
  exact mul_le_mul (norm_le_counts A K hA hu hz) hb (norm_nonneg _) (le_min (by positivity)
    (Real.sqrt_nonneg _))

end Matrix
