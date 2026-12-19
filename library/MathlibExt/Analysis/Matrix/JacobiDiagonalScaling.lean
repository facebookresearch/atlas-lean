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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobi scaling compared with arbitrary positive diagonal scaling

The Jacobi normalization of a positive definite matrix is unchanged if one first performs a
positive diagonal congruence. For the competitor $B$ we bound its diagonal entries by the
operator norm of $B$, and their reciprocals by that of its inverse. This controls both the
Jacobi scaling and its inverse without a dimension-dependent constant.
-/

open scoped Matrix.Norms.L2Operator

namespace Matrix
namespace JacobiScaling

variable {n : ℕ}
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private lemma diag_le_norm (A : M n) (i : Fin n) : A i i ≤ ‖A‖ := by
  let x : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i (1 : ℝ)
  let y := (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ x.ofLp)
  have hy : y i = A i i := by change (A *ᵥ Pi.single i 1) i = _; rw [mulVec_single_one]; rfl
  have hb : ‖y‖ ≤ ‖A‖ * ‖x‖ := A.l2_opNorm_mulVec x
  calc
    A i i ≤ |A i i| := le_abs_self _
    _ = ‖y i‖ := by rw [hy]; rfl
    _ ≤ ‖y‖ := PiLp.norm_apply_le y i
    _ ≤ ‖A‖ := by simpa [x] using hb

-- Cauchy–Schwarz for the B-inner product applied to eᵢ and B⁻¹eᵢ.
private lemma inv_diag_le (B : M n) (hB : B.PosDef) (i : Fin n) : (B i i)⁻¹ ≤ ‖B⁻¹‖ := by
  let x : Fin n → ℝ := Pi.single i 1
  let y := B⁻¹ *ᵥ x
  have hy : B *ᵥ y = x := by
    rw [show B *ᵥ y = (B * B⁻¹) *ᵥ x from B.mulVec_mulVec _ _,
      B.mul_nonsing_inv ((B.isUnit_iff_isUnit_det).mp hB.isUnit), one_mulVec]
  have hcs := hB.star_dotProduct_mulVec_mul_le x y
  change (x ⬝ᵥ B *ᵥ y) * (x ⬝ᵥ B *ᵥ y) ≤ (x ⬝ᵥ B *ᵥ x) * (y ⬝ᵥ B *ᵥ y) at hcs
  rw [hy] at hcs
  have hx : x ⬝ᵥ x = 1 := by simp [x]
  have hd : x ⬝ᵥ B *ᵥ x = B i i := by simp [x]
  have hi : y ⬝ᵥ x = B⁻¹ i i := by simp [x, y]
  rw [hx, hd, hi, one_mul, mul_comm (B i i)] at hcs
  calc
    (B i i)⁻¹ ≤ B⁻¹ i i := (inv_le_iff_one_le_mul₀ (hB.diag_pos (i := i))).mpr hcs
    _ ≤ _ := diag_le_norm _ _

private lemma norm_congruence (P B : M n) : ‖P * B * P‖ ≤ ‖P‖ ^ 2 * ‖B‖ := by
  calc
    ‖P * B * P‖ ≤ ‖P * B‖ * ‖P‖ := l2_opNorm_mul _ _
    _ ≤ (‖P‖ * ‖B‖) * ‖P‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = _ := by ring

private lemma normalized (B : M n) (hB : B.PosDef) :
    let R := diagonal fun i => (Real.sqrt (B i i))⁻¹
    ‖R * B * R‖ * ‖(R * B * R)⁻¹‖ ≤ (‖B‖ * ‖B⁻¹‖) ^ 2 := by
  intro R
  let S := diagonal fun i => Real.sqrt (B i i)
  have hi : R⁻¹ = S := by
    apply inv_eq_right_inv
    rw [diagonal_mul_diagonal]; ext i j; by_cases h : i = j
    · subst j; simp [ne_of_gt (Real.sqrt_pos.mpr hB.diag_pos)]
    · simp [h]
  have hR : ‖R‖ ≤ Real.sqrt ‖B⁻¹‖ := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i; apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hB.diag_pos.le]
    exact inv_diag_le B hB i
  have hS : ‖S‖ ≤ Real.sqrt ‖B‖ := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i; rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (diag_le_norm B i)
  have h₁ : ‖R * B * R‖ ≤ ‖B⁻¹‖ * ‖B‖ := by
    apply (norm_congruence R B).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hR 2).trans_eq (Real.sq_sqrt (norm_nonneg _))
  have h₂ : ‖(R * B * R)⁻¹‖ ≤ ‖B‖ * ‖B⁻¹‖ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hi, ← Matrix.mul_assoc]
    apply (norm_congruence S B⁻¹).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hS 2).trans_eq (Real.sq_sqrt (norm_nonneg _))
  exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans_eq (by ring)

end JacobiScaling

open JacobiScaling in
/-- **Jacobi scaling is within the square of optimal diagonal conditioning.** For a real
symmetric positive definite matrix $K$, set $J_{ii}=1/\sqrt{K_{ii}}$ with $J$ diagonal. For
every positive diagonal $D$, the spectral condition number of $JKJ$ is at most the square of
that of $DKD$, where $\kappa_2(B)=\|B\|_2\|B^{-1}\|_2$ uses the Euclidean operator norm.

Source: A. Jambulapati, J. Li, C. Musco, A. Sidford and K. Tian, *Fast and Near-Optimal Diagonal
Preconditioning*, read in arXiv:2008.01722v2, §3, (4) and Proposition 2, printed pp. 7–8
(https://arxiv.org/pdf/2008.01722v2#page=9). They bound the Jacobi condition number by the
square of the optimum for real positive definite matrices. The comparison with each positive
diagonal scaling follows from that bound; the zero-dimensional norm-product case is derived
here.

Source: A. Jambulapati, J. Li, C. Musco, K. Shiragur, A. Sidford and K. Tian, *Structured
Semidefinite Programming for Recovering Structured Preconditioners*, Advances in Neural Information
Processing Systems 36 (2023), 16991–17007 (https://doi.org/10.52202/075280-0743), the merger of
arXiv:2008.01722 with arXiv:1812.06295; its arXiv version, arXiv:2310.18265v1, Appendix C, (41)
and Proposition 7, printed p. 55 (https://arxiv.org/pdf/2310.18265v1#page=57), states the same
optimal-scaling bound. -/
public theorem jacobi_condition_le_sq_diagonal_scaling {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.PosDef) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    let J := diagonal (fun i => (Real.sqrt (K i i))⁻¹)
    let B := diagonal d * K * diagonal d
    ‖J * K * J‖ * ‖(J * K * J)⁻¹‖ ≤ (‖B‖ * ‖B⁻¹‖) ^ 2 := by
  intro J B
  let D := diagonal d
  let R := diagonal (fun i => (Real.sqrt (B i i))⁻¹)
  have hdU : IsUnit D := isUnit_diagonal.mpr <| Pi.isUnit_iff.mpr fun i =>
    isUnit_iff_ne_zero.mpr (hd i).ne'
  have hB : B.PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hdU).mpr hK
    simpa [D, B, star_eq_conjTranspose] using h
  have he (i : Fin n) : Real.sqrt (B i i) = d i * Real.sqrt (K i i) := by
    change Real.sqrt ((diagonal d * K * diagonal d) i i) = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, ← sq,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hd i).le]
  have hr (i : Fin n) : (Real.sqrt (B i i))⁻¹ * d i = (Real.sqrt (K i i))⁻¹ := by
    rw [he]; field_simp [(hd i).ne', (Real.sqrt_pos.mpr (hK.diag_pos (i := i))).ne']
  have hRD : R * D = J := by rw [diagonal_mul_diagonal]; exact congrArg diagonal (funext hr)
  have hDR : D * R = J := by
    rw [diagonal_mul_diagonal]; apply congrArg diagonal; funext i; exact (mul_comm _ _).trans (hr i)
  have hcon : R * B * R = J * K * J := by
    change R * (D * K * D) * R = _
    rw [← Matrix.mul_assoc R (D * K) D, ← Matrix.mul_assoc R D K, hRD, Matrix.mul_assoc, hDR]
  have h := normalized B hB
  change ‖R * B * R‖ * ‖(R * B * R)⁻¹‖ ≤ _ at h
  rwa [hcon] at h

end Matrix
