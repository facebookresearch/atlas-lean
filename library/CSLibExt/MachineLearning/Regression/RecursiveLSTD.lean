/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.RecursiveLeastSquares
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma

/-!
# Recursive LSTD computes the regularized LSTD solution

Least-squares temporal-difference learning (LSTD) fits the weights `θ` of a linear value function
`x ↦ φ(x) ⬝ᵥ θ` to transitions `(x_k, r_k, x_{k+1})`. With the features `φ_k = φ(x_k)` and
`φ'_k = φ(x_{k+1})` and the discount `γ`, it solves `A_t θ = b_t`, where

  `A_t = P_0⁻¹ + ∑_{k<t} φ_k (φ_k - γ φ'_k)ᵀ` and `b_t = P_0⁻¹ θ_0 + ∑_{k<t} r_k φ_k`.

Unlike the matrix of least squares, `A_t` is not symmetric and can be singular.

Recursive LSTD (`recursiveLSTD`) processes one transition at a time: it updates an estimate
`θ_k` and a matrix `P_k` by a rank-one (Sherman–Morrison) step with `u_k = φ_k - γ φ'_k`.
`recursiveLSTD_eq` shows that, whenever `A_0, …, A_t` are invertible, `P_t = A_t⁻¹` and
`θ_t = A_t⁻¹ b_t`, the regularized LSTD solution. Both are stated for an arbitrary sequence `u`.
With `u = φ` and `r_k = y_{k+1}` the recursion is recursive least squares,
`MathlibExt.Analysis.Control.RecursiveLeastSquares.rls`, and the two conclusions are those of
`rls_snd_eq_inv` and `rls_fst_eq` there, which obtain invertibility from positive definiteness.

## Implementation notes

* If `A_k` is invertible, the matrix determinant lemma
  (`Matrix.det_add_vecMulVec_of_isUnit_det`) gives
  `det A_{k+1} = det A_k * (1 + u_k ⬝ᵥ (A_k⁻¹ *ᵥ φ_k))`, so the step's denominator is nonzero
  exactly when `A_{k+1}` is invertible.
* The matrix step is Mathlib's Woodbury identity `Matrix.add_mul_mul_inv_eq_sub` for the rank-one
  update `A_k + φ_k u_kᵀ`.
* For the estimate, `A_{k+1}` maps `P_k φ_k` to `(1 + u_k ⬝ᵥ (P_k *ᵥ φ_k)) • φ_k`, so the step
  adds `r_k φ_k` to `A_k θ_k`.

## References

* S. J. Bradtke and A. G. Barto, *Linear Least-Squares Algorithms for Temporal Difference
  Learning*, Machine Learning 22 (1996) (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace Cslib.MachineLearning.RecursiveLSTD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Recursive LSTD.** Given vectors $\phi_k$ and $u_k$ (for LSTD, $\phi_k$ is the feature
vector of the $k$-th state and $u_k = \phi_k - \gamma \phi'_k$, with $\phi'_k$ that of the next
state and $\gamma$ the discount), rewards $r_k$, an initial estimate $\theta_0$ and an initial
matrix $P_0$, this is the pair $(\theta_t, P_t)$ obtained after $t$ steps of
$$\theta_{k+1} = \theta_k + \frac{r_k - u_k^\top \theta_k}{1 + u_k^\top P_k \phi_k}\, P_k \phi_k,
\qquad P_{k+1} = P_k - \frac{P_k \phi_k u_k^\top P_k}{1 + u_k^\top P_k \phi_k}.$$
With $u = \phi$ this is recursive least squares.

Source: introduced here. Background: S. J. Bradtke and A. G. Barto, *Linear Least-Squares
Algorithms for Temporal Difference Learning*, Machine Learning 22 (1996) (not read;
unverified). -/
noncomputable def recursiveLSTD (φ u : ℕ → n → ℝ) (r : ℕ → ℝ) (θ₀ : n → ℝ)
    (P₀ : Matrix n n ℝ) : ℕ → (n → ℝ) × Matrix n n ℝ
  | 0 => (θ₀, P₀)
  | k + 1 =>
    let θP := recursiveLSTD φ u r θ₀ P₀ k
    (θP.1 + ((r k - u k ⬝ᵥ θP.1) / (1 + u k ⬝ᵥ (θP.2 *ᵥ φ k))) • (θP.2 *ᵥ φ k),
      θP.2 - (1 + u k ⬝ᵥ (θP.2 *ᵥ φ k))⁻¹ • (θP.2 * vecMulVec (φ k) (u k) * θP.2))

-- If `A` and `A + φ uᵀ` are invertible, the Sherman–Morrison denominator is nonzero.
private theorem one_add_ne_zero {A : Matrix n n ℝ} (hA : IsUnit A.det) {φ u : n → ℝ}
    (hA' : IsUnit (A + vecMulVec φ u).det) : 1 + u ⬝ᵥ (A⁻¹ *ᵥ φ) ≠ 0 := by
  intro h
  rw [Matrix.det_add_vecMulVec_of_isUnit_det A φ u hA, h, mul_zero] at hA'
  exact not_isUnit_zero hA'

-- The Sherman–Morrison formula for `(A + φ uᵀ)⁻¹`, from Mathlib's Woodbury identity.
private theorem inv_add_vecMulVec {A : Matrix n n ℝ} (hA : IsUnit A.det) {φ u : n → ℝ}
    (hd : 1 + u ⬝ᵥ (A⁻¹ *ᵥ φ) ≠ 0) :
    (A + vecMulVec φ u)⁻¹ =
      A⁻¹ - (1 + u ⬝ᵥ (A⁻¹ *ᵥ φ))⁻¹ • (A⁻¹ * vecMulVec φ u * A⁻¹) := by
  set d := 1 + u ⬝ᵥ (A⁻¹ *ᵥ φ) with hd_def
  have hvec : vecMulVec φ u =
      replicateCol Unit φ * (1 : Matrix Unit Unit ℝ) * replicateRow Unit u := by
    rw [Matrix.mul_one, vecMulVec_eq Unit]
  have hS : (1 : Matrix Unit Unit ℝ)⁻¹ + replicateRow Unit u * A⁻¹ * replicateCol Unit φ =
      d • (1 : Matrix Unit Unit ℝ) := by
    ext i j
    simp only [inv_one, Matrix.add_apply, one_apply_eq, Matrix.mul_apply, replicateRow_apply,
      replicateCol_apply, mul_comm, Finset.mul_sum, hd_def, dotProduct, mulVec, mul_left_comm,
      Matrix.smul_apply, smul_eq_mul, one_mul, add_right_inj]
    exact Finset.sum_comm
  have hSu : IsUnit (d • (1 : Matrix Unit Unit ℝ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, det_one, Fintype.card_unit, pow_one,
      mul_one]
    exact hd.isUnit
  have hinv : (d • (1 : Matrix Unit Unit ℝ))⁻¹ = d⁻¹ • 1 :=
    inv_eq_right_inv (by rw [smul_mul_smul, Matrix.one_mul, mul_inv_cancel₀ hd, one_smul])
  rw [hvec, add_mul_mul_inv_eq_sub A _ _ _ ((isUnit_iff_isUnit_det A).mpr hA) isUnit_one
    (hS ▸ hSu), hS, hinv]
  simp only [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

-- One estimate step adds `r φ` to `A θ`, when `A P = 1` and the denominator is nonzero.
private theorem mulVec_step {A P : Matrix n n ℝ} (hAP : A * P = 1) (φ u θ : n → ℝ) (r : ℝ)
    (hd : 1 + u ⬝ᵥ (P *ᵥ φ) ≠ 0) :
    (A + vecMulVec φ u) *ᵥ (θ + ((r - u ⬝ᵥ θ) / (1 + u ⬝ᵥ (P *ᵥ φ))) • (P *ᵥ φ)) =
      A *ᵥ θ + r • φ := by
  have hg : (A + vecMulVec φ u) *ᵥ (P *ᵥ φ) = (1 + u ⬝ᵥ (P *ᵥ φ)) • φ := by
    rw [add_mulVec, mulVec_mulVec, hAP, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      add_smul, one_smul]
  rw [mulVec_add, mulVec_smul, hg, smul_smul, div_mul_cancel₀ _ hd, add_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, add_assoc, ← add_smul, add_sub_cancel]

-- The invariants `P_k = A_k⁻¹` and `A_k θ_k = b_k` of recursive LSTD.
private theorem recursiveLSTD_invariants (φ u : ℕ → n → ℝ) (r : ℕ → ℝ) (θ₀ : n → ℝ)
    (P₀ : Matrix n n ℝ) (t : ℕ)
    (hA : ∀ k ≤ t, IsUnit (P₀⁻¹ + ∑ j ∈ Finset.range k, vecMulVec (φ j) (u j)).det) :
    (recursiveLSTD φ u r θ₀ P₀ t).2 = (P₀⁻¹ + ∑ k ∈ Finset.range t, vecMulVec (φ k) (u k))⁻¹ ∧
      (P₀⁻¹ + ∑ k ∈ Finset.range t, vecMulVec (φ k) (u k)) *ᵥ (recursiveLSTD φ u r θ₀ P₀ t).1 =
        P₀⁻¹ *ᵥ θ₀ + ∑ k ∈ Finset.range t, r k • φ k := by
  induction t with
  | zero =>
    have h0 := hA 0 le_rfl
    simp only [Finset.range_zero, Finset.sum_empty, add_zero] at h0 ⊢
    exact ⟨(nonsing_inv_nonsing_inv _ (isUnit_nonsing_inv_det_iff.mp h0)).symm, rfl⟩
  | succ t ih =>
    obtain ⟨hP, hθ⟩ := ih fun k hk => hA k (hk.trans t.le_succ)
    have hAt := hA t t.le_succ
    have hA1 := hA (t + 1) le_rfl
    rw [Finset.sum_range_succ, ← add_assoc] at hA1 ⊢
    rw [Finset.sum_range_succ, ← add_assoc]
    set A := P₀⁻¹ + ∑ k ∈ Finset.range t, vecMulVec (φ k) (u k)
    have hd := one_add_ne_zero hAt hA1
    simp only [recursiveLSTD]
    rw [hP]
    exact ⟨(inv_add_vecMulVec hAt hd).symm, by
      rw [mulVec_step (mul_nonsing_inv A hAt) _ _ _ _ hd, hθ]⟩

/-- **Recursive LSTD computes the regularized LSTD solution.** Let $\phi_k, u_k \in \mathbb R^n$
and $r_k \in \mathbb R$ for $k \ge 0$, let $\theta_0 \in \mathbb R^n$ and let $P_0$ be an
$n \times n$ matrix. Write
$$A_k = P_0^{-1} + \sum_{j<k} \phi_j u_j^\top, \qquad
b_k = P_0^{-1} \theta_0 + \sum_{j<k} r_j \phi_j,$$
and let $(\theta_t, P_t)$ be the pair computed by recursive LSTD. If $A_0, \dots, A_t$ are all
invertible, then $P_t = A_t^{-1}$ and $\theta_t = A_t^{-1} b_t$, the unique solution of
$A_t \theta = b_t$. For LSTD, $u_k = \phi_k - \gamma \phi'_k$; with $P_0 = \delta^{-1} I$
($\delta \ne 0$) and $\theta_0 = 0$, this says that
$\theta_t = \bigl(\delta I + \sum_{k<t} \phi_k (\phi_k - \gamma \phi'_k)^\top\bigr)^{-1}
\sum_{k<t} r_k \phi_k$.

Source: derived here. Background: S. J. Bradtke and A. G. Barto, *Linear Least-Squares
Algorithms for Temporal Difference Learning*, Machine Learning 22 (1996) (not read;
unverified). -/
theorem recursiveLSTD_eq (φ u : ℕ → n → ℝ) (r : ℕ → ℝ) (θ₀ : n → ℝ) (P₀ : Matrix n n ℝ)
    (t : ℕ) (hA : ∀ k ≤ t, IsUnit (P₀⁻¹ + ∑ j ∈ Finset.range k, vecMulVec (φ j) (u j)).det) :
    (recursiveLSTD φ u r θ₀ P₀ t).2 = (P₀⁻¹ + ∑ k ∈ Finset.range t, vecMulVec (φ k) (u k))⁻¹ ∧
      (recursiveLSTD φ u r θ₀ P₀ t).1 =
        (P₀⁻¹ + ∑ k ∈ Finset.range t, vecMulVec (φ k) (u k))⁻¹ *ᵥ
          (P₀⁻¹ *ᵥ θ₀ + ∑ k ∈ Finset.range t, r k • φ k) := by
  obtain ⟨hP, hθ⟩ := recursiveLSTD_invariants φ u r θ₀ P₀ t hA
  refine ⟨hP, ?_⟩
  rw [← hθ, mulVec_mulVec, nonsing_inv_mul _ (hA t le_rfl), one_mulVec]

end Cslib.MachineLearning.RecursiveLSTD
