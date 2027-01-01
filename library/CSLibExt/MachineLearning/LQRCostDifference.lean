/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.InfiniteHorizonLQR

/-!
# The cost difference of two stabilizing gains in LQR

For the linear system `x_{k+1} = A x_k + B u_k` with stage cost `xᵀ Q x + uᵀ R u`, a gain `L` with
`A - B L` convergent has the cost matrix `P_L = ∑_k ((A - B L)ᵀ)^k (Q + Lᵀ R L) (A - B L)^k`
(`steinSeries`), and the feedback `u_k = -L x_k` costs `x₀ᵀ P_L x₀` when `Q` and `R` are positive
semidefinite (`lqrInfiniteCost_of_feedback`). For two such gains `L` and `L'`, with
`F = A - B L'`, `D = L' - L` and `E_L = (R + Bᵀ P_L B) L - Bᵀ P_L A`,

  `P_{L'} - P_L = ∑_k (Fᵀ)^k (Dᵀ (R + Bᵀ P_L B) D + Dᵀ E_L + E_Lᵀ D) F^k`

(`cost_difference_eq_steinSeries`). The summand applied to `F^k x` is the one-step advantage of the
gain `L'` over `L` at the state reached after `k` steps of `L'`, so this is a performance difference
identity for linear policies. The matrix `E_L` vanishes when `R + Bᵀ P_L B` is invertible and
`L = (R + Bᵀ P_L B)⁻¹ Bᵀ P_L A` is the Riccati gain of `P_L`.

## Implementation notes

`X = P_{L'} - P_L` solves the Stein equation `X = Fᵀ X F + Δ` with
`Δ = Q + L'ᵀ R L' + Fᵀ P_L F - P_L`, by the Stein equations of `P_{L'}` and `P_L`
(`steinSeries_eq`); since `F` is convergent, the Stein series is its only solution
(`eq_steinSeries`). Writing `F = (A - B L) - B D` and `L' = L + D`, and using the Stein equation of
`P_L` and the symmetry of `R` and `P_L`, matrix algebra turns `Δ` into the stated form.

## References

* M. Fazel, R. Ge, S. M. Kakade and M. Mesbahi, *Global Convergence of Policy Gradient Methods for
  the Linear Quadratic Regulator*, Proceedings of the 35th International Conference on Machine
  Learning (ICML), 2018 (not read; unverified).
-/

@[expose] public section

namespace CSLibExt.MachineLearning.LinearQuadraticRegulator

open Matrix

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]

omit [DecidableEq σ] in
-- The algebra of the cost difference: the defect of `P` in the Stein equation of `A - B L'`.
private theorem cost_identity {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q P : Matrix σ σ ℝ}
    {R : Matrix ι ι ℝ} (hR : Rᵀ = R) (hP : Pᵀ = P) (L L' : Matrix ι σ ℝ) :
    Q + L'ᵀ * R * L' + (A - B * L')ᵀ * P * (A - B * L') -
        ((L' - L)ᵀ * (R + Bᵀ * P * B) * (L' - L) +
          (L' - L)ᵀ * ((R + Bᵀ * P * B) * L - Bᵀ * P * A) +
          ((R + Bᵀ * P * B) * L - Bᵀ * P * A)ᵀ * (L' - L)) =
      Q + Lᵀ * R * L + (A - B * L)ᵀ * P * (A - B * L) := by
  simp only [transpose_sub, transpose_add, transpose_mul, transpose_transpose, hR, hP,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

omit [DecidableEq σ] in
-- If `P'` solves the Stein equation of `F` with right side `W`, then `P' - P` solves it with right
-- side the defect `W + Fᵀ P F - P`.
private theorem stein_of_diff {F P P' W Δ : Matrix σ σ ℝ} (hP' : P' = Fᵀ * P' * F + W)
    (hΔ : W + Fᵀ * P * F - P = Δ) : P' - P = Fᵀ * (P' - P) * F + Δ := by
  have e : Fᵀ * (P' - P) * F = Fᵀ * P' * F - Fᵀ * P * F := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e, ← hΔ]
  nth_rewrite 1 [hP']
  abel

-- The quadratic form of a term of the Stein series is a quadratic form along the trajectory.
private theorem quad_conj (F Δ : Matrix σ σ ℝ) (k : ℕ) (x : σ → ℝ) :
    x ⬝ᵥ ((Fᵀ ^ k * Δ * F ^ k) *ᵥ x) = (F ^ k *ᵥ x) ⬝ᵥ (Δ *ᵥ (F ^ k *ᵥ x)) := by
  rw [← transpose_pow, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x ((F ^ k)ᵀ), Matrix.vecMul_transpose]

/-- **Cost difference of two stabilizing gains in LQR.** Let $A$ be a real $n \times n$ matrix,
$B$ a real $n \times m$ matrix, and $Q$ and $R$ symmetric real matrices of sizes $n$ and $m$. For a
gain $L$ (an $m \times n$ matrix) such that every eigenvalue of $A - BL$ has modulus less than $1$,
let $P_L = \sum_{k \ge 0} \bigl((A - BL)^\top\bigr)^k (Q + L^\top R L) (A - BL)^k$, the cost matrix
of the feedback $u = -Lx$. Let $L$ and $L'$ be two such gains, and set $F = A - BL'$, $D = L' - L$,
$E_L = (R + B^\top P_L B) L - B^\top P_L A$ and
$\Delta = D^\top (R + B^\top P_L B) D + D^\top E_L + E_L^\top D$. Then:

1. $P_{L'} - P_L = \sum_{k \ge 0} (F^\top)^k \, \Delta \, F^k$;
2. for every $x \in \mathbb{R}^n$, the series $\sum_{k \ge 0} (F^k x)^\top \Delta \, (F^k x)$
   converges, and its sum is $x^\top (P_{L'} - P_L)\, x$.

Source: derived here. Background: M. Fazel, R. Ge, S. M. Kakade and M. Mesbahi, *Global
Convergence of Policy Gradient Methods for the Linear Quadratic Regulator*, Proceedings of the 35th
International Conference on Machine Learning (ICML), 2018 (not read; unverified). -/
theorem cost_difference_eq_steinSeries {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ}
    {R : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (hR : Rᵀ = R) {L L' : Matrix ι σ ℝ}
    (hL : IsConvergent (A - B * L)) (hL' : IsConvergent (A - B * L')) :
    let P := steinSeries (A - B * L) (Q + Lᵀ * R * L)
    let E := (R + Bᵀ * P * B) * L - Bᵀ * P * A
    let Δ := (L' - L)ᵀ * (R + Bᵀ * P * B) * (L' - L) + (L' - L)ᵀ * E + Eᵀ * (L' - L)
    steinSeries (A - B * L') (Q + L'ᵀ * R * L') - P = steinSeries (A - B * L') Δ ∧
      ∀ x : σ → ℝ, HasSum (fun k : ℕ => ((A - B * L') ^ k *ᵥ x) ⬝ᵥ (Δ *ᵥ ((A - B * L') ^ k *ᵥ x)))
        (x ⬝ᵥ ((steinSeries (A - B * L') (Q + L'ᵀ * R * L') - P) *ᵥ x)) := by
  intro P E Δ
  have hPT : Pᵀ = P := transpose_steinSeries (by
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hQ, hR, Matrix.mul_assoc])
  have hPeq : P = (A - B * L)ᵀ * P * (A - B * L) + (Q + Lᵀ * R * L) := steinSeries_eq hL _
  have hY : Q + Lᵀ * R * L + (A - B * L)ᵀ * P * (A - B * L) = P := by
    conv_rhs => rw [hPeq]
    abel
  -- the defect of `P_L` in the Stein equation of `A - B L'` is `Δ`
  have hΔ : Q + L'ᵀ * R * L' + (A - B * L')ᵀ * P * (A - B * L') - P = Δ := by
    have h := sub_eq_iff_eq_add.1 (cost_identity (A := A) (B := B) (Q := Q) hR hPT L L')
    rw [h, hY, add_sub_cancel_left]
  have h1 : steinSeries (A - B * L') (Q + L'ᵀ * R * L') - P = steinSeries (A - B * L') Δ :=
    eq_steinSeries hL' (stein_of_diff (steinSeries_eq hL' _) hΔ)
  refine ⟨h1, fun x => ?_⟩
  rw [h1]
  have h := hasSum_quad_steinSeries hL' Δ x
  simp only [quad_conj] at h
  exact h

end CSLibExt.MachineLearning.LinearQuadraticRegulator
