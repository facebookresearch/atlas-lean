/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.InfiniteHorizonLQR
import MathlibExt.ControlTheory.LQR.FiniteHorizon

/-!
# Policy iteration for the linear quadratic regulator

For the linear system `x_{k+1} = A x_k + B u_k` with stage cost `xᵀ Q x + uᵀ R u`, `Q` positive
semidefinite and `R` positive definite, a gain `L` with `A - B L` convergent has the cost matrix
`P_L = ∑_k ((A - B L)ᵀ)^k (Q + Lᵀ R L) (A - B L)^k` (`steinSeries`). One step of policy iteration
replaces `L` by the greedy gain `L' = (R + Bᵀ P_L B)⁻¹ Bᵀ P_L A` (`riccatiGain A B R P_L`). The
greedy gain is again stabilizing, and its cost matrix is at most that of `L`
(`riccatiGain_stabilizing_and_improves`).

## Implementation notes

* `P_L` solves its Stein equation (`steinSeries_eq`), so `xᵀ P_L x` is the one-step Bellman cost of
  the control `-L x` with cost-to-go `P_L`. Completing the square in the control
  (`bellmanCost_eq_add`, `bellmanCost_neg_gain`) gives, with `F = A - B L'` and
  `S = R + Bᵀ P_L B`,
  `xᵀ P_L x = (F x)ᵀ P_L (F x) + xᵀ Q x + (L' x)ᵀ R (L' x) + (L' x - L x)ᵀ S (L' x - L x)`.
* For an eigenvector `v = a + i b` of `F` with eigenvalue `μ`, adding this identity at `a` and `b`
  gives `s = |μ|² s + (nonnegative terms)` with `s = aᵀ P_L a + bᵀ P_L b ≥ 0`. If `|μ| ≥ 1`, all
  those terms vanish; since `R` and `S` are positive definite, `L' a = L a = 0` and
  `L' b = L b = 0`. Then `(A - B L) a = F a` and `(A - B L) b = F b`, so `μ` is an eigenvalue of
  `A - B L`, which is impossible.
* `X = P_L - P_{L'}` then solves `X = Fᵀ X F + W` with `W = P_L - (Q + L'ᵀ R L' + Fᵀ P_L F)`
  positive semidefinite, so `X` is the Stein series of `F` and `W` (`eq_steinSeries`), whose
  quadratic forms are sums of nonnegative terms (`hasSum_quad_steinSeries`).

## References

* G. A. Hewer, *An iterative technique for the computation of the steady state gains for the
  discrete optimal regulator*, IEEE Transactions on Automatic Control 16 (1971) (not read;
  unverified).
-/

@[expose] public section

namespace CSLibExt.MachineLearning.LinearQuadraticRegulator

open Matrix

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
-- The quadratic form of a term of the Stein series is a quadratic form along the trajectory.
private theorem quad_pow (F W : Matrix σ σ ℝ) (k : ℕ) (x : σ → ℝ) :
    x ⬝ᵥ ((Fᵀ ^ k * W * F ^ k) *ᵥ x) = (F ^ k *ᵥ x) ⬝ᵥ (W *ᵥ (F ^ k *ᵥ x)) := by
  rw [← transpose_pow, quad_transpose_mul]

omit [DecidableEq σ] [DecidableEq ι] in
-- The one-step Bellman cost of a linear control `-K x`.
private theorem bellmanCost_neg_mulVec (A : Matrix σ σ ℝ) (B : Matrix σ ι ℝ) (Q : Matrix σ σ ℝ)
    (R : Matrix ι ι ℝ) (M : Matrix σ σ ℝ) (K : Matrix ι σ ℝ) (x : σ → ℝ) :
    bellmanCost A B Q R M x (-(K *ᵥ x)) =
      x ⬝ᵥ (Q *ᵥ x) + (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) +
        ((A - B * K) *ᵥ x) ⬝ᵥ (M *ᵥ ((A - B * K) *ᵥ x)) := by
  have h : A *ᵥ x + B *ᵥ -(K *ᵥ x) = (A - B * K) *ᵥ x := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, sub_eq_add_neg]
  rw [bellmanCost, h, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

omit [DecidableEq σ] in
-- If `P'` solves the Stein equation of `F` with right side `W`, then `P - P'` solves it with
-- right side `P - (W + Fᵀ P F)`.
private theorem stein_diff {F P P' W : Matrix σ σ ℝ} (hP' : P' = Fᵀ * P' * F + W) :
    P - P' = Fᵀ * (P - P') * F + (P - (W + Fᵀ * P * F)) := by
  have e : Fᵀ * (P - P') * F = Fᵀ * P * F - Fᵀ * P' * F := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  nth_rewrite 1 [hP']
  abel

/-- **Policy iteration for the linear quadratic regulator.** Let $A$ be a real $n \times n$
matrix, $B$ a real $n \times m$ matrix, $Q$ a positive semidefinite real $n \times n$ matrix and $R$
a positive definite real $m \times m$ matrix. For a gain $L$ (an $m \times n$ matrix) such that
every complex eigenvalue of $A - BL$ has modulus less than $1$, let
$P_L = \sum_{k \ge 0} \bigl((A - BL)^\top\bigr)^k (Q + L^\top R L) (A - BL)^k$, the cost matrix of
the feedback $u = -Lx$, and let $L' = (R + B^\top P_L B)^{-1} B^\top P_L A$ be the greedy gain, with
$P_{L'}$ given by the same formula. Then:

1. every complex eigenvalue of $A - BL'$ has modulus less than $1$;
2. $P_L - P_{L'}$ is positive semidefinite.

Source: derived here. Background: G. A. Hewer, *An iterative technique for the computation of the
steady state gains for the discrete optimal regulator*, IEEE Transactions on Automatic Control 16
(1971) (not read; unverified). -/
theorem riccatiGain_stabilizing_and_improves {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ}
    {Q : Matrix σ σ ℝ} {R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {L : Matrix ι σ ℝ} (hL : IsConvergent (A - B * L)) :
    let P := steinSeries (A - B * L) (Q + Lᵀ * R * L)
    let L' := riccatiGain A B R P
    IsConvergent (A - B * L') ∧ (P - steinSeries (A - B * L') (Q + L'ᵀ * R * L')).PosSemidef := by
  intro P L'
  have hQs : Qᵀ = Q := hQ.isHermitian.isSymm.eq
  have hRs : Rᵀ = R := hR.posSemidef.isHermitian.isSymm.eq
  have hquadQ : ∀ y, 0 ≤ y ⬝ᵥ (Q *ᵥ y) := fun y => by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg y
  have hquadR : ∀ y, 0 ≤ y ⬝ᵥ (R *ᵥ y) := fun y => by
    simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg y
  -- `P_L` is symmetric and positive semidefinite
  have hsymm : ∀ K : Matrix ι σ ℝ, (Q + Kᵀ * R * K)ᵀ = Q + Kᵀ * R * K := fun K => by
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hQs, hRs,
      Matrix.mul_assoc]
  have hquadW : ∀ (K : Matrix ι σ ℝ) y, 0 ≤ y ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ y) := fun K y => by
    rw [Matrix.add_mulVec, dotProduct_add, quad_transpose_mul]
    exact add_nonneg (hquadQ y) (hquadR _)
  have hPT : Pᵀ = P := transpose_steinSeries (hsymm L)
  have hPquad : ∀ y, 0 ≤ y ⬝ᵥ (P *ᵥ y) := fun y =>
    (hasSum_quad_steinSeries hL _ y).nonneg fun k => by
      rw [quad_pow]
      exact hquadW L _
  have hPpsd : P.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hPT)
    fun y => by rw [star_trivial]; exact hPquad y
  have hS : (R + Bᵀ * P * B).PosDef := ControlTheory.posDef_R_add_transpose_mul_mul hPpsd hR
  have hU : IsUnit (R + Bᵀ * P * B).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  -- the key identity: completing the square in the control `-L x` around the greedy control
  have hident : ∀ x : σ → ℝ, x ⬝ᵥ (P *ᵥ x) =
      ((A - B * L') *ᵥ x) ⬝ᵥ (P *ᵥ ((A - B * L') *ᵥ x)) + x ⬝ᵥ (Q *ᵥ x) +
        (L' *ᵥ x) ⬝ᵥ (R *ᵥ (L' *ᵥ x)) +
        (-(L *ᵥ x) + L' *ᵥ x) ⬝ᵥ ((R + Bᵀ * P * B) *ᵥ (-(L *ᵥ x) + L' *ᵥ x)) := by
    intro x
    have h1 := bellmanCost_eq_add (A := A) (Q := Q) hPT hRs hU x (-(L *ᵥ x))
    have h2 := bellmanCost_neg_gain (A := A) (Q := Q) hPT hRs hU x
    rw [bellmanCost_neg_mulVec] at h1 h2
    have h3 : x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) + (L *ᵥ x) ⬝ᵥ (R *ᵥ (L *ᵥ x)) +
        ((A - B * L) *ᵥ x) ⬝ᵥ (P *ᵥ ((A - B * L) *ᵥ x)) := by
      conv_lhs => rw [show P = (A - B * L)ᵀ * P * (A - B * L) + (Q + Lᵀ * R * L) from
        steinSeries_eq hL _]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
        quad_transpose_mul, quad_transpose_mul]
      ring
    rw [h1, bellmanCost_neg_mulVec] at h3
    linarith
  have hquadS : ∀ y, 0 ≤ y ⬝ᵥ ((R + Bᵀ * P * B) *ᵥ y) := fun y => by
    simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg y
  -- so the greedy gain does at least as well in one step
  have hkey : ∀ x : σ → ℝ, ((A - B * L') *ᵥ x) ⬝ᵥ (P *ᵥ ((A - B * L') *ᵥ x)) +
      x ⬝ᵥ (Q *ᵥ x) + (L' *ᵥ x) ⬝ᵥ (R *ᵥ (L' *ᵥ x)) ≤ x ⬝ᵥ (P *ᵥ x) := fun x => by
    have := hident x
    have := hquadS (-(L *ᵥ x) + L' *ᵥ x)
    linarith
  -- item 1: the closed loop of the greedy gain is convergent
  have hconv : IsConvergent (A - B * L') := by
    set Φ := A - B * L' with hΦ
    intro μ hμ
    by_contra hge'
    have hge : 1 ≤ ‖μ‖ := not_lt.1 hge'
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hvΦ : Φ.map (RCLike.map ℝ ℂ) *ᵥ v = μ • v := by
      simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
    set a : σ → ℝ := fun j => (v j).re with ha
    set b : σ → ℝ := fun j => (v j).im with hb
    have h1 : Φ *ᵥ a = μ.re • a - μ.im • b := by
      ext i
      have := congrArg Complex.re (congrFun hvΦ i)
      rw [re_map_mulVec] at this
      simpa [Complex.mul_re, a, b] using this
    have h2 : Φ *ᵥ b = μ.im • a + μ.re • b := by
      ext i
      have := congrArg Complex.im (congrFun hvΦ i)
      rw [im_map_mulVec] at this
      simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
      linarith
    have hrot : (Φ *ᵥ a) ⬝ᵥ (P *ᵥ (Φ *ᵥ a)) + (Φ *ᵥ b) ⬝ᵥ (P *ᵥ (Φ *ᵥ b)) =
        (μ.re * μ.re + μ.im * μ.im) * (a ⬝ᵥ (P *ᵥ a) + b ⬝ᵥ (P *ᵥ b)) := by
      rw [h1, h2]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_sub,
        dotProduct_add, sub_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring
    have hμ1 : 1 ≤ μ.re * μ.re + μ.im * μ.im := by
      have := Complex.sq_norm μ
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg μ]
    have hia := hident a
    have hib := hident b
    have hPa := hPquad a
    have hPb := hPquad b
    have hRa := hquadR (L' *ᵥ a)
    have hRb := hquadR (L' *ᵥ b)
    have hQa := hquadQ a
    have hQb := hquadQ b
    have hSa := hquadS (-(L *ᵥ a) + L' *ᵥ a)
    have hSb := hquadS (-(L *ᵥ b) + L' *ᵥ b)
    have hs := mul_le_mul_of_nonneg_right hμ1 (add_nonneg hPa hPb)
    -- the vectors `L' a`, `L' b`, `L' a - L a` and `L' b - L b` vanish
    have hzero : ∀ {κ : Type _} [Fintype κ] {M : Matrix κ κ ℝ}, M.PosDef → ∀ y : κ → ℝ,
        y ⬝ᵥ (M *ᵥ y) ≤ 0 → y = 0 := fun hM y hy => by
      by_contra hne
      have := hM.dotProduct_mulVec_pos hne
      simp only [star_trivial] at this
      linarith
    have hL'a := hzero hR (L' *ᵥ a) (by nlinarith)
    have hL'b := hzero hR (L' *ᵥ b) (by nlinarith)
    have hda := hzero hS (-(L *ᵥ a) + L' *ᵥ a) (by nlinarith)
    have hdb := hzero hS (-(L *ᵥ b) + L' *ᵥ b) (by nlinarith)
    rw [hL'a, add_zero, neg_eq_zero] at hda
    rw [hL'b, add_zero, neg_eq_zero] at hdb
    -- so `a + i b` is an eigenvector of `A - B L` with eigenvalue `μ`
    have hXa : (A - B * L) *ᵥ a = μ.re • a - μ.im • b := by
      rw [← h1, hΦ, Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hda, hL'a]
    have hXb : (A - B * L) *ᵥ b = μ.im • a + μ.re • b := by
      rw [← h2, hΦ, Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hdb, hL'b]
    have heq : (A - B * L).map (RCLike.map ℝ ℂ) *ᵥ v = μ • v := by
      ext i
      apply Complex.ext
      · rw [re_map_mulVec, hXa]
        simp [Complex.mul_re, a, b]
      · rw [im_map_mulVec, hXb]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_im, a, b]
        ring
    have hev : Module.End.HasEigenvalue (Matrix.toLin' ((A - B * L).map (RCLike.map ℝ ℂ))) μ :=
      Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.2
          ⟨Module.End.mem_eigenspace_iff.2 (by simpa [Matrix.toLin'_apply] using heq), hv.2⟩)
    exact absurd (hL μ hev) (not_lt.2 hge)
  refine ⟨hconv, ?_⟩
  -- item 2: the difference of the cost matrices is a Stein series with a nonnegative right side
  set P' := steinSeries (A - B * L') (Q + L'ᵀ * R * L') with hP'
  have hX := stein_diff (P := P) (steinSeries_eq hconv (Q + L'ᵀ * R * L'))
  rw [← hP'] at hX
  have hXeq := eq_steinSeries hconv hX
  have hP'T : P'ᵀ = P' := transpose_steinSeries (hsymm L')
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, hPT, hP'T])
    fun x => ?_
  rw [star_trivial, hXeq]
  refine (hasSum_quad_steinSeries hconv _ x).nonneg fun k => ?_
  rw [quad_pow]
  set y := (A - B * L') ^ k *ᵥ x
  have hk := hkey y
  rw [Matrix.sub_mulVec P, Matrix.add_mulVec (Q + L'ᵀ * R * L'), Matrix.add_mulVec Q,
    dotProduct_sub, dotProduct_add, dotProduct_add, quad_transpose_mul, quad_transpose_mul]
  linarith

end CSLibExt.MachineLearning.LinearQuadraticRegulator
