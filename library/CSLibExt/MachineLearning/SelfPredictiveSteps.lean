/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Discrete steps of self-predictive learning, and a learned latent model

Self-predictive learning trains a representation $\Phi$ of the states and a latent model $P$ so that
$\Phi P$ approximates the target $T\Phi$. When $T$ is a stochastic transition matrix, this target is
the expected representation at the next state. When $P$ solves the normal equations at every step,
does a discrete step keep the representation from collapsing, and what changes when the latent model
is learned with the representation? With such a latent model, $\|\Phi u\|^2$ never decreases for any
fixed vector $u$, whatever the step size. With a latent model learned at a rate $c > 0$, the
difference $\Phi^\top\Phi - P P^\top / c$ of the two Gram matrices is constant along the flow, and
the representation can collapse: in a two-state example it tends to $0$.

Throughout, $S$ and $K$ are finite index sets (the states and the features), $d$ is a real weight
on each state, of any sign, $D$ is the diagonal matrix of $d$, $T$ is a real $S \times S$ matrix,
$\Phi$ is a real $S \times K$ matrix and $P$ a real $K \times K$ matrix. Write
$R = D(\Phi P - T\Phi)$ and $V = -2 R P^\top$, and say that $P$ solves the normal equations for
$\Phi$ when $\Phi^\top D \Phi P = \Phi^\top D T \Phi$.

* `step_gram`: if $P$ solves the normal equations for $\Phi$, then
  $(\Phi + \alpha V)^\top (\Phi + \alpha V) = \Phi^\top \Phi + \alpha^2 V^\top V$ for every real
  $\alpha$.
* `runs_never_collapse`: for $\Phi_{t+1} = \Phi_t + \alpha_t V_t$ with real $\alpha_t$, where $P_t$
  solves the normal equations for $\Phi_t$ and $V_t$ is $V$ at $(\Phi_t, P_t)$, for every $t$:
  $\Phi_t^\top \Phi_t = \Phi_0^\top \Phi_0 + \sum_{j<t} \alpha_j^2 V_j^\top V_j$; $\|\Phi_t u\|^2$
  is nondecreasing in $t$ for every $u$; $\Phi_t u = 0$ implies $\Phi_0 u = 0$;
  $\operatorname{rank} \Phi_0 \le \operatorname{rank} \Phi_t$; and the squared Frobenius norm
  satisfies $\|\Phi_t\|_F^2=\|\Phi_0\|_F^2+\sum_{j<t}\alpha_j^2\|V_j\|_F^2$, where $\|A\|_F^2$
  denotes the sum of the squares of the entries of $A$.
* `learned_model_flow`: for $c > 0$ and matrices $\Phi(t)$, $P(t)$ whose entries have the
  derivatives $\Phi' = -2 R P^\top$ and $P' = -2c \Phi^\top R$ at every $t \ge 0$, with $R$ taken
  at $(\Phi(t), P(t))$: $\Phi(t)^\top \Phi(t) - P(t) P(t)^\top / c$ is the same for every
  $t \ge 0$, and $u^\top (\Phi(0)^\top \Phi(0) - P(0) P(0)^\top / c) u \le \|\Phi(t) u\|^2$ for
  every $t \ge 0$ and $u$.
* `learned_model_step`: for $c \ne 0$ and every real $\alpha$, the step
  $(\Phi - 2\alpha R P^\top, P - 2\alpha c \Phi^\top R)$ adds
  $4\alpha^2 (P R^\top R P^\top - c \Phi^\top R R^\top \Phi)$ to $\Phi^\top \Phi - P P^\top / c$.
* `learned_model_can_collapse`: with two states, the weights $1/2$, all entries of $T$ equal to
  $1/2$, one feature, $\Phi = \varphi (1, -1)^\top$ and $P = p$, the velocities are
  $-p^2 \varphi (1, -1)^\top$ and $-2c\varphi^2 p$; for $c > 0$, real functions $\varphi$ and $p$
  with $\varphi' = -p^2 \varphi$ and $p' = -2c\varphi^2 p$ at every $t \ge 0$ and
  $2c\varphi(0)^2 < p(0)^2$ have
  $\varphi(t)^2 \le \varphi(0)^2 e^{-2(p(0)^2 - 2c\varphi(0)^2)t}$ for every $t \ge 0$, so
  $\varphi(t) \to 0$; for $\varphi \ne 0$ the only latent model that solves the normal equations is
  $P = 0$, and with it the velocity of $\Phi$ is $0$.

**Reading.** With $c = 1$ in the last example, the functions $\varphi(t) = 1/(2\sqrt{2e^t - 1})$ and
$p(t) = \sqrt{e^t/(2e^t - 1)}$ solve the equations for $t \ge 0$ with $\varphi(0) = 1/2$ and
$p(0) = 1$, and the bound is $\varphi(t)^2 \le e^{-t}/4$: the representation collapses when the
latent model is learned, while with the latent model that solves the normal equations the same
representation does not move. For the swap of two states with the weights $1/2$, one feature and
$\Phi = (2, 1)^\top$, the latent model $P = 4/5$ solves the normal equations, and the step
$\alpha = 1/2$ takes $\|\Phi\|^2$ from $5$ to $661/125$.

## References

* Y. Tang et al., *Understanding self-predictive learning for reinforcement learning*,
  International Conference on Machine Learning (2023).
* Y. Tian, X. Chen and S. Ganguli, *Understanding self-supervised learning dynamics without
  contrastive pairs*, International Conference on Machine Learning (2021).
* S. S. Du, W. Hu and J. D. Lee, *Algorithmic regularization in learning deep homogeneous models:
  layers are automatically balanced*, Advances in Neural Information Processing Systems 31 (2018).
-/

@[expose] public section

namespace Cslib.MachineLearning.SelfPredictiveSteps

open Finset Matrix Filter Topology

variable {S κ : Type*} [Fintype S] [Fintype κ] [DecidableEq S]

/-! ### Steps with a latent model that solves the normal equations -/

-- The velocity is orthogonal to the representation when the latent model solves the normal
-- equations.
private lemma transpose_mul_velocity (d : S → ℝ) (T : Matrix S S ℝ) (Φ : Matrix S κ ℝ)
    (P : Matrix κ κ ℝ) (hP : Φᵀ * diagonal d * Φ * P = Φᵀ * diagonal d * T * Φ) :
    Φᵀ * ((-2 : ℝ) • (diagonal d * (Φ * P - T * Φ) * Pᵀ)) = 0 := by
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_sub,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, sub_self, Matrix.zero_mul, smul_zero]

omit [DecidableEq S] [Fintype κ] in
-- A step along a direction orthogonal to the representation adds its Gram matrix.
private lemma gram_add (Φ V : Matrix S κ ℝ) (h1 : Φᵀ * V = 0) (α : ℝ) :
    (Φ + α • V)ᵀ * (Φ + α • V) = Φᵀ * Φ + α ^ 2 • (Vᵀ * V) := by
  have h2 : Vᵀ * Φ = 0 := by
    rw [← transpose_transpose (Vᵀ * Φ), transpose_mul, transpose_transpose, h1, transpose_zero]
  rw [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, h1, h2]
  module

/-- **A step of self-predictive learning with a latent model that solves the normal equations adds
$\alpha^2 V^\top V$ to the Gram matrix of the representation.** Let $S$ and $K$ be finite index
sets, let $d$ be a real weight on each state of $S$, of any sign, with diagonal matrix $D$, let $T$
be a real $S \times S$ matrix, $\Phi$ a real $S \times K$ matrix and $P$ a real $K \times K$ matrix.
Assume that $P$ solves the normal equations $\Phi^\top D \Phi P = \Phi^\top D T \Phi$, and let
$V = -2 D(\Phi P - T\Phi) P^\top$. Then for every real $\alpha$,
$$(\Phi + \alpha V)^\top (\Phi + \alpha V) = \Phi^\top \Phi + \alpha^2 V^\top V.$$

Source: in substance, the conservation of $\Phi^\top \Phi$ along the flow with the latent model that
solves the normal equations is in Y. Tang et al., *Understanding self-predictive learning for
reinforcement learning*, International Conference on Machine Learning (2023); the identity for
discrete steps is derived here. -/
theorem step_gram (d : S → ℝ) (T : Matrix S S ℝ) (Φ : Matrix S κ ℝ) (P : Matrix κ κ ℝ)
    (hP : Φᵀ * diagonal d * Φ * P = Φᵀ * diagonal d * T * Φ) (α : ℝ) :
    let V := (-2 : ℝ) • (diagonal d * (Φ * P - T * Φ) * Pᵀ)
    (Φ + α • V)ᵀ * (Φ + α • V) = Φᵀ * Φ + α ^ 2 • (Vᵀ * V) :=
  gram_add Φ _ (transpose_mul_velocity d T Φ P hP) α

omit [DecidableEq S] in
-- A dot product of a vector with itself is nonnegative.
private lemma dot_self_nonneg (v : κ → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

omit [DecidableEq S] in
-- `‖A u‖² = uᵀ (Aᵀ A) u`.
private lemma dotProduct_mulVec_self (A : Matrix S κ ℝ) (u : κ → ℝ) :
    (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ ((Aᵀ * A) *ᵥ u) := by
  rw [← mulVec_mulVec, dotProduct_mulVec u Aᵀ (A *ᵥ u), vecMul_transpose]

omit [DecidableEq S] in
-- The squared Frobenius norm is the trace of `Aᵀ A`.
private lemma sum_sq_eq_trace (A : Matrix S κ ℝ) :
    ∑ s, ∑ i, A s i ^ 2 = trace (Aᵀ * A) := by
  simp only [trace, Matrix.diag, sq]
  exact sum_comm

/-- **Along discrete steps of self-predictive learning with latent models that solve the normal
equations, the representation never shrinks, for any step sizes: its Gram matrix grows by
$\sum_j \alpha_j^2 V_j^\top V_j$, its kernel can only shrink and its rank can only grow.** Let $S$
and $K$ be finite index sets, let $d$ be a real weight on each state, of any sign, with diagonal
matrix $D$, and let $T$ be a real $S \times S$ matrix. Let $\Phi_t$ be real $S \times K$ matrices,
$P_t$ real $K \times K$ matrices and $\alpha_t$ real numbers, $t = 0, 1, \dots$, with
$\Phi_t^\top D \Phi_t P_t = \Phi_t^\top D T \Phi_t$ and $\Phi_{t+1} = \Phi_t + \alpha_t V_t$, where
$V_t = -2 D(\Phi_t P_t - T\Phi_t) P_t^\top$. Then:

1. $\Phi_t^\top \Phi_t = \Phi_0^\top \Phi_0 + \sum_{j<t} \alpha_j^2 V_j^\top V_j$ for every $t$;
2. for every vector $u$, $\|\Phi_t u\|^2$ is nondecreasing in $t$;
3. for every $t$ and $u$, $\Phi_t u = 0$ implies $\Phi_0 u = 0$;
4. $\operatorname{rank} \Phi_0 \le \operatorname{rank} \Phi_t$ for every $t$;
5. for every $t$, the sum of the squares of the entries of $\Phi_t$ is that of $\Phi_0$ plus
   $\sum_{j<t}\alpha_j^2\sum_{s,k}(V_j)_{s,k}^2$.

Source: in substance, the conservation of $\Phi^\top \Phi$ along the flow with the latent model that
solves the normal equations is in Y. Tang et al., *Understanding self-predictive learning for
reinforcement learning*, International Conference on Machine Learning (2023); the discrete steps are
derived here. -/
theorem runs_never_collapse (d : S → ℝ) (T : Matrix S S ℝ) (Φ : ℕ → Matrix S κ ℝ)
    (P : ℕ → Matrix κ κ ℝ) (α : ℕ → ℝ)
    (hP : ∀ t, (Φ t)ᵀ * diagonal d * Φ t * P t = (Φ t)ᵀ * diagonal d * T * Φ t)
    (hΦ : ∀ t, Φ (t + 1) =
      Φ t + α t • ((-2 : ℝ) • (diagonal d * (Φ t * P t - T * Φ t) * (P t)ᵀ))) :
    let V := fun t => (-2 : ℝ) • (diagonal d * (Φ t * P t - T * Φ t) * (P t)ᵀ)
    (∀ t, (Φ t)ᵀ * Φ t = (Φ 0)ᵀ * Φ 0 + ∑ j ∈ range t, α j ^ 2 • ((V j)ᵀ * V j)) ∧
      (∀ u, Monotone fun t => (Φ t *ᵥ u) ⬝ᵥ (Φ t *ᵥ u)) ∧
      (∀ t u, Φ t *ᵥ u = 0 → Φ 0 *ᵥ u = 0) ∧
      (∀ t, (Φ 0).rank ≤ (Φ t).rank) ∧
      (∀ t, ∑ s, ∑ k, Φ t s k ^ 2 =
        ∑ s, ∑ k, Φ 0 s k ^ 2 + ∑ j ∈ range t, α j ^ 2 * ∑ s, ∑ k, V j s k ^ 2) := by
  intro V
  have hgram : ∀ t, (Φ t)ᵀ * Φ t = (Φ 0)ᵀ * Φ 0 + ∑ j ∈ range t, α j ^ 2 • ((V j)ᵀ * V j) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hΦ t, step_gram d T (Φ t) (P t) (hP t) (α t), ih, sum_range_succ, add_assoc]
  have hstep : ∀ t u, (Φ t *ᵥ u) ⬝ᵥ (Φ t *ᵥ u) ≤ (Φ (t + 1) *ᵥ u) ⬝ᵥ (Φ (t + 1) *ᵥ u) := by
    intro t u
    have e : (Φ (t + 1))ᵀ * Φ (t + 1) = (Φ t)ᵀ * Φ t + α t ^ 2 • ((V t)ᵀ * V t) := by
      rw [hΦ t]
      exact step_gram d T (Φ t) (P t) (hP t) (α t)
    have hV : 0 ≤ u ⬝ᵥ (((V t)ᵀ * V t) *ᵥ u) := by
      rw [← dotProduct_mulVec_self]
      exact dot_self_nonneg _
    rw [dotProduct_mulVec_self, dotProduct_mulVec_self, e, add_mulVec, dotProduct_add,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith [sq_nonneg (α t)]
  have hmono : ∀ u, Monotone fun t => (Φ t *ᵥ u) ⬝ᵥ (Φ t *ᵥ u) :=
    fun u => monotone_nat_of_le_succ fun t => hstep t u
  have hker : ∀ t u, Φ t *ᵥ u = 0 → Φ 0 *ᵥ u = 0 := by
    intro t u hu
    have h1 := hmono u (Nat.zero_le t)
    simp only [hu, dotProduct_zero] at h1
    exact dotProduct_self_eq_zero.1 (le_antisymm h1 (dot_self_nonneg _))
  refine ⟨hgram, hmono, hker, fun t => ?_, fun t => ?_⟩
  · have hle : LinearMap.ker (Φ t).mulVecLin ≤ LinearMap.ker (Φ 0).mulVecLin := fun u hu => by
      simp only [LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
      exact hker t u hu
    have h1 := LinearMap.finrank_range_add_finrank_ker (Φ t).mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (Φ 0).mulVecLin
    have h3 := Submodule.finrank_mono hle
    simp only [rank]
    omega
  · rw [sum_sq_eq_trace, sum_sq_eq_trace, hgram t, trace_add, trace_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [trace_smul, sum_sq_eq_trace, smul_eq_mul]

/-! ### A learned latent model -/

-- The derivative of the difference of the two Gram matrices along the learned flow vanishes.
private lemma flow_derivative_eq_zero (d : S → ℝ) (T : Matrix S S ℝ) (Φ : Matrix S κ ℝ)
    (P : Matrix κ κ ℝ) {c : ℝ} (hc : c ≠ 0) :
    ((-2 : ℝ) • (diagonal d * (Φ * P - T * Φ) * Pᵀ))ᵀ * Φ +
        Φᵀ * ((-2 : ℝ) • (diagonal d * (Φ * P - T * Φ) * Pᵀ)) -
      c⁻¹ • (((-2 * c) • (Φᵀ * (diagonal d * (Φ * P - T * Φ)))) * Pᵀ +
        P * ((-2 * c) • (Φᵀ * (diagonal d * (Φ * P - T * Φ))))ᵀ) = 0 := by
  set R := diagonal d * (Φ * P - T * Φ)
  simp only [transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc]
  rw [show c⁻¹ * (-2 * c) = -2 by field_simp]
  abel

omit [Fintype S] [Fintype κ] [DecidableEq S] in
-- A real function with zero derivative at every `t ≥ 0` is constant on `[0, ∞)`.
private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → HasDerivAt f 0 t) {t : ℝ}
    (ht : 0 ≤ t) : f t = f 0 :=
  constant_of_has_deriv_right_zero
    (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hf x hx.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

omit [DecidableEq S] in
-- The entries of `Φᵀ Φ - c⁻¹ P Pᵀ`.
private lemma gram_sub_apply (Φ : Matrix S κ ℝ) (P : Matrix κ κ ℝ) (c : ℝ) (i j : κ) :
    (Φᵀ * Φ - c⁻¹ • (P * Pᵀ)) i j = ∑ s, Φ s i * Φ s j - c⁻¹ * ∑ k, P i k * P j k := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul]

/-- **With a latent model learned at the rate $c > 0$, the difference
$\Phi^\top \Phi - P P^\top / c$ of the Gram matrices is constant along the flow of self-predictive
learning.** Let $S$ and $K$ be finite index sets, let $d$ be a real weight on each state, of any
sign, with diagonal matrix $D$, let $T$ be a real $S \times S$ matrix and $c > 0$. Let $\Phi(t)$ be
real $S \times K$ matrices and $P(t)$ real $K \times K$ matrices, $t \in \mathbb{R}$, whose entries
have at every $t \ge 0$ the derivatives $\Phi' = -2 R P^\top$ and $P' = -2c \Phi^\top R$, with
$R = D(\Phi P - T \Phi)$ taken at $(\Phi(t), P(t))$. Then:

1. $\Phi(t)^\top \Phi(t) - P(t) P(t)^\top / c = \Phi(0)^\top \Phi(0) - P(0) P(0)^\top / c$ for every
   $t \ge 0$;
2. $u^\top (\Phi(0)^\top \Phi(0) - P(0) P(0)^\top / c) u \le \|\Phi(t) u\|^2$ for every
   $t \ge 0$ and every vector $u$.

Source: in substance, the balance of item 1 for linear self-supervised learning, trained without
contrastive pairs and without differentiating the target branch, is, when there is no weight decay,
in Y. Tian, X. Chen and S. Ganguli, *Understanding self-supervised learning dynamics without
contrastive pairs*, International Conference on Machine Learning (2021). Related: the balance of
consecutive factors of a product kept by gradient flow, in S. S. Du, W. Hu and J. D. Lee,
*Algorithmic regularization in learning deep homogeneous models: layers are automatically balanced*,
Advances in Neural Information Processing Systems 31 (2018); here the target $T\Phi$ is held fixed
when the loss is differentiated. Written here for self-predictive learning with weights of any sign
and every real matrix $T$; the proof is derived here, and item 2 follows from item 1. -/
theorem learned_model_flow (d : S → ℝ) (T : Matrix S S ℝ) {c : ℝ} (hc : 0 < c)
    (Φ : ℝ → Matrix S κ ℝ) (P : ℝ → Matrix κ κ ℝ)
    (hΦ : ∀ t, 0 ≤ t → ∀ s k, HasDerivAt (fun τ => Φ τ s k)
      (((-2 : ℝ) • (diagonal d * (Φ t * P t - T * Φ t) * (P t)ᵀ)) s k) t)
    (hP : ∀ t, 0 ≤ t → ∀ k l, HasDerivAt (fun τ => P τ k l)
      (((-2 * c) • ((Φ t)ᵀ * (diagonal d * (Φ t * P t - T * Φ t)))) k l) t) :
    (∀ t, 0 ≤ t →
      (Φ t)ᵀ * Φ t - c⁻¹ • (P t * (P t)ᵀ) = (Φ 0)ᵀ * Φ 0 - c⁻¹ • (P 0 * (P 0)ᵀ)) ∧
      ∀ t, 0 ≤ t → ∀ u,
        u ⬝ᵥ (((Φ 0)ᵀ * Φ 0 - c⁻¹ • (P 0 * (P 0)ᵀ)) *ᵥ u) ≤ (Φ t *ᵥ u) ⬝ᵥ (Φ t *ᵥ u) := by
  have hconst : ∀ t, 0 ≤ t → (Φ t)ᵀ * Φ t - c⁻¹ • (P t * (P t)ᵀ) =
      (Φ 0)ᵀ * Φ 0 - c⁻¹ • (P 0 * (P 0)ᵀ) := by
    intro t ht
    ext i j
    rw [gram_sub_apply, gram_sub_apply]
    -- the entry has derivative zero
    set Φ' := fun t => (-2 : ℝ) • (diagonal d * (Φ t * P t - T * Φ t) * (P t)ᵀ)
    set P' := fun t => (-2 * c) • ((Φ t)ᵀ * (diagonal d * (Φ t * P t - T * Φ t)))
    have hder : ∀ x, 0 ≤ x → HasDerivAt
        (fun τ => ∑ s, Φ τ s i * Φ τ s j - c⁻¹ * ∑ k, P τ i k * P τ j k)
        (((Φ' x)ᵀ * Φ x + (Φ x)ᵀ * Φ' x - c⁻¹ • (P' x * (P x)ᵀ + P x * (P' x)ᵀ)) i j) x := by
      intro x hx
      have h1 : HasDerivAt (fun τ => ∑ s, Φ τ s i * Φ τ s j)
          (∑ s, (Φ' x s i * Φ x s j + Φ x s i * Φ' x s j)) x :=
        HasDerivAt.fun_sum fun s _ => (hΦ x hx s i).mul (hΦ x hx s j)
      have h2 : HasDerivAt (fun τ => ∑ k, P τ i k * P τ j k)
          (∑ k, (P' x i k * P x j k + P x i k * P' x j k)) x :=
        HasDerivAt.fun_sum fun k _ => (hP x hx i k).mul (hP x hx j k)
      convert h1.sub (h2.const_mul c⁻¹) using 1
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        transpose_apply, smul_eq_mul, sum_add_distrib]
    have hzero : ∀ x, ((Φ' x)ᵀ * Φ x + (Φ x)ᵀ * Φ' x -
        c⁻¹ • (P' x * (P x)ᵀ + P x * (P' x)ᵀ)) i j = 0 := by
      intro x
      rw [flow_derivative_eq_zero d T (Φ x) (P x) hc.ne']
      rfl
    exact const_of_hasDerivAt_zero (fun x hx => by rw [← hzero x]; exact hder x hx) ht
  refine ⟨hconst, fun t ht u => ?_⟩
  have e : (Φ t)ᵀ * Φ t = (Φ 0)ᵀ * Φ 0 - c⁻¹ • (P 0 * (P 0)ᵀ) + c⁻¹ • (P t * (P t)ᵀ) := by
    rw [← hconst t ht]
    abel
  have hnn : 0 ≤ u ⬝ᵥ ((P t * (P t)ᵀ) *ᵥ u) := by
    have := dotProduct_mulVec_self (P t)ᵀ u
    rw [transpose_transpose] at this
    rw [← this]
    exact dot_self_nonneg _
  rw [dotProduct_mulVec_self, e, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  have : 0 ≤ c⁻¹ * u ⬝ᵥ ((P t * (P t)ᵀ) *ᵥ u) := mul_nonneg (inv_nonneg.2 hc.le) hnn
  linarith

/-- **A discrete step of self-predictive learning with a latent model learned at the rate $c \ne 0$
adds $4\alpha^2(P R^\top R P^\top - c \Phi^\top R R^\top \Phi)$ to
$\Phi^\top \Phi - P P^\top / c$.** Let $S$ and $K$ be finite index sets, let $d$ be a real weight on
each state of $S$, of any sign, with diagonal matrix $D$, let $T$ be a real $S \times S$ matrix,
$\Phi$ a real $S \times K$ matrix and $P$ a real $K \times K$ matrix. Let $c \ne 0$ and $\alpha$ be
real numbers, and let $R = D(\Phi P - T\Phi)$. Then the step $\Phi^+ = \Phi - 2\alpha R P^\top$,
$P^+ = P - 2\alpha c \Phi^\top R$ satisfies
$$\Phi^{+\top} \Phi^+ - P^+ P^{+\top} / c$$
$$= \Phi^\top \Phi - P P^\top / c + 4\alpha^2 (P R^\top R P^\top - c \Phi^\top R R^\top \Phi).$$

Source: derived here. -/
theorem learned_model_step (d : S → ℝ) (T : Matrix S S ℝ) (Φ : Matrix S κ ℝ) (P : Matrix κ κ ℝ)
    {c : ℝ} (hc : c ≠ 0) (α : ℝ) :
    let R := diagonal d * (Φ * P - T * Φ)
    (Φ - (2 * α) • (R * Pᵀ))ᵀ * (Φ - (2 * α) • (R * Pᵀ)) -
        c⁻¹ • ((P - (2 * α * c) • (Φᵀ * R)) * (P - (2 * α * c) • (Φᵀ * R))ᵀ) =
      Φᵀ * Φ - c⁻¹ • (P * Pᵀ) + (4 * α ^ 2) • (P * Rᵀ * (R * Pᵀ) - c • (Φᵀ * R * (Rᵀ * Φ))) := by
  intro R
  simp only [transpose_sub, transpose_smul, transpose_mul, transpose_transpose, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc]
  match_scalars <;> field_simp <;> ring

/-! ### A representation that collapses with a learned latent model -/

/-- **With a learned latent model, the representation can collapse to $0$; with the latent model
that solves the normal equations, the same representation does not move.** Take two states with the
weights $1/2$, the $2 \times 2$ matrix $T$ with all entries $1/2$ and one feature; for real
$\varphi$ and $p$ let $\Phi = \varphi (1, -1)^\top$ and $P = (p)$. Let $c > 0$. Then:

1. the velocities $-2 D(\Phi P - T\Phi) P^\top$ and $-2c \Phi^\top D(\Phi P - T\Phi)$ at $(\Phi, P)$
   are $-p^2 \varphi (1, -1)^\top$ and $(-2c\varphi^2 p)$, for all real $\varphi$ and $p$;
2. for all real functions $\varphi$ and $p$ on $\mathbb{R}$ with the derivatives
   $\varphi' = -p^2 \varphi$ and $p' = -2c\varphi^2 p$ at every $t \ge 0$ and
   $2c\varphi(0)^2 < p(0)^2$:
   $\varphi(t)^2 \le \varphi(0)^2 e^{-2(p(0)^2 - 2c\varphi(0)^2)t}$ for every $t \ge 0$, and
   $\varphi(t) \to 0$ as $t \to \infty$; by item 1, such functions make
   $\Phi(t) = \varphi(t) (1, -1)^\top$ and $P(t) = (p(t))$ a flow for $t \ge 0$ with the latent
   model learned at the rate $c$;
3. for $\varphi \ne 0$, a $1 \times 1$ matrix $Q$ solves the normal equations
   $\Phi^\top D \Phi Q = \Phi^\top D T \Phi$ exactly when $Q = 0$;
4. with $P = 0$, the velocity $-2 D(\Phi P - T\Phi) P^\top$ is $0$.

Source: derived here. -/
theorem learned_model_can_collapse {c : ℝ} (hc : 0 < c) :
    let d : Fin 2 → ℝ := fun _ => 1 / 2
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1 / 2
    let rep : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun φ => Matrix.of fun s _ => φ * ![1, -1] s
    let lat : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun p => Matrix.of fun _ _ => p
    (∀ φ p : ℝ, (-2 : ℝ) • (diagonal d * (rep φ * lat p - T * rep φ) * (lat p)ᵀ) =
        rep (-(p ^ 2 * φ)) ∧
        (-2 * c) • ((rep φ)ᵀ * (diagonal d * (rep φ * lat p - T * rep φ))) =
          lat (-2 * c * φ ^ 2 * p)) ∧
      (∀ φ p : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt φ (-(p t ^ 2 * φ t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt p (-2 * c * φ t ^ 2 * p t) t) → 2 * c * φ 0 ^ 2 < p 0 ^ 2 →
        (∀ t, 0 ≤ t →
          φ t ^ 2 ≤ φ 0 ^ 2 * Real.exp (-(2 * (p 0 ^ 2 - 2 * c * φ 0 ^ 2)) * t)) ∧
          Tendsto φ atTop (𝓝 0)) ∧
      (∀ φ : ℝ, φ ≠ 0 → ∀ Q : Matrix (Fin 1) (Fin 1) ℝ,
        ((rep φ)ᵀ * diagonal d * rep φ * Q = (rep φ)ᵀ * diagonal d * T * rep φ ↔ Q = 0)) ∧
      (∀ φ : ℝ, (-2 : ℝ) • (diagonal d * (rep φ * (0 : Matrix (Fin 1) (Fin 1) ℝ) - T * rep φ) *
        (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ) = 0) := by
  intro d T rep lat
  refine ⟨fun φ p => ⟨?_, ?_⟩, fun φ p hφ hp hδ => ?_, fun φ hφ Q => ?_, fun φ => ?_⟩
  · ext s i
    fin_cases s <;> fin_cases i
    · simp only [one_div, Nat.succ_eq_add_one, Nat.reduceAdd, transpose_of, Fin.zero_eta,
        Fin.isValue, Matrix.smul_apply, Matrix.mul_apply, univ_unique, Fin.default_eq_zero,
        diagonal_apply, Matrix.sub_apply, of_apply, sum_const, card_singleton, one_smul,
        Fin.sum_univ_two, cons_val_zero, mul_one, cons_val_one, cons_val_fin_one, mul_neg,
        add_neg_cancel, sub_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte,
        Function.swap, smul_eq_mul, neg_mul, neg_inj, d, rep, lat, T]
      ring
    · simp only [one_div, Nat.succ_eq_add_one, Nat.reduceAdd, transpose_of, Fin.mk_one, Fin.isValue,
        Fin.zero_eta, Matrix.smul_apply, Matrix.mul_apply, univ_unique, Fin.default_eq_zero,
        diagonal_apply, Matrix.sub_apply, of_apply, sum_const, card_singleton, one_smul,
        Fin.sum_univ_two, cons_val_zero, mul_one, cons_val_one, cons_val_fin_one, mul_neg,
        add_neg_cancel, sub_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, neg_mul,
        Function.swap, smul_eq_mul, neg_neg, d, rep, lat, T]
      ring
  · ext i j
    fin_cases i
    fin_cases j
    simp only [neg_mul, Nat.succ_eq_add_one, Nat.reduceAdd, transpose_of, one_div, Fin.zero_eta,
      Fin.isValue, Matrix.smul_apply, Matrix.mul_apply, of_apply, Function.swap, diagonal_apply,
      Matrix.sub_apply, univ_unique, Fin.default_eq_zero, sum_const, card_singleton, one_smul,
      Fin.sum_univ_two, cons_val_zero, mul_one, cons_val_one, cons_val_fin_one, mul_neg,
      add_neg_cancel, sub_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, neg_neg,
      smul_eq_mul, neg_inj, rep, d, lat, T]
    ring
  · -- `2 φ² - p² / c` is constant along the flow.
    set δ := p 0 ^ 2 - 2 * c * φ 0 ^ 2 with hδdef
    have hδ0 : 0 < δ := by linarith
    have hconst : ∀ t, 0 ≤ t → 2 * φ t ^ 2 - p t ^ 2 / c = 2 * φ 0 ^ 2 - p 0 ^ 2 / c := by
      intro t ht
      have hder : ∀ x, 0 ≤ x → HasDerivAt (fun τ => 2 * φ τ ^ 2 - p τ ^ 2 / c) 0 x := by
        intro x hx
        have := (((hφ x hx).pow 2).const_mul 2).sub (((hp x hx).pow 2).div_const c)
        convert this using 1
        field_simp
        ring
      exact const_of_hasDerivAt_zero hder ht
    have hpδ : ∀ t, 0 ≤ t → δ ≤ p t ^ 2 := by
      intro t ht
      have h := hconst t ht
      have e : p t ^ 2 = 2 * c * φ t ^ 2 + δ := by
        have e1 : p t ^ 2 = c * (2 * φ t ^ 2) - c * (2 * φ t ^ 2 - p t ^ 2 / c) := by
          field_simp
          ring
        rw [e1, h, hδdef]
        field_simp
        ring
      rw [e]
      have := sq_nonneg (φ t)
      nlinarith
    -- `φ² e^{2δ t}` does not increase.
    have hderφ : ∀ t, 0 ≤ t → HasDerivAt (fun t => φ t ^ 2 * Real.exp (2 * δ * t))
        (2 * φ t ^ 2 * (δ - p t ^ 2) * Real.exp (2 * δ * t)) t := by
      intro t ht
      have h1 := ((hφ t ht).pow 2).mul (((hasDerivAt_id t).const_mul (2 * δ)).exp)
      refine h1.congr_deriv ?_
      simp only [id, mul_one, Pi.pow_apply]
      ring
    have hanti : AntitoneOn (fun t => φ t ^ 2 * Real.exp (2 * δ * t)) (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (f' := fun t =>
        2 * φ t ^ 2 * (δ - p t ^ 2) * Real.exp (2 * δ * t))
        (fun t ht => (hderφ t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
        (fun t ht => ?_)
      · rw [interior_Ici] at ht
        exact (hderφ t (le_of_lt ht)).hasDerivWithinAt
      · rw [interior_Ici] at ht
        have h1 : δ - p t ^ 2 ≤ 0 := by linarith [hpδ t (le_of_lt ht)]
        have h4 : 0 ≤ 2 * φ t ^ 2 * Real.exp (2 * δ * t) := by positivity
        have h5 := mul_nonpos_of_nonneg_of_nonpos h4 h1
        calc 2 * φ t ^ 2 * (δ - p t ^ 2) * Real.exp (2 * δ * t)
            = 2 * φ t ^ 2 * Real.exp (2 * δ * t) * (δ - p t ^ 2) := by ring
          _ ≤ 0 := h5
    have hbound : ∀ t, 0 ≤ t →
        φ t ^ 2 ≤ φ 0 ^ 2 * Real.exp (-(2 * δ) * t) := by
      intro t ht
      have h := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
      simp only [mul_zero, Real.exp_zero, mul_one] at h
      have e : φ t ^ 2 = φ t ^ 2 * Real.exp (2 * δ * t) * Real.exp (-(2 * δ) * t) := by
        rw [mul_assoc, ← Real.exp_add, show 2 * δ * t + -(2 * δ) * t = 0 by ring, Real.exp_zero,
          mul_one]
      rw [e]
      exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    refine ⟨hbound, ?_⟩
    have hexp : Tendsto (fun t => φ 0 ^ 2 * Real.exp (-(2 * δ) * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -(2 * δ) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      have := (Real.tendsto_exp_atBot.comp h1).const_mul (φ 0 ^ 2)
      simpa using this
    have hsq : Tendsto (fun t => φ t ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _)
        (eventually_atTop.2 ⟨0, fun t ht => hbound t ht⟩) hexp
    have h1 := hsq.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h1
    exact (tendsto_zero_iff_abs_tendsto_zero φ).2 h1
  · have hL : (rep φ)ᵀ * diagonal d * rep φ * Q = (φ ^ 2) • Q := by
      ext i j
      fin_cases i
      fin_cases j
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, transpose_of, one_div, Fin.zero_eta,
        Fin.isValue, Matrix.mul_apply, univ_unique, Fin.default_eq_zero, of_apply, Function.swap,
        diagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, Fin.sum_univ_two,
        cons_val_zero, mul_one, cons_val_one, cons_val_fin_one, mul_neg, neg_mul, neg_neg,
        sum_singleton, Matrix.smul_apply, smul_eq_mul, mul_eq_mul_right_iff, rep, d]
      left
      ring
    have hR : (rep φ)ᵀ * diagonal d * T * rep φ = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, transpose_of, one_div, Fin.zero_eta,
        Fin.isValue, Matrix.mul_apply, of_apply, Function.swap, diagonal_apply, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, ↓reduceIte, Fin.sum_univ_two, cons_val_zero, mul_one, cons_val_one,
        cons_val_fin_one, mul_neg, neg_mul, add_neg_cancel, zero_mul, sum_const_zero,
        Matrix.zero_apply, rep, d, T]
    rw [hL, hR, smul_eq_zero]
    simp [hφ]
  · simp

end Cslib.MachineLearning.SelfPredictiveSteps
