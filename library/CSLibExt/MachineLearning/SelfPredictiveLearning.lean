/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.Tactic.Module

/-!
# Self-predictive learning keeps its Gram matrix on every interval of times

Let $X$ be a finite set of states with real weights $d_x$, $\Delta$ the diagonal matrix of the
weights and $T$ a real $X \times X$ matrix. A representation is a real $X \times K$ matrix $\Phi$,
with one row of features $\varphi_x$ per state, and a latent model is a real $K \times K$ matrix
$P$. The self-predictive flow is the system
$$\Phi^\top \Delta \Phi P = \Phi^\top \Delta T \Phi, \qquad
  \Phi' = -2 \Delta (\Phi P - T \Phi) P^\top.$$

When the entries of $T$ are nonnegative, its rows sum to $1$ and the weights are nonnegative, for
example for the transition matrix of a policy, the flow has a meaning in terms of the loss of
predicting the next features, $\sum_x d_x \sum_y T(x, y) \|P^\top \varphi_x - \varphi_y\|^2$: at
every time $P$ minimizes this loss for the current $\Phi$, and $\Phi$ follows minus the gradient of
the loss with the target features $\varphi_y$ held fixed. This reading is that of Tang et al.,
equations (3) and (4), p. 3, and Appendix A.1, p. 12 (not read; unverified); no declaration below
states it, and the results below do not use this assumption.

* The Gram matrix $\Phi^\top \Phi$ is constant along every solution on an interval of times, so the
  representation keeps its rank and orthonormal features stay orthonormal. For the dynamics of
  Tang et al. this is their Theorem 1, p. 3; here the weights and $T$ are arbitrary.
* With all weights equal to $\delta \ne 0$ and features that are orthonormal at one time,
  $P = \Phi^\top T \Phi$ at every time. If moreover $T$ is symmetric, the trace objective
  $\operatorname{tr}((\Phi^\top T \Phi)^2)$ has derivative $2/\delta$ times the sum of the squares
  of the entries of $\Phi'$, so it is monotone on every interval of times. For $\delta > 0$ the
  monotonicity is Theorem 6 of Tang et al., p. 4; here $\delta$ may have either sign and the
  derivative is exact.

## Implementation notes

Solutions are defined on any set of times, with derivatives within it; the theorems take the set
convex, so they hold on every interval. Derivatives are taken entrywise, and the latent model need
not depend differentiably on the time.

## References

* Y. Tang, Z. D. Guo, P. H. Richemond, B. Avila Pires, Y. Chandak, R. Munos, M. Rowland,
  M. Gheshlaghi Azar, C. Le Lan, C. Lyle, A. György, S. Thakoor, W. Dabney, B. Piot,
  D. Calandriello and M. Valko, *Understanding Self-Predictive Learning for Reinforcement
  Learning*, International Conference on Machine Learning, PMLR 202, 2023, equations (3) and (4)
  and Theorem 1, p. 3, Theorem 6, p. 4, and Appendix A.1, p. 12, with the proofs of Theorems 1 and
  6 on pp. 12 and 13 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.SelfPredictiveLearning

open Matrix Finset

variable {X K : Type*} [Fintype X] [Fintype K] [DecidableEq X]

/-- **Velocity of the features in self-predictive learning.** Let $X$ and $K$ be finite sets, $d : X
\to \mathbb{R}$ weights with diagonal matrix $\Delta$, $T$ a real $X \times X$ matrix, $\Phi$ a real
$X \times K$ matrix of features and $P$ a real $K \times K$ latent model. The velocity is $$-2 \,
\Delta \, (\Phi P - T \Phi) \, P^\top.$$ If $P$ makes the weighted squared error of the prediction
of $T \Phi$ by $\Phi P$ stationary, this is the direction in which self-predictive learning moves
$\Phi$.

Source: Y. Tang, Z. D. Guo, P. H. Richemond, B. Avila Pires, Y. Chandak, R. Munos, M. Rowland, M.
Gheshlaghi Azar, C. Le Lan, C. Lyle, A. György, S. Thakoor, W. Dabney, B. Piot, D. Calandriello and
M. Valko, *Understanding Self-Predictive Learning for Reinforcement Learning*, International
Conference on Machine Learning, PMLR 202, 2023, equations (3) and (4), p. 3 (not read; unverified);
adapted: weights of any sign, any real matrix $T$, and a formula for every $P$. -/
def velocity (d : X → ℝ) (T : Matrix X X ℝ) (Φ : Matrix X K ℝ) (P : Matrix K K ℝ) :
    Matrix X K ℝ :=
  (-2 : ℝ) • (diagonal d * (Φ * P - T * Φ) * Pᵀ)

/-- **Self-predictive learning flow.** Let $X$ and $K$ be finite sets, $d : X \to \mathbb{R}$
weights on $X$ with diagonal matrix $\Delta$, $T$ a real $X \times X$ matrix and $I$ a set of real
times. A pair of a representation $\Phi(t)$, a real $X \times K$ matrix, and a latent model $P(t)$,
a real $K \times K$ matrix, for $t \in I$, is a solution of self-predictive learning on $I$ if, for
every $t \in I$, the normal equations
$$\Phi(t)^\top \Delta\, \Phi(t)\, P(t) = \Phi(t)^\top \Delta\, T\, \Phi(t)$$
hold and every entry of $\Phi$ has, at $t$ and within $I$, the derivative given by
$$\Phi'(t) = -2\, \Delta \bigl(\Phi(t) P(t) - T \Phi(t)\bigr) P(t)^\top.$$

Source: Y. Tang, Z. D. Guo, P. H. Richemond, B. Avila Pires, Y. Chandak, R. Munos, M. Rowland,
M. Gheshlaghi Azar, C. Le Lan, C. Lyle, A. György, S. Thakoor, W. Dabney, B. Piot, D. Calandriello
and M. Valko, *Understanding Self-Predictive Learning for Reinforcement Learning*, International
Conference on Machine Learning, PMLR 202, 2023, equations (3) and (4), p. 3 (not read; unverified);
adapted: here with real weights $d$ of any sign, any real matrix $T$, and solutions on any set of
times. -/
def IsSelfPredictiveFlow (d : X → ℝ) (T : Matrix X X ℝ) (I : Set ℝ) (Φ : ℝ → Matrix X K ℝ)
    (P : ℝ → Matrix K K ℝ) : Prop :=
  ∀ t ∈ I, (Φ t)ᵀ * diagonal d * Φ t * P t = (Φ t)ᵀ * diagonal d * T * Φ t ∧
    ∀ x k, HasDerivWithinAt (fun s => Φ s x k) (velocity d T (Φ t) (P t) x k) I t

section Calculus

variable {m n p : Type*} [Fintype n] {I : Set ℝ} {t : ℝ}

-- Entrywise derivatives of a product of matrix-valued functions.
private theorem hasDerivWithinAt_mul_apply {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ}
    {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    (hA : ∀ i j, HasDerivWithinAt (fun s => A s i j) (A' i j) I t)
    (hB : ∀ i j, HasDerivWithinAt (fun s => B s i j) (B' i j) I t) (i : m) (j : p) :
    HasDerivWithinAt (fun s => (A s * B s) i j) ((A' * B t + A t * B') i j) I t := by
  have e1 : (fun s => (A s * B s) i j) = fun s => ∑ k, A s i k * B s k j :=
    funext fun s => Matrix.mul_apply
  have e2 : (A' * B t + A t * B') i j = ∑ k, (A' i k * B t k j + A t i k * B' k j) := by
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [e1, e2]
  exact HasDerivWithinAt.fun_sum fun k _ => (hA i k).mul (hB k j)

-- The trace of a matrix-valued function with entrywise derivatives.
private theorem hasDerivWithinAt_trace {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ}
    (hA : ∀ i j, HasDerivWithinAt (fun s => A s i j) (A' i j) I t) :
    HasDerivWithinAt (fun s => trace (A s)) (trace A') I t :=
  HasDerivWithinAt.fun_sum fun i _ => hA i i

end Calculus

/-- **On every interval of times, the Gram matrix $\Phi^\top \Phi$ of the representation of a
solution of self-predictive learning is constant, and so is the rank of $\Phi$, for any real weights
and any real matrix $T$.** Let $X$ and $K$ be finite sets, $d : X \to \mathbb{R}$ weights on $X$
with diagonal matrix $\Delta$, $T$ a real $X \times X$ matrix and $I$ an interval of real times. Let
$\Phi(t)$, real $X \times K$ matrices, and $P(t)$, real $K \times K$ matrices, for $t \in I$,
satisfy, for every $t \in I$, the normal equations
$\Phi(t)^\top \Delta \Phi(t) P(t) = \Phi(t)^\top \Delta T \Phi(t)$ and, entrywise and within $I$,
$\Phi'(t) = -2 \Delta (\Phi(t) P(t) - T \Phi(t)) P(t)^\top$. Then for all $s, t \in I$,
$$\Phi(s)^\top \Phi(s) = \Phi(t)^\top \Phi(t),$$
and $\Phi(s)$ and $\Phi(t)$ have the same rank.

Source: the constancy of the Gram matrix is Y. Tang, Z. D. Guo, P. H. Richemond, B. Avila Pires, Y.
Chandak, R. Munos, M. Rowland, M. Gheshlaghi Azar, C. Le Lan, C. Lyle, A. György, S. Thakoor, W.
Dabney, B. Piot, D. Calandriello and M. Valko, *Understanding Self-Predictive Learning for
Reinforcement Learning*, International Conference on Machine Learning, PMLR 202, 2023, Theorem 1, p.
3, with its proof on p. 12 (not read; unverified), there for the dynamics (4) of that work; here for
real weights $d$ of any sign and any real matrix $T$. Derived here: the equality of the ranks. -/
theorem transpose_mul_self_eq_of_isSelfPredictiveFlow {d : X → ℝ} {T : Matrix X X ℝ}
    {I : Set ℝ} {Φ : ℝ → Matrix X K ℝ} {P : ℝ → Matrix K K ℝ}
    (h : IsSelfPredictiveFlow d T I Φ P) (hI : Convex ℝ I) {s t : ℝ} (hs : s ∈ I)
    (ht : t ∈ I) : (Φ s)ᵀ * Φ s = (Φ t)ᵀ * Φ t ∧ (Φ s).rank = (Φ t).rank := by
  have hG : (Φ s)ᵀ * Φ s = (Φ t)ᵀ * Φ t := by
    ext k l
    have hd : ∀ u ∈ I, HasDerivWithinAt (fun r => ((Φ r)ᵀ * Φ r) k l) 0 I u := by
      intro u hu
      obtain ⟨hn, hf⟩ := h u hu
      set V := velocity d T (Φ u) (P u)
      have hz : (Φ u)ᵀ * V = 0 := by
        have h0 : (Φ u)ᵀ * diagonal d * (Φ u * P u - T * Φ u) = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hn, sub_self]
        simp only [V, velocity, Matrix.mul_smul, ← Matrix.mul_assoc, h0, Matrix.zero_mul,
          smul_zero]
      have hz' : Vᵀ * Φ u = 0 := by
        have := congrArg transpose hz
        rwa [transpose_mul, transpose_transpose, transpose_zero] at this
      have hd := hasDerivWithinAt_mul_apply (A := fun r => (Φ r)ᵀ) (B := Φ) (A' := Vᵀ)
        (fun i j => hf j i) hf k l
      rw [hz, hz', add_zero] at hd
      exact hd.congr_deriv rfl
    have := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun _ _ => le_of_eq norm_zero)
      ht hs
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact ⟨hG, by rw [← rank_transpose_mul_self (Φ s), ← rank_transpose_mul_self (Φ t), hG]⟩

/-- **For a solution of self-predictive learning on an interval of times, with all weights equal to
a real number $\delta \ne 0$ and features that are orthonormal at one time, the latent model is
$\Phi^\top T \Phi$, and for a symmetric matrix $T$ the trace objective
$\operatorname{tr}((\Phi^\top T \Phi)^2)$ is nondecreasing if $\delta > 0$ and nonincreasing if
$\delta < 0$.** Let $X$ and $K$ be finite sets, $\delta \ne 0$ a real number, $T$ a real
$X \times X$ matrix and $I$ an interval of real times. Let $\Phi(t)$, real $X \times K$ matrices,
and $P(t)$, real $K \times K$ matrices, be given for every real $t$, and put
$V(t) = -2 \delta (\Phi(t) P(t) - T \Phi(t)) P(t)^\top$. Suppose that, for every $t \in I$, the
normal equations $\Phi(t)^\top \Phi(t) P(t) = \Phi(t)^\top T \Phi(t)$ hold and $\Phi$ has, entrywise
and within $I$, the derivative $V(t)$ at $t$: this is the self-predictive flow with all weights
equal to $\delta$. Suppose also that $\Phi(t_0)^\top \Phi(t_0)$ is the identity for some
$t_0 \in I$. Then:

1. $P(t) = \Phi(t)^\top T \Phi(t)$ for every $t \in I$;
2. for every $t$ at which $P(t)$ is invertible, $V(t) = 0$ if and only if
   $T \Phi(t) = \Phi(t) P(t)$;
3. if $T$ is symmetric, then $f(t) = \operatorname{tr}\bigl((\Phi(t)^\top T \Phi(t))^2\bigr)$ has,
   within $I$ and at every $t \in I$, the derivative $(2/\delta) \|V(t)\|^2$, where $\|V(t)\|^2$ is
   the sum of the squares of the entries of $V(t)$; $f$ is nondecreasing on $I$ if $\delta > 0$ and
   nonincreasing on $I$ if $\delta < 0$.

Source: the monotonicity in item 3 for $\delta > 0$ is Y. Tang, Z. D. Guo, P. H. Richemond, B. Avila
Pires, Y. Chandak, R. Munos, M. Rowland, M. Gheshlaghi Azar, C. Le Lan, C. Lyle, A. György, S.
Thakoor, W. Dabney, B. Piot, D. Calandriello and M. Valko, *Understanding Self-Predictive Learning
for Reinforcement Learning*, International Conference on Machine Learning, PMLR 202, 2023, Theorem
6, p. 4, with its proof on p. 13 (not read; unverified), there for a symmetric matrix and an
orthonormal initialization; here the features are orthonormal at one time of the interval and
$\delta$ may have either sign. The latent model $\Phi^\top T \Phi$ of item 1, for orthonormal
features, is also in that work (not read; unverified). Derived here: item 2, the exact derivative
$(2/\delta) \|V(t)\|^2$ and the case $\delta < 0$ in item 3. -/
theorem hasDerivWithinAt_trace_sq_of_isSelfPredictiveFlow [DecidableEq K] {δ : ℝ}
    {T : Matrix X X ℝ} {I : Set ℝ} {Φ : ℝ → Matrix X K ℝ} {P : ℝ → Matrix K K ℝ}
    (h : IsSelfPredictiveFlow (fun _ => δ) T I Φ P) (hI : Convex ℝ I) (hδ : δ ≠ 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h1 : (Φ t₀)ᵀ * Φ t₀ = 1) :
    (∀ t ∈ I, P t = (Φ t)ᵀ * T * Φ t) ∧
    (∀ t, IsUnit (P t) → (velocity (fun _ => δ) T (Φ t) (P t) = 0 ↔ T * Φ t = Φ t * P t)) ∧
    (Tᵀ = T →
      (∀ t ∈ I, HasDerivWithinAt (fun s => trace (((Φ s)ᵀ * T * Φ s) ^ 2))
        (2 / δ * ∑ x, ∑ k, velocity (fun _ => δ) T (Φ t) (P t) x k ^ 2) I t) ∧
      (0 < δ → MonotoneOn (fun s => trace (((Φ s)ᵀ * T * Φ s) ^ 2)) I) ∧
      (δ < 0 → AntitoneOn (fun s => trace (((Φ s)ᵀ * T * Φ s) ^ 2)) I)) := by
  have key : ∀ t ∈ I, (Φ t)ᵀ * Φ t = 1 := fun t ht =>
    (transpose_mul_self_eq_of_isSelfPredictiveFlow h hI ht ht₀).1.trans h1
  have hTD : ∀ (M : Matrix X K ℝ) t, (Φ t)ᵀ * diagonal (fun _ : X => δ) * M =
      δ • ((Φ t)ᵀ * M) := fun M t => by
    rw [Matrix.mul_assoc, ← Matrix.smul_eq_diagonal_mul, Matrix.mul_smul]
  have hP : ∀ t ∈ I, P t = (Φ t)ᵀ * T * Φ t := by
    intro t ht
    have hn := (h t ht).1
    rw [Matrix.mul_assoc _ (Φ t), hTD, Matrix.mul_assoc _ T, hTD] at hn
    have := smul_right_injective _ hδ hn
    rwa [← Matrix.mul_assoc, key t ht, Matrix.one_mul, ← Matrix.mul_assoc] at this
  refine ⟨hP, fun t hu => ?_, fun hT => ?_⟩
  · have hdet : IsUnit (P t)ᵀ.det := (Matrix.isUnit_iff_isUnit_det _).1 ((isUnit_transpose _).2 hu)
    simp only [velocity, ← Matrix.smul_eq_diagonal_mul, Matrix.smul_mul, smul_smul]
    rw [smul_eq_zero, or_iff_right (mul_ne_zero (by norm_num) hδ)]
    constructor
    · intro h0
      have hM : Φ t * P t - T * Φ t = 0 :=
        calc Φ t * P t - T * Φ t = (Φ t * P t - T * Φ t) * ((P t)ᵀ * (P t)ᵀ⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
          _ = 0 := by rw [← Matrix.mul_assoc, h0, Matrix.zero_mul]
      exact (sub_eq_zero.1 hM).symm
    · intro h0
      rw [h0, sub_self, Matrix.zero_mul]
  have hderiv : ∀ t ∈ I, HasDerivWithinAt (fun s => trace (((Φ s)ᵀ * T * Φ s) ^ 2))
      (2 / δ * ∑ x, ∑ k, velocity (fun _ => δ) T (Φ t) (P t) x k ^ 2) I t := by
    intro t ht
    set Φ₀ := Φ t
    set P₀ := P t
    set V := velocity (fun _ => δ) T Φ₀ P₀
    have hf := (h t ht).2
    have hT' : ∀ i j, HasDerivWithinAt (fun _ : ℝ => T i j) ((0 : Matrix X X ℝ) i j) I t :=
      fun i j => hasDerivWithinAt_const _ _ _
    have hQ := hasDerivWithinAt_mul_apply (A := fun s => (Φ s)ᵀ * T) (B := Φ)
      (hasDerivWithinAt_mul_apply (A := fun s => (Φ s)ᵀ) (A' := Vᵀ) (fun i j => hf j i) hT') hf
    have hf2 := hasDerivWithinAt_trace (hasDerivWithinAt_mul_apply hQ hQ)
    simp only [sq]
    refine hf2.congr_deriv ?_
    -- The algebra of the derivative.
    have hP₀ : (Φ t)ᵀ * T * Φ t = P₀ := (hP t ht).symm
    have hPs : P₀ᵀ = P₀ := by
      rw [← hP₀, transpose_mul, transpose_mul, transpose_transpose, hT, Matrix.mul_assoc]
    set W := T * Φ₀ - Φ₀ * P₀
    have hΦW : Φ₀ᵀ * W = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, key t ht, Matrix.one_mul, hP₀,
        sub_self]
    have hV : V = (2 * δ) • (W * P₀) := by
      have e : Φ₀ * P₀ - T * Φ₀ = -W := (neg_sub _ _).symm
      simp only [V, velocity, ← Matrix.smul_eq_diagonal_mul, hPs, Matrix.smul_mul, e,
        Matrix.neg_mul]
      module
    have hc : (2 * δ) ≠ 0 := mul_ne_zero two_ne_zero hδ
    have hΦV : Φ₀ᵀ * V = 0 := by
      rw [hV, Matrix.mul_smul, ← Matrix.mul_assoc, hΦW, Matrix.zero_mul, smul_zero]
    have hΦT : Φ₀ᵀ * T = Wᵀ + P₀ * Φ₀ᵀ := by
      have e : T * Φ₀ = W + Φ₀ * P₀ := by simp only [W, sub_add_cancel]
      have := congrArg transpose e
      rwa [transpose_mul, hT, transpose_add, transpose_mul, hPs] at this
    set B := Φ₀ᵀ * T * V
    have hB : Vᵀ * T * Φ₀ = Bᵀ := by
      simp only [B, transpose_mul, transpose_transpose, hT, Matrix.mul_assoc]
    have h1' : trace (P₀ * Bᵀ) = trace (P₀ * B) := by
      rw [← trace_transpose, transpose_mul, transpose_transpose, hPs, trace_mul_comm]
    have hPB : P₀ * B = (2 * δ)⁻¹ • (Vᵀ * V) := by
      have hWP : W * P₀ = (2 * δ)⁻¹ • V := by rw [hV, inv_smul_smul₀ hc]
      have hPW : P₀ * Wᵀ = (2 * δ)⁻¹ • Vᵀ := by
        rw [← hPs, ← transpose_mul, hWP, transpose_smul]
      calc P₀ * B = P₀ * ((Φ₀ᵀ * T) * V) := rfl
        _ = P₀ * (Wᵀ * V + P₀ * (Φ₀ᵀ * V)) := by rw [hΦT, Matrix.add_mul, Matrix.mul_assoc]
        _ = (P₀ * Wᵀ) * V := by rw [hΦV, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
        _ = _ := by rw [hPW, Matrix.smul_mul]
    have htr : trace (Vᵀ * V) = ∑ x, ∑ k, V x k ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm
    rw [Matrix.mul_zero, add_zero, hP₀, hB, trace_add, trace_mul_comm _ P₀, Matrix.mul_add,
      trace_add, h1', hPB, trace_smul, htr, smul_eq_mul]
    field_simp
    ring
  have hcont : ContinuousOn (fun s => trace (((Φ s)ᵀ * T * Φ s) ^ 2)) I :=
    fun s hs => (hderiv s hs).continuousWithinAt
  have hint : ∀ s ∈ interior I, HasDerivWithinAt (fun s => trace (((Φ s)ᵀ * T * Φ s) ^ 2))
      (2 / δ * ∑ x, ∑ k, velocity (fun _ => δ) T (Φ s) (P s) x k ^ 2) (interior I) s :=
    fun s hs => (hderiv s (interior_subset hs)).mono interior_subset
  have hnn : ∀ s, 0 ≤ ∑ x, ∑ k, velocity (fun _ => δ) T (Φ s) (P s) x k ^ 2 := fun s =>
    Fintype.sum_nonneg fun x => Fintype.sum_nonneg fun k => sq_nonneg _
  exact ⟨hderiv,
    fun hδ0 => monotoneOn_of_hasDerivWithinAt_nonneg hI hcont hint fun s _ =>
      mul_nonneg (div_nonneg zero_le_two hδ0.le) (hnn s),
    fun hδ0 => antitoneOn_of_hasDerivWithinAt_nonpos hI hcont hint fun s _ =>
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos zero_le_two hδ0.le) (hnn s)⟩

end Cslib.MachineLearning.SelfPredictiveLearning
