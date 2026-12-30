/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Classification.LogisticSVM
public import MathlibExt.Analysis.ODE.MaximalSolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Probability.Statistics.GLM.Canonical
import MathlibExt.Probability.Statistics.LogisticRegression
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Gradient flow for the empirical logistic loss

Let `X ∈ ℝ^{n × d}` be a matrix with rows `xᵢ ∈ ℝ^d` and let `yᵢ ∈ {-1, 1}` be labels. The
empirical logistic loss is `L(w) = ∑ᵢ ℓ(yᵢ ⟪w, xᵢ⟫)` with `ℓ(z) = log (1 + exp (-z))`; it is main's
logistic negative log-likelihood `Cslib.MachineLearning.LogisticSVM.logisticNLL` of the labels
`(1 + yᵢ) / 2 ∈ {0, 1}`, read as a function on `EuclideanSpace ℝ (Fin d)`. The logistic gradient
flow is the solution of `ẇ = -∇L(w)` with `w(0) = w₀`.

## Main definitions

* `logisticGradientFlow X y w₀`: the solution `w : ℝ → ℝ^d` of `ẇ(t) = -∇L(w(t))` with
  `w(0) = w₀`, given by the global existence theorem
  `MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz`.

## Main results

* `logisticNLL_eq_sum_log_one_add_exp_neg`: for labels in `{-1, 1}`, the negative log-likelihood
  of the labels `(1 + yᵢ) / 2` is `∑ᵢ log (1 + exp (-yᵢ ⟪w, xᵢ⟫))`.
* `gradient_logisticNLL_eq_neg_sum`: `∇L(w) = -∑ᵢ yᵢ xᵢ / (1 + exp (yᵢ ⟪w, xᵢ⟫))`.
* `hasDerivAt_deriv_log_one_add_exp_neg`: `ℓ''(z) = exp z / (1 + exp z)²`, which lies in
  `(0, 1/4]`.
* `inner_fderiv_gradient_logisticNLL_bounds`: the Hessian satisfies `0 ≼ ∇²L(w) ≼ XᵀX / 4`.
* `lipschitzWith_gradient`: `∇L` is Lipschitz with constant `‖XᵀX‖ / 4`, for the Euclidean
  operator norm.
* `logisticGradientFlow_zero`, `hasDerivAt_logisticGradientFlow` and
  `contDiff_logisticGradientFlow`: the flow starts at `w₀`, solves the equation at every time and
  is continuously differentiable; `eq_logisticGradientFlow`: every solution on `[0, ∞)` with the
  same start agrees with it there.
* `logisticGradientFlow_comp_mul`: for `c > 0`, `t ↦ w(c t)` is the gradient flow of `c L`, with
  the same trajectory on `[0, ∞)` and the same limiting directions.

## Implementation notes

The labels are any real numbers, mapped to `(1 + yᵢ) / 2`. For labels in `{-1, 1}` this is the
empirical logistic loss of the source; for other labels it is still a smooth convex function with
the same Hessian, so the flow and the Hessian and Lipschitz bounds hold as stated. The flow is
defined at all real times; only `t ≥ 0` is the gradient flow of the source.

## Relation to `main`

* The loss is `Cslib.MachineLearning.LogisticSVM.logisticNLL`. `main` has the same function as
  `MathlibExt.Probability.Statistics.LogisticRegression.logisticNLL` (equal by a private lemma
  here), whose `gradient_logisticNLL`, `lipschitzWith_gradient_logisticNLL` and
  `logisticNLL_eq_sum_margin_loss` give the gradient formula, the Lipschitz bound and the margin
  form here; as `Cslib.MachineLearning.LogisticRegression.risk X Y` for Boolean labels `Y`, the
  loss with the labels `LogisticRegression.ind (Y k)`; and, up to sign, as
  `MathlibExt.Probability.Statistics.GLM.logisticLogLik` (`logisticNLL_eq_neg_logisticLogLik`).
* The logistic loss `ℓ(z) = log (1 + exp (-z))` is `Real.softplus (-z)` and
  `Cslib.MachineLearning.LogisticRegression.logLoss true z`; the tests prove both identities and
  the one with `risk`. The statements keep the source's formula.
* The derivative of softplus is `Cslib.MachineLearning.LogisticSVM.hasDerivAt_log_one_add_exp`,
  also stated as `Real.hasDerivAt_softplus` and
  `MathlibExt.Probability.Statistics.GLM.hasDerivAt_log_one_add_exp`. Mathlib's
  `Real.hasDerivAt_sigmoid` and `Real.deriv_sigmoid` give `σ' = σ (1 - σ)` for the logistic
  function `σ`, which is `ℓ''`.
* `main` states the gradient and the Hessian of the loss through the log-likelihood of
  `MathlibExt.Probability.Statistics.GLM`: the score `hasFDerivAt_logisticLogLik` and
  `hasGradientAt_logisticLogLik`; the Hessian `hasFDerivAt_logisticScore`, `-Xᵀ W X` with
  `Wᵢ = σ(ηᵢ) (1 - σ(ηᵢ))`, with `logisticCumulant_glmHessian`; and its quadratic form along a
  line, `deriv2_logisticLogLik_line`. For Boolean labels, `Cslib.MachineLearning.LogisticRegression`
  has the gradient of the risk, `hasGradientAt_risk`, and `hasDerivAt_logLoss` for the log-loss.
  The bounds
  `0 ≤ ⟪∇²L(w) u, u⟫ ≤ ⟪Xᵀ X u, u⟫ / 4` of `inner_fderiv_gradient_logisticNLL_bounds` are new.
  Their proof computes `∇²L(w)` with `main`'s `gradient_logisticNLL`, `hasFDerivAt_logisticScore`,
  `CanonicalCumulant.dotProduct_glmHessian_mulVec` and `logisticCumulant_glmHessian`, and uses
  `MathlibExt.Probability.Statistics.GLM.sigmoid_mul_one_sub_pos`; the bound
  `σ(t) (1 - σ(t)) ≤ 1/4` is private in `MathlibExt.Probability.Statistics.LogisticRegression`, so
  it is proved again here.
* `main` defines no gradient flow of a function on `ℝ^d`;
  `Cslib.MachineLearning.NeuralTangentKernel` takes a trajectory that solves a gradient-flow
  equation as a hypothesis. Solutions exist by
  `MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz` and are
  unique on `[0, ∞)` by Mathlib's `ODE_solution_unique_of_mem_Icc_right`.

## References

* [K. Lyu and J. Li, *Gradient descent maximizes the margin of homogeneous neural networks*
  (§3; logistic loss in §4.4)][lyu2020gradient] (not read; unverified)
* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
  (Theorem 2.5 and Corollary 2.6)][teschl2012ode] (not read; unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.LogisticGradientFlow

open Real Matrix Set Filter
open Cslib.MachineLearning.LogisticSVM (logisticNLL hasDerivAt_log_one_add_exp)

variable {n d : ℕ}

/-- `main` has the logistic negative log-likelihood twice; the two definitions agree. -/
private theorem logisticNLL_eq_logisticNLL (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (θ : Fin d → ℝ) :
    logisticNLL X y θ = MathlibExt.Probability.Statistics.LogisticRegression.logisticNLL X y θ := by
  simp [logisticNLL, MathlibExt.Probability.Statistics.LogisticRegression.logisticNLL,
    Matrix.mulVec, dotProduct]

/-- The loss on `EuclideanSpace ℝ (Fin d)`, through either definition of the negative
log-likelihood. -/
private theorem logisticNLL_comp_ofLp (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    (fun w : EuclideanSpace ℝ (Fin d) => logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) =
      fun w => MathlibExt.Probability.Statistics.LogisticRegression.logisticNLL X
        (fun i => (1 + y i) / 2) w.ofLp :=
  funext fun _ => logisticNLL_eq_logisticNLL _ _ _

/-- **Empirical logistic loss.** Let $X \in \mathbb{R}^{n \times d}$ be a matrix with rows
$x_1, \dots, x_n \in \mathbb{R}^d$ and let $y_1, \dots, y_n \in \{-1, 1\}$. For every
$w \in \mathbb{R}^d$, the logistic negative log-likelihood of $X$ at $w$ with the labels
$(1 + y_i) / 2 \in \{0, 1\}$ is the empirical logistic loss

$$\mathcal{L}(w) = \sum_{i=1}^n \ell(y_i \langle w, x_i \rangle), \qquad
\ell(z) = \log(1 + e^{-z}).$$

Source: derived here, for the training loss of [K. Lyu and J. Li, *Gradient descent maximizes
the margin of homogeneous neural networks* (§3; logistic loss in §4.4)][lyu2020gradient] with a
linear model and the logistic loss (not read; unverified). -/
theorem logisticNLL_eq_sum_log_one_add_exp_neg (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (w : EuclideanSpace ℝ (Fin d)) :
    logisticNLL X (fun i => (1 + y i) / 2) w.ofLp =
      ∑ i, Real.log (1 + Real.exp (-(y i * inner ℝ w (WithLp.toLp 2 (X i))))) := by
  rw [logisticNLL_eq_logisticNLL,
    MathlibExt.Probability.Statistics.LogisticRegression.logisticNLL_eq_sum_margin_loss]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (X *ᵥ w.ofLp) i = inner ℝ w (WithLp.toLp 2 (X i)) := by
      simpa [Matrix.mulVec, dotProduct_comm] using
        (EuclideanSpace.inner_eq_star_dotProduct w (WithLp.toLp 2 (X i))).symm
    rw [hi]
    congr 4
    ring
  · intro i
    rcases hy i with h | h <;> simp [h]

/-- **Gradient of the empirical logistic loss.** Let $X \in \mathbb{R}^{n \times d}$ be a matrix
with rows $x_1, \dots, x_n \in \mathbb{R}^d$, let $y_1, \dots, y_n \in \{-1, 1\}$ and let
$\mathcal{L}(w) = \sum_i \log(1 + e^{-y_i \langle w, x_i \rangle})$ on $\mathbb{R}^d$, the logistic
negative log-likelihood with the labels $(1 + y_i) / 2$. Then for every $w \in \mathbb{R}^d$,

$$\nabla \mathcal{L}(w) = -\sum_{i=1}^n \frac{y_i x_i}{1 + e^{y_i \langle w, x_i \rangle}}.$$

Source: derived here. -/
theorem gradient_logisticNLL_eq_neg_sum (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (fun w : EuclideanSpace ℝ (Fin d) => logisticNLL X (fun i => (1 + y i) / 2) w.ofLp)
        w =
      -∑ i, (y i / (1 + Real.exp (y i * inner ℝ w (WithLp.toLp 2 (X i))))) •
        WithLp.toLp 2 (X i) := by
  rw [logisticNLL_comp_ofLp,
    MathlibExt.Probability.Statistics.LogisticRegression.gradient_logisticNLL]
  ext j
  simp only [PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply, Function.comp_apply,
    MathlibExt.Probability.Statistics.GLM.glmPredictor_apply, Pi.zero_apply, add_zero]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : (∑ k, X i k * w.ofLp k) = inner ℝ w (WithLp.toLp 2 (X i)) := by
    simpa [dotProduct, dotProduct_comm] using
      (EuclideanSpace.inner_eq_star_dotProduct w (WithLp.toLp 2 (X i))).symm
  rw [hz]
  set z := inner ℝ w (WithLp.toLp 2 (X i))
  rcases hy i with h | h
  · rw [h, Real.sigmoid_def]
    have h1 : 0 < 1 + Real.exp (-z) := by positivity
    have h2 : 0 < 1 + Real.exp z := by positivity
    field_simp
    rw [Real.exp_neg]
    field_simp
    ring
  · rw [h, Real.sigmoid_def]
    have h1 : 0 < 1 + Real.exp (-z) := by positivity
    simp only [neg_mul, one_mul]
    field_simp
    ring

/-- **Curvature of the logistic loss.** Let $\ell(z) = \log(1 + e^{-z})$ on $\mathbb{R}$. For
every $z \in \mathbb{R}$, the derivative $\ell'$ has derivative

$$\ell''(z) = \frac{e^z}{(1 + e^z)^2} \quad \text{at } z, \qquad
\text{and} \qquad 0 < \frac{e^z}{(1 + e^z)^2} \le \frac{1}{4}.$$

Source: derived here. -/
theorem hasDerivAt_deriv_log_one_add_exp_neg (z : ℝ) :
    HasDerivAt (deriv fun z => Real.log (1 + Real.exp (-z)))
        (Real.exp z / (1 + Real.exp z) ^ 2) z ∧
      0 < Real.exp z / (1 + Real.exp z) ^ 2 ∧ Real.exp z / (1 + Real.exp z) ^ 2 ≤ 1 / 4 := by
  have hd : ∀ t, HasDerivAt (fun z => Real.log (1 + Real.exp (-z))) (-(1 + Real.exp t)⁻¹) t := by
    intro t
    have h := (hasDerivAt_log_one_add_exp (-t)).comp t (hasDerivAt_neg t)
    have hv : Real.sigmoid (-t) * -1 = -(1 + Real.exp t)⁻¹ := by
      rw [Real.sigmoid_def, neg_neg]
      ring
    rw [hv] at h
    exact h
  have hderiv : deriv (fun z => Real.log (1 + Real.exp (-z))) = fun t => -(1 + Real.exp t)⁻¹ :=
    funext fun t => (hd t).deriv
  refine ⟨?_, by positivity, ?_⟩
  · rw [hderiv]
    have h2 : (1 + Real.exp z) ≠ 0 := by positivity
    convert (((Real.hasDerivAt_exp z).const_add 1).inv h2).neg using 1
    field_simp
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - Real.exp z), Real.exp_pos z]

/-- **Hessian bounds for the logistic loss.** Let $X \in \mathbb{R}^{n \times d}$ be a matrix with
rows $x_1, \dots, x_n \in \mathbb{R}^d$, let $y_1, \dots, y_n$ be real and let $\mathcal{L}(w) =
\sum_i \left(\log(1 + e^{\langle w, x_i \rangle}) - \frac{1 + y_i}{2} \langle w, x_i \rangle\right)$
on $\mathbb{R}^d$, the logistic negative log-likelihood with the labels $(1 + y_i) / 2$; for $y_i
\in \{-1, 1\}$ it is $\sum_i \log(1 + e^{-y_i \langle w, x_i \rangle})$. Then for all $w, u \in
\mathbb{R}^d$ the Hessian $\nabla^2 \mathcal{L}(w)$, the derivative of $\nabla \mathcal{L}$ at $w$,
satisfies

$$0 \le \langle \nabla^2 \mathcal{L}(w) u, u \rangle
\le \frac{1}{4} \langle X^\top X u, u \rangle,$$

that is, $0 \preceq \nabla^2 \mathcal{L}(w) \preceq \frac{1}{4} X^\top X$.

Source: derived here. -/
theorem inner_fderiv_gradient_logisticNLL_bounds (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (w u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ inner ℝ (fderiv ℝ (gradient fun w : EuclideanSpace ℝ (Fin d) =>
        logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) w u) u ∧
      inner ℝ (fderiv ℝ (gradient fun w : EuclideanSpace ℝ (Fin d) =>
          logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) w u) u ≤
        inner ℝ (toEuclideanLin (Xᵀ * X) u) u / 4 := by
  classical
  set c : Fin n → ℝ := fun i => (1 + y i) / 2
  set e := EuclideanSpace.equiv (Fin d) ℝ with he
  have hg : (gradient fun w : EuclideanSpace ℝ (Fin d) => logisticNLL X c w.ofLp) = fun w =>
      -(e.symm (Xᵀ *ᵥ (c - sigmoid ∘
        MathlibExt.Probability.Statistics.GLM.glmPredictor X 0 (e w)))) := by
    funext v
    rw [show (fun w : EuclideanSpace ℝ (Fin d) => logisticNLL X c w.ofLp) = fun w =>
        MathlibExt.Probability.Statistics.LogisticRegression.logisticNLL X c w.ofLp from rfl,
      MathlibExt.Probability.Statistics.LogisticRegression.gradient_logisticNLL, ← map_neg,
      ← Matrix.mulVec_neg, neg_sub]
    rfl
  have hT : HasFDerivAt (fun w => -(e.symm (Xᵀ *ᵥ (c - sigmoid ∘
      MathlibExt.Probability.Statistics.GLM.glmPredictor X 0 (e w))))) _ w :=
    ((e.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).hasFDerivAt.comp w
      ((MathlibExt.Probability.Statistics.GLM.hasFDerivAt_logisticScore X 0 c (e w)).comp w
        e.hasFDerivAt)).neg
  have hq := MathlibExt.Probability.Statistics.GLM.logisticCumulant.dotProduct_glmHessian_mulVec
    MathlibExt.Probability.Statistics.GLM.unitDispersion X 0 (e w) (e u)
  rw [MathlibExt.Probability.Statistics.GLM.logisticCumulant_glmHessian] at hq
  have hH : inner ℝ (fderiv ℝ (gradient fun w : EuclideanSpace ℝ (Fin d) =>
      logisticNLL X c w.ofLp) w u) u =
      ∑ i, sigmoid ((X *ᵥ w.ofLp) i) * (1 - sigmoid ((X *ᵥ w.ofLp) i)) * (X *ᵥ u.ofLp) i ^ 2 := by
    rw [hg, hT.fderiv]
    simp only [MathlibExt.Probability.Statistics.GLM.glmPredictor_apply, Pi.zero_apply, add_zero,
      neg_mulVec, dotProduct_neg, MathlibExt.Probability.Statistics.GLM.coe_unitDispersion, inv_one,
      MathlibExt.Probability.Statistics.GLM.CanonicalCumulant.glmWeights,
      MathlibExt.Probability.Statistics.GLM.logisticCumulant_variance, one_mul, neg_inj] at hq
    simp only [MathlibExt.Probability.Statistics.GLM.glmPredictor_apply, Pi.zero_apply, add_zero,
      map_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearMap.coe_toContinuousLinearMap', toLin'_apply]
    simp only [he, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply] at hq ⊢
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]
    exact hq
  have hXX : inner ℝ (toEuclideanLin (Xᵀ * X) u) u = ∑ i, (X *ᵥ u.ofLp) i ^ 2 := by
    have h1 : inner ℝ (toEuclideanLin (Xᵀ * X) u) u = u.ofLp ⬝ᵥ ((Xᵀ * X) *ᵥ u.ofLp) := by
      simp [PiLp.inner_apply, Matrix.ofLp_toLpLin, dotProduct, mul_comm]
    rw [h1, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [hH, hXX]
  have hb : ∀ t : ℝ, 0 ≤ sigmoid t * (1 - sigmoid t) ∧ sigmoid t * (1 - sigmoid t) ≤ 1 / 4 :=
    fun t => ⟨(MathlibExt.Probability.Statistics.GLM.sigmoid_mul_one_sub_pos t).le,
      by nlinarith [sq_nonneg (sigmoid t - 1 / 2)]⟩
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hb _).1 (sq_nonneg _), ?_⟩
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [sq_nonneg ((X *ᵥ u.ofLp) i), (hb ((X *ᵥ w.ofLp) i)).2]

/-- **The gradient of the logistic loss is globally Lipschitz.** Let $X \in \mathbb{R}^{n \times d}$
be a matrix with rows $x_1, \dots, x_n \in \mathbb{R}^d$, let $y_1, \dots, y_n$ be real and let
$\mathcal{L}(w) = \sum_i \left(\log(1 + e^{\langle w, x_i \rangle}) - \frac{1 + y_i}{2} \langle w,
x_i \rangle\right)$ on $\mathbb{R}^d$, the logistic negative log-likelihood with the labels $(1 +
y_i) / 2$; for $y_i \in \{-1, 1\}$ it is $\sum_i \log(1 + e^{-y_i \langle w, x_i \rangle})$. Then
$\nabla \mathcal{L}$ is Lipschitz with constant $L = \frac{1}{4} \|X^\top X\|_{\mathrm{op}}$, for
the Euclidean operator norm:

$$\|\nabla \mathcal{L}(w) - \nabla \mathcal{L}(v)\| \le L \|w - v\| \qquad
\text{for all } v, w \in \mathbb{R}^d.$$

This restates main's
`MathlibExt.Probability.Statistics.LogisticRegression.lipschitzWith_gradient_logisticNLL`, whose
constant $\|X\|_{\mathrm{op}}^2 / 4$ equals $\frac{1}{4} \|X^\top X\|_{\mathrm{op}}$.

Source: derived here from that lemma. -/
theorem lipschitzWith_gradient (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    LipschitzWith ⟨‖(toEuclideanLin (Xᵀ * X)).toContinuousLinearMap‖ / 4, by positivity⟩
      (gradient fun w : EuclideanSpace ℝ (Fin d) =>
        logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) := by
  have hX : ‖(toEuclideanLin X).toContinuousLinearMap‖ ^ 2 =
      ‖(toEuclideanLin (Xᵀ * X)).toContinuousLinearMap‖ := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (𝕜 := ℝ) X
    rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [sq]
    exact h.symm
  have hK : (⟨‖(toEuclideanLin (Xᵀ * X)).toContinuousLinearMap‖ / 4, by positivity⟩ : NNReal) =
      ⟨‖(toEuclideanLin X).toContinuousLinearMap‖ ^ 2 / 4, by positivity⟩ := by
    ext
    simp [hX]
  rw [logisticNLL_comp_ofLp, hK]
  exact MathlibExt.Probability.Statistics.LogisticRegression.lipschitzWith_gradient_logisticNLL X _

/-- **Logistic gradient flow.** Let $X \in \mathbb{R}^{n \times d}$ be a matrix with rows
$x_1, \dots, x_n \in \mathbb{R}^d$, let $y_1, \dots, y_n$ be real labels and let
$\mathcal{L}(w) = \sum_i \left(\log(1 + e^{\langle w, x_i \rangle}) - \frac{1 + y_i}{2}
\langle w, x_i \rangle\right)$, the logistic negative log-likelihood with the labels
$(1 + y_i) / 2$; for $y_i \in \{-1, 1\}$ it is the empirical logistic loss
$\sum_i \log(1 + e^{-y_i \langle w, x_i \rangle})$. Given $w_0 \in \mathbb{R}^d$, the logistic
gradient flow is the unique continuously differentiable $w : \mathbb{R} \to \mathbb{R}^d$ with

$$\dot{w}(t) = -\nabla \mathcal{L}(w(t)), \qquad w(0) = w_0,$$

which exists because $\nabla \mathcal{L}$ is globally Lipschitz. Only times $t \ge 0$ are the
gradient flow of the source; the equation also holds for $t < 0$.

Source: introduced here, for the gradient flow of [K. Lyu and J. Li, *Gradient descent maximizes
the margin of homogeneous neural networks* (§3)][lyu2020gradient], which for a continuously
differentiable training loss is there the solution of $w' = -\nabla \mathcal{L}(w)$ on
$[0, \infty)$, here the empirical logistic loss of a linear model with labels in $\{-1, 1\}$;
solutions are global by [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(Corollary 2.6)][teschl2012ode] (not read; unverified). -/
noncomputable def logisticGradientFlow (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) : ℝ → EuclideanSpace ℝ (Fin d) :=
  (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
    (fun _ w => -gradient (fun w : EuclideanSpace ℝ (Fin d) =>
      logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) w)
    0 w₀ _ ((lipschitzWith_gradient X y).neg.continuous.comp continuous_snd)
    fun _ => (lipschitzWith_gradient X y).neg).exists.choose

/-- **The logistic gradient flow starts at the initial vector.** Let $X \in \mathbb{R}^{n \times d}$
be a matrix, let $y_1, \dots, y_n$ be real labels and let $w_0 \in \mathbb{R}^d$. The logistic
gradient flow $w$ of $X$ and $y$ from $w_0$, the solution of $\dot{w}(t) = -\nabla
\mathcal{L}(w(t))$ for the logistic negative log-likelihood $\mathcal{L}$ with the labels $(1 + y_i)
/ 2$, satisfies $w(0) = w_0$.

Source: derived here, for the gradient flow of [K. Lyu and J. Li, *Gradient descent maximizes
the margin of homogeneous neural networks* (§3)][lyu2020gradient]. -/
theorem logisticGradientFlow_zero (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) : logisticGradientFlow X y w₀ 0 = w₀ :=
  (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
    (fun _ w => -gradient (fun w : EuclideanSpace ℝ (Fin d) =>
      logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) w)
    0 w₀ _ ((lipschitzWith_gradient X y).neg.continuous.comp continuous_snd)
    fun _ => (lipschitzWith_gradient X y).neg).exists.choose_spec.1

/-- **The logistic gradient flow solves the gradient flow equation.** Let $X \in \mathbb{R}^{n
\times d}$ be a matrix, let $y_1, \dots, y_n$ be real labels, let $w_0 \in \mathbb{R}^d$ and let
$\mathcal{L}$ be the logistic negative log-likelihood with the labels $(1 + y_i) / 2$, which for
$y_i \in \{-1, 1\}$ is $\sum_i \log(1 + e^{-y_i \langle w, x_i \rangle})$. The logistic gradient
flow $w$ from $w_0$ satisfies $\dot{w}(t) = -\nabla \mathcal{L}(w(t))$ for every real $t$.

Source: derived here, for the gradient flow of [K. Lyu and J. Li, *Gradient descent maximizes
the margin of homogeneous neural networks* (§3)][lyu2020gradient]. -/
theorem hasDerivAt_logisticGradientFlow (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (logisticGradientFlow X y w₀)
      (-gradient (fun w : EuclideanSpace ℝ (Fin d) =>
        logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) (logisticGradientFlow X y w₀ t)) t :=
  (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
    (fun _ w => -gradient (fun w : EuclideanSpace ℝ (Fin d) =>
      logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) w)
    0 w₀ _ ((lipschitzWith_gradient X y).neg.continuous.comp continuous_snd)
    fun _ => (lipschitzWith_gradient X y).neg).exists.choose_spec.2 t

/-- **The logistic gradient flow is continuously differentiable.** Let $X \in \mathbb{R}^{n \times
d}$ be a matrix, let $y_1, \dots, y_n$ be real labels and let $w_0 \in \mathbb{R}^d$. The logistic
gradient flow $w : \mathbb{R} \to \mathbb{R}^d$ from $w_0$ is $C^1$.

Source: derived here, for the gradient flow of [K. Lyu and J. Li, *Gradient descent maximizes
the margin of homogeneous neural networks* (§3)][lyu2020gradient]. -/
theorem contDiff_logisticGradientFlow (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ 1 (logisticGradientFlow X y w₀) := by
  have hd := hasDerivAt_logisticGradientFlow X y w₀
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hd t).differentiableAt, ?_⟩
  rw [show deriv (logisticGradientFlow X y w₀) = fun t => -gradient
      (fun w : EuclideanSpace ℝ (Fin d) => logisticNLL X (fun i => (1 + y i) / 2) w.ofLp)
      (logisticGradientFlow X y w₀ t) from funext fun t => (hd t).deriv]
  exact (lipschitzWith_gradient X y).neg.continuous.comp
    (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt)

/-- **Uniqueness of the logistic gradient flow on $[0, \infty)$.** Let $X \in \mathbb{R}^{n \times
d}$ be a matrix, let $y_1, \dots, y_n$ be real labels, let $w_0 \in \mathbb{R}^d$ and let
$\mathcal{L}$ be the logistic negative log-likelihood with the labels $(1 + y_i) / 2$, which for
$y_i \in \{-1, 1\}$ is $\sum_i \log(1 + e^{-y_i \langle w, x_i \rangle})$. If $v : [0, \infty) \to
\mathbb{R}^d$ satisfies $v(0) = w_0$ and is differentiable on $[0, \infty)$ (from the right at $0$)
with $\dot{v}(t) = -\nabla \mathcal{L}(v(t))$ for every $t \ge 0$, then $v$ agrees on $[0, \infty)$
with the logistic gradient flow from $w_0$.

Source: derived here, for the gradient flow of [K. Lyu and J. Li, *Gradient descent maximizes
the margin of homogeneous neural networks* (§3)][lyu2020gradient]; uniqueness follows from the
global Lipschitz bound as in [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(Theorem 2.5 and Corollary 2.6)][teschl2012ode] (not read; unverified). -/
theorem eq_logisticGradientFlow (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv₀ : v 0 = w₀)
    (hv : ∀ t, 0 ≤ t → HasDerivWithinAt v (-gradient (fun w : EuclideanSpace ℝ (Fin d) =>
      logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) (v t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : v t = logisticGradientFlow X y w₀ t := by
  have hd := hasDerivAt_logisticGradientFlow X y w₀
  refine ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
    (v := fun _ w => -gradient (fun w : EuclideanSpace ℝ (Fin d) =>
      logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) w)
    (fun _ _ => (lipschitzWith_gradient X y).neg.lipschitzOnWith)
    (fun s hs' => (hv s hs'.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs' => (hv s hs'.1).mono (Ici_subset_Ici.2 hs'.1))
    (fun _ _ => mem_univ _)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt)
    (fun _ _ => mem_univ _)
    (hv₀.trans (logisticGradientFlow_zero X y w₀).symm) ⟨ht, le_rfl⟩

/-- **Rescaling the logistic loss rescales time.** Let $X \in \mathbb{R}^{n \times d}$ be a matrix,
let $y_1, \dots, y_n$ be real labels, let $w_0 \in \mathbb{R}^d$, let $\mathcal{L}$ be the logistic
negative log-likelihood with the labels $(1 + y_i) / 2$, let $w$ be the logistic gradient flow from
$w_0$ and let $c > 0$, for example $c = 1 / n$. Then $v(t) = w(c t)$ starts at $w_0$ and solves the
gradient flow equation $\dot{v}(t) = -\nabla (c \mathcal{L})(v(t))$ of $c \mathcal{L}$ for every
real $t$; it traces the same trajectory on $[0, \infty)$, $v([0, \infty)) = w([0, \infty))$; and for
every filter $F$ on $\mathbb{R}^d$ the directions $v(t) / \|v(t)\|$ tend to $F$ as $t \to \infty$
exactly when the directions $w(t) / \|w(t)\|$ do.

Source: derived here, for the gradient flow of [K. Lyu and J. Li, *Gradient descent maximizes
the margin of homogeneous neural networks* (§3)][lyu2020gradient]. -/
theorem logisticGradientFlow_comp_mul (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c) :
    logisticGradientFlow X y w₀ (c * 0) = w₀ ∧
      (∀ t, HasDerivAt (fun t => logisticGradientFlow X y w₀ (c * t))
        (-gradient (fun w : EuclideanSpace ℝ (Fin d) =>
          c * logisticNLL X (fun i => (1 + y i) / 2) w.ofLp)
          (logisticGradientFlow X y w₀ (c * t))) t) ∧
      (fun t => logisticGradientFlow X y w₀ (c * t)) '' Ici 0 =
        logisticGradientFlow X y w₀ '' Ici 0 ∧
      ∀ F : Filter (EuclideanSpace ℝ (Fin d)),
        Tendsto (fun t => ‖logisticGradientFlow X y w₀ (c * t)‖⁻¹ •
            logisticGradientFlow X y w₀ (c * t)) atTop F ↔
          Tendsto (fun t => ‖logisticGradientFlow X y w₀ t‖⁻¹ • logisticGradientFlow X y w₀ t)
            atTop F := by
  have hL : ∀ v : EuclideanSpace ℝ (Fin d), HasGradientAt
      (fun w : EuclideanSpace ℝ (Fin d) => logisticNLL X (fun i => (1 + y i) / 2) w.ofLp)
      (gradient (fun w : EuclideanSpace ℝ (Fin d) =>
        logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) v) v := by
    intro v
    rw [logisticNLL_comp_ofLp]
    exact (MathlibExt.Probability.Statistics.LogisticRegression.hasGradientAt_logisticNLL X
      _ v.ofLp).differentiableAt.hasGradientAt
  have hgrad : ∀ v, gradient (fun w : EuclideanSpace ℝ (Fin d) =>
      c * logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) v =
      c • gradient (fun w : EuclideanSpace ℝ (Fin d) =>
        logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) v := by
    intro v
    refine HasGradientAt.gradient ?_
    have hd := hL v
    rw [hasGradientAt_iff_hasFDerivAt] at hd ⊢
    convert hd.const_mul c using 1
    ext u
    simp
  refine ⟨by simpa using logisticGradientFlow_zero X y w₀, fun t => ?_, ?_, fun F => ?_⟩
  · have h := (hasDerivAt_logisticGradientFlow X y w₀ (c * t)).scomp t
      ((hasDerivAt_id t).const_mul c)
    rw [hgrad]
    convert h using 1
    · rfl
    · rw [mul_one, smul_neg]
  · ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨c * t, mul_nonneg hc.le ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t / c, div_nonneg ht hc.le, by simp only [mul_div_cancel₀ t hc.ne']⟩
  · set g : ℝ → EuclideanSpace ℝ (Fin d) := fun t =>
      ‖logisticGradientFlow X y w₀ t‖⁻¹ • logisticGradientFlow X y w₀ t
    change Tendsto (fun t => g (c * t)) atTop F ↔ Tendsto g atTop F
    constructor
    · intro h
      refine (h.comp (tendsto_id.atTop_div_const hc)).congr fun t => ?_
      simp only [Function.comp_apply, id, mul_div_cancel₀ t hc.ne']
    · intro h
      exact h.comp (tendsto_id.const_mul_atTop hc)

end Cslib.MachineLearning.LogisticGradientFlow
