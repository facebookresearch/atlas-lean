/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import MathlibExt.Probability.ProbabilityMassFunction.ScoreFunction
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# The policy gradient of the KL-regularized objective

Fix a prompt $x$ and a reference distribution $\pi_{\mathrm{ref}}(\cdot \mid x)$ on a finite set
$Y$ of responses with $\pi_{\mathrm{ref}}(y \mid x) > 0$ for every response $y$. A distribution
$\delta$ on $Y$ then has the KL-regularized objective
$\sum_y \delta(y)\, r(x, y) - \beta \sum_y \delta(y) \log(\delta(y)/\pi_{\mathrm{ref}}(y \mid x))$,
the expected reward minus $\beta$ times the Kullback–Leibler divergence from the reference
distribution, as a real number. For a family $\theta \mapsto p_\theta$ of distributions, at a
parameter where every $p_\theta(y)$ is positive and differentiable, the gradient of the objective
is the expectation of the regularized reward
$r(x, y) - \beta \log(p_\theta(y)/\pi_{\mathrm{ref}}(y \mid x))$ times the score
$\nabla_\theta \log p_\theta(y)$: differentiating the logarithm adds $-\beta$ times the expected
score, which is zero. Without the positivity of the reference, the real sum above is no longer
that divergence, and for $\beta \ne 0$ the formula fails in general.

## Main results

* With $\pi_{\mathrm{ref}}(y \mid x) > 0$ for every $y$, at a parameter where every $p_\theta(y)$ is
  positive and differentiable, the gradient of the objective is the expected regularized reward
  times the score, and any constant can be subtracted from the regularized reward in that formula.
* With $\pi_{\mathrm{ref}}(y \mid x) > 0$ for every $y$ and $\beta \ne 0$, the gradient is zero at a
  parameter where every $p_{\theta'}(y)$ is differentiable and $p_\theta$ is the tilted
  distribution $\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\beta} / Z(x)$.
-/

@[expose] public section

namespace Cslib.MachineLearning.KLRegularizedReward

open Finset InnerProductSpace MeasureTheory InformationTheory
open scoped Gradient

variable {X Y E : Type*} [Fintype Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

-- The objective at a prompt `x` of a response distribution `δ` as a real number:
-- `∑ y, δ(y) r(x, y) - β ∑ y, δ(y) log (δ(y) / π_ref(y | x))`.
@[nolint docBlame]
noncomputable def realPromptObjective (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    (δ : PMF Y) : ℝ :=
  ∑ y, (δ y).toReal * r (x, y) -
    β * ∑ y, (δ y).toReal * Real.log ((δ y).toReal / (πref x y).toReal)

omit [Fintype Y] in
-- When the reference charges every response, `promptObjective` is this real number.
theorem promptObjective_eq_coe_realPromptObjective [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    (href : ∀ y, πref x y ≠ 0) (δ : PMF Y) :
    promptObjective r πref β x δ = (realPromptObjective r πref β x δ : EReal) :=
  promptObjective_eq_coe r πref β x
    (toMeasure_absolutelyContinuous fun y hy => absurd hy (href y))

omit [Fintype Y] in
-- The derivative of a positive coordinate `θ ↦ p_θ(y)`, written with the score.
private theorem hasFDerivAt_toReal (p : E → PMF Y) {θ : E} (y : Y) (hpos : 0 < p θ y)
    (hdiff : DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    HasFDerivAt (fun θ' => (p θ' y).toReal)
      ((p θ y).toReal • toDual ℝ E (∇ (fun θ' => Real.log (p θ' y).toReal) θ)) θ := by
  have hp : (p θ y).toReal ≠ 0 :=
    (ENNReal.toReal_pos hpos.ne' ((p θ).apply_ne_top y)).ne'
  have hlog := (hdiff.hasFDerivAt.log hp).fderiv
  convert hdiff.hasFDerivAt using 1
  simp only [gradient, LinearIsometryEquiv.apply_symm_apply, hlog, smul_smul,
    mul_inv_cancel₀ hp, one_smul]

/-- **Policy gradient of the KL-regularized objective.** Let $Y$ be a finite set of responses, $x$
a prompt, $\pi_{\mathrm{ref}}(\cdot \mid x)$ a probability mass function on $Y$ with
$\pi_{\mathrm{ref}}(y \mid x) > 0$ for every $y$, $r(x, \cdot)$ a real reward on $Y$, $\beta$ a real
number, $E$ a real Hilbert space and $\theta \mapsto p_\theta$ a family of probability mass
functions on $Y$ indexed by $E$. Let

$$J(\theta) = \sum_{y \in Y} p_\theta(y)\, r(x, y)
  - \beta \sum_{y \in Y} p_\theta(y) \log \frac{p_\theta(y)}{\pi_{\mathrm{ref}}(y \mid x)},$$

where $\log$ is the natural logarithm. At a point $\theta \in E$ where $p_\theta(y) > 0$ and
$\theta' \mapsto p_{\theta'}(y)$ is differentiable for every $y \in Y$, the function $J$ is
differentiable with gradient

$$\nabla J(\theta) = \sum_{y \in Y} p_\theta(y) \Bigl(r(x, y)
  - \beta \log \frac{p_\theta(y)}{\pi_{\mathrm{ref}}(y \mid x)}\Bigr)
  \nabla_\theta \log p_\theta(y).$$

Source: derived here. -/
theorem hasGradientAt_realPromptObjective (p : E → PMF Y) (r : X × Y → ℝ) (πref : X → PMF Y)
    (β : ℝ) (x : X) (href : ∀ y, πref x y ≠ 0) {θ : E} (hpos : ∀ y, 0 < p θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    HasGradientAt (fun θ' => realPromptObjective r πref β x (p θ'))
      (∑ y, ((p θ y).toReal * (r (x, y) -
        β * Real.log ((p θ y).toReal / (πref x y).toReal))) •
          ∇ (fun θ' => Real.log (p θ' y).toReal) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set A : Y → ℝ := fun y => (p θ y).toReal with hA
  set q : Y → ℝ := fun y => (πref x y).toReal with hq
  set s : Y → E := fun y => ∇ (fun θ' => Real.log (p θ' y).toReal) θ with hs
  have hApos : ∀ y, 0 < A y := fun y => ENNReal.toReal_pos (hpos y).ne' ((p θ).apply_ne_top y)
  have hqpos : ∀ y, 0 < q y := fun y => ENNReal.toReal_pos (href y) ((πref x).apply_ne_top y)
  -- each term of the objective
  have hterm : ∀ y ∈ (univ : Finset Y), HasFDerivAt
      (fun θ' => (p θ' y).toReal * r (x, y) -
        β * ((p θ' y).toReal * Real.log ((p θ' y).toReal / q y)))
      ((A y * (r (x, y) - β * Real.log (A y / q y))) • toDual ℝ E (s y) -
        (β * A y) • toDual ℝ E (s y)) θ := by
    intro y _
    have ha := hasFDerivAt_toReal p y (hpos y) (hdiff y)
    have hdiv : HasFDerivAt (fun θ' => (p θ' y).toReal / q y)
        ((q y)⁻¹ • (A y • toDual ℝ E (s y))) θ := by
      have := ha.mul_const (q y)⁻¹
      simpa only [div_eq_mul_inv] using this
    have hlog := hdiv.log (div_pos (hApos y) (hqpos y)).ne'
    have hprod := ha.mul hlog
    have h := (ha.mul_const (r (x, y))).sub (hprod.const_mul β)
    refine h.congr_fderiv ?_
    have hA0 := (hApos y).ne'
    have hq0 := (hqpos y).ne'
    ext v
    simp only [hA, hs, FunLike.coe_sub, FunLike.coe_smul,
      FunLike.coe_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    simp only [hA] at hA0
    field_simp
    ring
  have hsum := HasFDerivAt.fun_sum hterm
  have hfun : (fun θ' => realPromptObjective r πref β x (p θ')) = fun θ' =>
      ∑ y, ((p θ' y).toReal * r (x, y) -
        β * ((p θ' y).toReal * Real.log ((p θ' y).toReal / q y))) := by
    funext θ'
    simp only [realPromptObjective, hq, sum_sub_distrib, mul_sum]
  rw [hfun]
  refine hsum.congr_fderiv ?_
  -- the expected score vanishes
  have hmean : ∑ y, A y • toDual ℝ E (s y) = 0 := by
    have h0 : ∑ y, A y • s y = 0 := PMF.sum_toReal_smul_gradient_log_eq_zero p hpos hdiff
    calc ∑ y, A y • toDual ℝ E (s y) = toDual ℝ E (∑ y, A y • s y) := by
          rw [map_sum]
          exact sum_congr rfl fun y _ => by rw [map_smulₛₗ, starRingEnd_apply, star_trivial]
      _ = 0 := by rw [h0, map_zero]
  rw [sum_sub_distrib]
  have hsmul : ∑ y, (β * A y) • toDual ℝ E (s y) = β • ∑ y, A y • toDual ℝ E (s y) := by
    rw [smul_sum]
    exact sum_congr rfl fun y _ => by rw [smul_smul]
  rw [hsmul, hmean, smul_zero, sub_zero, map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_smulₛₗ, starRingEnd_apply, star_trivial]

-- A constant baseline: under the hypotheses of `hasGradientAt_realPromptObjective`, any real `b`
-- can be subtracted from the regularized reward in the gradient formula.
theorem hasGradientAt_realPromptObjective_baseline (p : E → PMF Y) (r : X × Y → ℝ)
    (πref : X → PMF Y) (β b : ℝ) (x : X) (href : ∀ y, πref x y ≠ 0) {θ : E}
    (hpos : ∀ y, 0 < p θ y) (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    HasGradientAt (fun θ' => realPromptObjective r πref β x (p θ'))
      (∑ y, ((p θ y).toReal * (r (x, y) -
        β * Real.log ((p θ y).toReal / (πref x y).toReal) - b)) •
          ∇ (fun θ' => Real.log (p θ' y).toReal) θ) θ := by
  convert hasGradientAt_realPromptObjective p r πref β x href hpos hdiff using 1
  have hmean := PMF.sum_toReal_smul_gradient_log_eq_zero p hpos hdiff
  have h : ∀ y, ((p θ y).toReal * (r (x, y) -
      β * Real.log ((p θ y).toReal / (πref x y).toReal) - b)) •
        ∇ (fun θ' => Real.log (p θ' y).toReal) θ =
      ((p θ y).toReal * (r (x, y) - β * Real.log ((p θ y).toReal / (πref x y).toReal))) •
        ∇ (fun θ' => Real.log (p θ' y).toReal) θ -
      b • ((p θ y).toReal • ∇ (fun θ' => Real.log (p θ' y).toReal) θ) := fun y => by
    rw [smul_smul, ← sub_smul]
    ring_nf
  rw [sum_congr rfl fun y _ => h y, sum_sub_distrib, ← smul_sum, hmean, smul_zero, sub_zero]

/-- **The KL-regularized policy gradient vanishes at the tilted distribution.** Let $Y$ be a
finite set of responses, $x$ a prompt, $\pi_{\mathrm{ref}}(\cdot \mid x)$ a probability mass
function on $Y$ with $\pi_{\mathrm{ref}}(y \mid x) > 0$ for every $y$, $r(x, \cdot)$ a real reward
on $Y$, $\beta \ne 0$ a real number, $E$ a real Hilbert space and $\theta \mapsto p_\theta$ a family
of probability mass functions on $Y$ indexed by $E$. Let

$$J(\theta) = \sum_{y \in Y} p_\theta(y)\, r(x, y)
  - \beta \sum_{y \in Y} p_\theta(y) \log \frac{p_\theta(y)}{\pi_{\mathrm{ref}}(y \mid x)},$$

where $\log$ is the natural logarithm. Let $\theta \in E$ be a point where
$\theta' \mapsto p_{\theta'}(y)$ is differentiable for every $y \in Y$ and where $p_\theta$ is the
tilted distribution

$$p_\theta(y) = \frac{\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\beta}}
  {\sum_{y' \in Y} \pi_{\mathrm{ref}}(y' \mid x)\, e^{r(x, y')/\beta}}.$$

Then $J$ is differentiable at $\theta$ with gradient $0$. Nothing is assumed about $p_{\theta'}$ for
$\theta' \ne \theta$ beyond the differentiability.

Source: derived here. -/
theorem hasGradientAt_realPromptObjective_of_eq_optimalPolicy (p : E → PMF Y) (r : X × Y → ℝ)
    (πref : X → PMF Y) {β : ℝ} (hβ : β ≠ 0) (x : X) (href : ∀ y, πref x y ≠ 0) {θ : E}
    (hopt : p θ = optimalPolicy r πref β x)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    HasGradientAt (fun θ' => realPromptObjective r πref β x (p θ')) 0 θ := by
  have hpos : ∀ y, 0 < p θ y := fun y => by
    rw [hopt, pos_iff_ne_zero, Ne, optimalPolicy_eq_zero_iff]
    exact href y
  have hZ := partitionFunction_pos r πref β x
  -- the regularized reward is the constant `β log Z(x)`
  have hconst : ∀ y, r (x, y) - β * Real.log ((p θ y).toReal / (πref x y).toReal) =
      β * Real.log (partitionFunction r πref β x) := fun y => by
    have hp : 0 < (πref x y).toReal :=
      ENNReal.toReal_pos (href y) ((πref x).apply_ne_top y)
    have he := Real.exp_pos (r (x, y) / β)
    have hratio : (p θ y).toReal / (πref x y).toReal =
        Real.exp (r (x, y) / β) / partitionFunction r πref β x := by
      rw [hopt, optimalPolicy_toReal]
      field_simp
    rw [hratio, Real.log_div he.ne' hZ.ne', Real.log_exp]
    field_simp
    ring
  have h := hasGradientAt_realPromptObjective p r πref β x href hpos hdiff
  simp only [hconst] at h
  have hmean := PMF.sum_toReal_smul_gradient_log_eq_zero p hpos hdiff
  have hzero : ∑ y, ((p θ y).toReal * (β * Real.log (partitionFunction r πref β x))) •
      ∇ (fun θ' => Real.log (p θ' y).toReal) θ = 0 := by
    have hs : ∀ y, ((p θ y).toReal * (β * Real.log (partitionFunction r πref β x))) •
        ∇ (fun θ' => Real.log (p θ' y).toReal) θ =
        (β * Real.log (partitionFunction r πref β x)) •
          ((p θ y).toReal • ∇ (fun θ' => Real.log (p θ' y).toReal) θ) := fun y => by
      rw [smul_smul, mul_comm]
    rw [sum_congr rfl fun y _ => hs y, ← smul_sum, hmean, smul_zero]
  rwa [hzero] at h

end Cslib.MachineLearning.KLRegularizedReward
