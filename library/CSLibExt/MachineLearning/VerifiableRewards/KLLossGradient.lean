/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.KLEstimate
public import MathlibExt.Probability.ProbabilityMassFunction.ScoreFunction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# Gradients of the KL estimates used as losses

Let $\theta \mapsto \pi_\theta$ be a family of probability mass functions on a finite set $Y$,
differentiable in a real parameter $\theta$, and let $\pi_{\mathrm{ref}}$ be a reference that
charges every response. With $u_\theta(y) = \pi_{\mathrm{ref}}(y) / \pi_\theta(y)$, three
single-sample estimates of the divergence $\mathrm{KL}(\pi_\theta \,\|\, \pi_{\mathrm{ref}})$ are
in use: $k_1 = -\log u$, $k_2 = (\log u)^2 / 2$ and $k_3 = u - \log u - 1$. When an estimate serves
as a loss, a response $y$ is drawn from $\pi_\theta$ and $k(y)$ is differentiated in $\theta$ with
$y$ held fixed. Averaged over the response, at a parameter where $\pi_\theta$ charges every
response:

* the gradient of $k_1$ vanishes;
* the gradient of $k_2$ is the gradient of $\mathrm{KL}(\pi_\theta \,\|\, \pi_{\mathrm{ref}})$;
* the gradient of $k_3$ is the gradient of the other divergence,
  $\mathrm{KL}(\pi_{\mathrm{ref}} \,\|\, \pi_\theta)$.

So a loss made of $k_3$ follows the gradient of $\mathrm{KL}(\pi_{\mathrm{ref}} \,\|\, \pi_\theta)$,
although its mean is $\mathrm{KL}(\pi_\theta \,\|\, \pi_{\mathrm{ref}})$. Differentiating instead
the mean of $k_1$ or of $k_3$ as a whole, the sampling law included, gives the gradient of
$\mathrm{KL}(\pi_\theta \,\|\, \pi_{\mathrm{ref}})$ in both cases.

## Main statements

* The expected gradients of the three estimates at a fixed response.
* The gradients of the means of the first and the third estimates.

## Implementation notes

The parameter ranges over a real Hilbert space, and a function that is not differentiable at a
point has gradient zero there; the statements therefore assume that each $\pi_\theta(y)$ is
positive at the point and differentiable there, and that the reference charges every response.
The estimates are defined at every response, with $x / 0 = 0$ and $\log 0 = 0$; under these
assumptions the conventions play no role near the point. The divergences are those of the laws of
the probability mass functions, taken as real numbers.

## References

* Y. Tang and R. Munos, *On a Few Pitfalls in KL Divergence Gradient Estimation for RL*, arXiv
  preprint, 2025 (not read; unverified), for the three estimates used as losses.
* [Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and
  D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*
  (preprint, arXiv:2402.03300v3) (not read; unverified)][shao2024deepseekmath], for the third
  estimate as a loss.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal Gradient

variable {Y : Type*}

/-- **The log-ratio estimate of $\mathrm{KL}(\pi \,\|\, \pi_{\mathrm{ref}})$.** Let $Y$ be a set
and $\pi$ and $\pi_{\mathrm{ref}}$ probability mass functions on $Y$. For a response $y$, the
log-ratio estimate is $k_1(y) = -\log u(y)$, where $u(y) = \pi_{\mathrm{ref}}(y) / \pi(y)$, $\log$
is the natural logarithm, and $x / 0 = 0$ and $\log 0 = 0$.

Source: introduced here. Background: Y. Tang and R. Munos, *On a Few Pitfalls in KL Divergence
Gradient Estimation for RL*, arXiv preprint, 2025 (not read; unverified). -/
noncomputable def logRatioEstimate (π πref : PMF Y) (y : Y) : ℝ :=
  -Real.log ((πref y).toReal / (π y).toReal)

/-- **The squared log-ratio estimate of $\mathrm{KL}(\pi \,\|\, \pi_{\mathrm{ref}})$.** Let $Y$ be
a set and $\pi$ and $\pi_{\mathrm{ref}}$ probability mass functions on $Y$. For a response $y$, the
squared log-ratio estimate is $k_2(y) = (\log u(y))^2 / 2$, where
$u(y) = \pi_{\mathrm{ref}}(y) / \pi(y)$, $\log$ is the natural logarithm, and $x / 0 = 0$ and
$\log 0 = 0$.

Source: introduced here. Background: Y. Tang and R. Munos, *On a Few Pitfalls in KL Divergence
Gradient Estimation for RL*, arXiv preprint, 2025 (not read; unverified). -/
noncomputable def sqLogRatioEstimate (π πref : PMF Y) (y : Y) : ℝ :=
  Real.log ((πref y).toReal / (π y).toReal) ^ 2 / 2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- The gradient of `θ' ↦ g (f θ')` for a real function `g` with derivative `g'` at `f θ`.
private theorem hasGradientAt_comp {f : E → ℝ} {θ : E} {g : ℝ → ℝ} {g' : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hg : HasDerivAt g g' (f θ)) :
    HasGradientAt (fun θ' => g (f θ')) (g' • ∇ f θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hg.comp_hasFDerivAt θ hf.hasFDerivAt).congr_fderiv ?_
  rw [map_smulₛₗ, starRingEnd_apply, star_trivial, toDual_gradient]

-- Finite sums of gradients.
private theorem hasGradientAt_sum [Fintype Y] {f : Y → E → ℝ} {f' : Y → E} {θ : E}
    (h : ∀ y, HasGradientAt (f y) (f' y) θ) :
    HasGradientAt (fun θ' => ∑ y, f y θ') (∑ y, f' y) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun y _ => (h y).hasFDerivAt

omit [CompleteSpace E] in
-- Near a point where every probability is positive and differentiable, every probability stays
-- positive.
private theorem eventually_forall_toReal_pos [Finite Y] (π : E → PMF Y) {θ : E}
    (hpos : ∀ y, 0 < π θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (π θ' y).toReal) θ) :
    ∀ᶠ θ' in 𝓝 θ, ∀ y, 0 < (π θ' y).toReal :=
  eventually_all.2 fun y => continuousAt_const.eventually_lt (hdiff y).continuousAt
    (ENNReal.toReal_pos (hpos y).ne' ((π θ).apply_ne_top y))

-- The derivative of `s ↦ log (q / s)`.
private theorem hasDerivAt_log_div {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    HasDerivAt (fun s => Real.log (q / s)) (-t⁻¹) t := by
  refine (((hasDerivAt_const (x := t) (c := q)).div (hasDerivAt_id' (x := t)) ht.ne').log
    (div_pos hq ht).ne').congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

-- The derivative of `s ↦ -log (q / s)`, the first estimate as a function of `π(y)`.
private theorem hasDerivAt_neg_log_div {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    HasDerivAt (fun s => -Real.log (q / s)) t⁻¹ t :=
  (hasDerivAt_log_div hq ht).neg.congr_deriv (neg_neg _)

-- The derivative of `s ↦ (log (q / s))² / 2`, the second estimate as a function of `π(y)`.
private theorem hasDerivAt_sq_log_div {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    HasDerivAt (fun s => Real.log (q / s) ^ 2 / 2) (-(Real.log (q / t) * t⁻¹)) t := by
  refine (((hasDerivAt_log_div hq ht).pow 2).div_const 2).congr_deriv ?_
  norm_num
  ring

-- The derivative of `s ↦ q / s - log (q / s) - 1`, the third estimate as a function of `π(y)`.
private theorem hasDerivAt_div_sub_log_div {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    HasDerivAt (fun s => q / s - Real.log (q / s) - 1) (t⁻¹ - q / t ^ 2) t := by
  refine ((((hasDerivAt_const (x := t) (c := q)).div (hasDerivAt_id' (x := t)) ht.ne').sub
    (hasDerivAt_log_div hq ht)).sub_const 1).congr_deriv ?_
  field_simp
  ring

-- The derivative of `s ↦ s log (s / q)`.
private theorem hasDerivAt_mul_log_div {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    HasDerivAt (fun s => s * Real.log (s / q)) (Real.log (t / q) + 1) t := by
  refine ((hasDerivAt_id' (x := t)).mul
    (((hasDerivAt_id' (x := t)).div_const q).log (div_pos ht hq).ne')).congr_deriv ?_
  field_simp

variable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Expected gradients of the KL estimates used as losses.** Let $Y$ be a finite set with a
σ-algebra in which every singleton is measurable, $E$ a real Hilbert space,
$\theta \mapsto \pi_\theta$ a family of probability mass functions on $Y$ indexed by $E$, and
$\pi_{\mathrm{ref}}$ a probability mass function on $Y$ that charges every response. Let
$\theta \in E$ be a point where, for every response $y$, $\pi_\theta(y) > 0$ and
$\theta' \mapsto \pi_{\theta'}(y)$ is differentiable. For a response $y$, let
$u_\theta(y) = \pi_{\mathrm{ref}}(y) / \pi_\theta(y)$ and let $k_1 = -\log u$,
$k_2 = (\log u)^2 / 2$ and $k_3 = u - \log u - 1$ be the three estimates of the divergence, with
the natural logarithm and the conventions $x / 0 = 0$ and $\log 0 = 0$; let $\mathrm{KL}$ denote
the Kullback–Leibler divergence of the laws, taken as a real number. Differentiating each estimate
in $\theta$ at a fixed response and averaging over the response under $\pi_\theta$ gives

$$\sum_{y \in Y} \pi_\theta(y)\, \nabla_\theta k_1(y) = 0, \qquad
  \sum_{y \in Y} \pi_\theta(y)\, \nabla_\theta k_2(y) =
    \nabla_\theta \mathrm{KL}(\pi_\theta \,\|\, \pi_{\mathrm{ref}}),$$

$$\sum_{y \in Y} \pi_\theta(y)\, \nabla_\theta k_3(y) =
  \nabla_\theta \mathrm{KL}(\pi_{\mathrm{ref}} \,\|\, \pi_\theta).$$

Source: derived here. Background: Y. Tang and R. Munos, *On a Few Pitfalls in KL Divergence
Gradient Estimation for RL*, arXiv preprint, 2025 (not read; unverified). -/
theorem sum_smul_gradient_klEstimates (π : E → PMF Y) (πref : PMF Y) {θ : E}
    (hpos : ∀ y, 0 < π θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (π θ' y).toReal) θ)
    (href : ∀ y, πref y ≠ 0) :
    ∑ y, (π θ y).toReal • ∇ (fun θ' => logRatioEstimate (π θ') πref y) θ = 0 ∧
      ∑ y, (π θ y).toReal • ∇ (fun θ' => sqLogRatioEstimate (π θ') πref y) θ =
        ∇ (fun θ' => (klDiv (π θ').toMeasure πref.toMeasure).toReal) θ ∧
      ∑ y, (π θ y).toReal • ∇ (fun θ' => klEstimate (π θ') πref y) θ =
        ∇ (fun θ' => (klDiv πref.toMeasure (π θ').toMeasure).toReal) θ := by
  have hp : ∀ y, 0 < (π θ y).toReal := fun y =>
    ENNReal.toReal_pos (hpos y).ne' ((π θ).apply_ne_top y)
  have hq : ∀ y, 0 < (πref y).toReal := fun y => ENNReal.toReal_pos (href y) (πref.apply_ne_top y)
  -- The score `∇ log π_θ(y)` is `π_θ(y)⁻¹ ∇ π_θ(y)`, and it has mean zero: `∑ ∇ π_θ(y) = 0`.
  have hscore : ∀ y, ∇ (fun θ' => Real.log (π θ' y).toReal) θ =
      ((π θ y).toReal)⁻¹ • ∇ (fun θ' => (π θ' y).toReal) θ := fun y =>
    (hasGradientAt_comp (hdiff y) (Real.hasDerivAt_log (hp y).ne')).gradient
  have hsum : ∑ y, ∇ (fun θ' => (π θ' y).toReal) θ = 0 := by
    rw [← PMF.sum_toReal_smul_gradient_log_eq_zero π hpos hdiff]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hscore, smul_smul, mul_inv_cancel₀ (hp y).ne', one_smul]
  refine ⟨?_, ?_, ?_⟩
  · -- `∇ k₁ = π_θ⁻¹ ∇ π_θ`.
    have hk1 : ∀ y, ∇ (fun θ' => logRatioEstimate (π θ') πref y) θ =
        ((π θ y).toReal)⁻¹ • ∇ (fun θ' => (π θ' y).toReal) θ := by
      intro y
      exact (hasGradientAt_comp (hdiff y) (hasDerivAt_neg_log_div (hq y) (hp y))).gradient
    rw [← hsum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hk1, smul_smul, mul_inv_cancel₀ (hp y).ne', one_smul]
  · -- `∇ k₂ = -log u · π_θ⁻¹ ∇ π_θ`, and `KL(π_θ ‖ π_ref) = ∑ π_θ log (π_θ / π_ref)`.
    have hk2 : ∀ y, ∇ (fun θ' => sqLogRatioEstimate (π θ') πref y) θ =
        (-(Real.log ((πref y).toReal / (π θ y).toReal) * ((π θ y).toReal)⁻¹)) •
          ∇ (fun θ' => (π θ' y).toReal) θ := by
      intro y
      exact (hasGradientAt_comp (hdiff y) (hasDerivAt_sq_log_div (hq y) (hp y))).gradient
    have hKL : (fun θ' => (klDiv (π θ').toMeasure πref.toMeasure).toReal) =
        fun θ' => ∑ y, (π θ' y).toReal * Real.log ((π θ' y).toReal / (πref y).toReal) := by
      funext θ'
      exact toReal_klDiv_toMeasure fun y h => absurd h (href y)
    have hF := hasGradientAt_sum fun y =>
      hasGradientAt_comp (hdiff y) (hasDerivAt_mul_log_div (hq y) (hp y))
    rw [hKL, hF.gradient]
    simp_rw [hk2, smul_smul, add_smul, one_smul, Finset.sum_add_distrib, hsum, add_zero]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    have hpy := (hp y).ne'
    rw [Real.log_div (hq y).ne' hpy, Real.log_div hpy (hq y).ne']
    field_simp
    ring
  · -- `∇ k₃ = (π_θ⁻¹ - π_ref / π_θ²) ∇ π_θ`, and near `θ`,
    -- `KL(π_ref ‖ π_θ) = ∑ π_ref log (π_ref / π_θ)`.
    have hk3 : ∀ y, ∇ (fun θ' => klEstimate (π θ') πref y) θ =
        (((π θ y).toReal)⁻¹ - (πref y).toReal / (π θ y).toReal ^ 2) •
          ∇ (fun θ' => (π θ' y).toReal) θ := by
      intro y
      exact (hasGradientAt_comp (hdiff y) (hasDerivAt_div_sub_log_div (hq y) (hp y))).gradient
    have hfwd : (fun θ' => (klDiv πref.toMeasure (π θ').toMeasure).toReal) =ᶠ[𝓝 θ]
        fun θ' => ∑ y, (πref y).toReal * Real.log ((πref y).toReal / (π θ' y).toReal) := by
      filter_upwards [eventually_forall_toReal_pos π hpos hdiff] with θ' hθ'
      exact toReal_klDiv_toMeasure fun y h =>
        absurd h (ENNReal.toReal_pos_iff.mp (hθ' y)).1.ne'
    have hG := hasGradientAt_sum fun y =>
      hasGradientAt_comp (hdiff y) ((hasDerivAt_log_div (hq y) (hp y)).const_mul (πref y).toReal)
    rw [(hG.congr_of_eventuallyEq hfwd).gradient]
    have hc : ∀ y, (π θ y).toReal *
        (((π θ y).toReal)⁻¹ - (πref y).toReal / (π θ y).toReal ^ 2) =
          1 + (πref y).toReal * -((π θ y).toReal)⁻¹ := fun y => by
      have hpy := (hp y).ne'
      field_simp
      ring
    simp_rw [hk3, smul_smul, hc, add_smul, one_smul, Finset.sum_add_distrib, hsum, zero_add]

/-- **Gradients of the means of the KL estimates.** Let $Y$ be a finite set with a σ-algebra in
which every singleton is measurable, $E$ a real Hilbert space, $\theta \mapsto \pi_\theta$ a family
of probability mass functions on $Y$ indexed by $E$, and $\pi_{\mathrm{ref}}$ a probability mass
function on $Y$ that charges every response. Let $\theta \in E$ be a point where, for every
response $y$, $\pi_\theta(y) > 0$ and $\theta' \mapsto \pi_{\theta'}(y)$ is differentiable. For a
response $y$, let $u_\theta(y) = \pi_{\mathrm{ref}}(y) / \pi_\theta(y)$ and let $k_1 = -\log u$
and $k_3 = u - \log u - 1$, with the natural logarithm and the conventions $x / 0 = 0$ and
$\log 0 = 0$; let $\mathrm{KL}$ denote the Kullback–Leibler divergence of the laws, taken as a real
number. Differentiating the mean under $\pi_\theta$ of either estimate as a whole, the sampling law
included, gives

$$\nabla_\theta \sum_{y \in Y} \pi_\theta(y)\, k_1(y) =
  \nabla_\theta \sum_{y \in Y} \pi_\theta(y)\, k_3(y) =
    \nabla_\theta \mathrm{KL}(\pi_\theta \,\|\, \pi_{\mathrm{ref}}).$$

Source: derived here. Background: Y. Tang and R. Munos, *On a Few Pitfalls in KL Divergence
Gradient Estimation for RL*, arXiv preprint, 2025 (not read; unverified). -/
theorem gradient_sum_mul_klEstimates (π : E → PMF Y) (πref : PMF Y) {θ : E}
    (hpos : ∀ y, 0 < π θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (π θ' y).toReal) θ)
    (href : ∀ y, πref y ≠ 0) :
    ∇ (fun θ' => ∑ y, (π θ' y).toReal * logRatioEstimate (π θ') πref y) θ =
        ∇ (fun θ' => (klDiv (π θ').toMeasure πref.toMeasure).toReal) θ ∧
      ∇ (fun θ' => ∑ y, (π θ' y).toReal * klEstimate (π θ') πref y) θ =
        ∇ (fun θ' => (klDiv (π θ').toMeasure πref.toMeasure).toReal) θ := by
  have h : ∀ θ' y, πref y = 0 → π θ' y = 0 := fun θ' y hy => absurd hy (href y)
  refine ⟨congrArg (fun f => ∇ f θ) (funext fun θ' =>
    sum_mul_neg_log_div_eq_toReal_klDiv (h θ')), ?_⟩
  refine Filter.EventuallyEq.gradient_eq ?_
  filter_upwards [eventually_forall_toReal_pos π hpos hdiff] with θ' hθ'
  have hempty : {y | π θ' y = 0} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy =>
    (ENNReal.toReal_pos_iff.mp (hθ' y)).1.ne' hy
  rw [sum_mul_klEstimate (h θ'), hempty, measure_empty, ENNReal.toReal_zero, sub_zero]

end Cslib.MachineLearning.VerifiableRewards
