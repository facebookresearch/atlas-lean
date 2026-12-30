/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GroupRelativeAdvantage
public import MathlibExt.Probability.ProbabilityMassFunction.ScoreFunction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Normalization biases of group relative policy optimization

Group relative policy optimization (GRPO) weights the score
$\nabla_\theta \log \pi_\theta(y \mid x)$ of a response $y$ to a prompt $x$ by its advantage: the
reward minus the mean reward of the prompt, divided by the standard deviation
$\sigma_\varepsilon(x) = \sqrt{\mathrm{Var} + \varepsilon}$ of the rewards of the prompt. In
expectation under the policy, this direction is the gradient of the expected reward $J_x(\theta)$
of the prompt divided by $\sigma_\varepsilon(x)$, so the normalization reweights prompts by
$1 / \sigma_\varepsilon(x)$. For rewards in $\{0, 1\}$ with
success probability $p$, the direction is the gradient of
$\arcsin\bigl((2p - 1)/\sqrt{1 + 4\varepsilon}\bigr)$ rather than of $p$. Dividing the term of each
response by its length $|y|$ makes the direction the gradient of $\mathbb{E}[(r - b)/|y|]$ rather
than of the expected reward. These statements are derived here; the reference below is a background
credit for the normalizations themselves.

## Main definitions

* The population GRPO direction, with the population advantage of main's group-relative advantage
  module.

## Main statements

* The population GRPO direction is $\nabla_\theta J_x / \sigma_\varepsilon(x)$.
* For binary rewards it is the gradient of $\arcsin((2p - 1)/\sqrt{1 + 4\varepsilon})$, for one
  prompt and averaged over prompts.
* The length-normalized direction is the gradient of $\mathbb{E}[r/|y|] - b\,\mathbb{E}[1/|y|]$.

## Conventions

The policy is a family of probability mass functions on a finite type of responses, indexed by a
real Hilbert space of parameters. The gradient is Mathlib's, $\log$ is the natural logarithm, a
quotient by $0$ is $0$ and $\sqrt{t} = 0$ for $t < 0$.

## References

* [Z. Liu, C. Chen, W. Li, P. Qi, T. Pang, C. Du, W. S. Lee and M. Lin, *Understanding R1-Zero-Like
  Training: A Critical Perspective*][liu2025understanding] (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.GroupNormalizationBias

open Finset InnerProductSpace MeasureTheory ProbabilityTheory GroupRelativeAdvantage
open MathlibExt.Probability.FiniteProbability
  (sum_toReal_eq_one integral_toMeasure_eq_expectation variance_toMeasure_eq)
open scoped Gradient

variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype Y]

section Measurable

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-! ### The standard-deviation normalization -/

/-- **Population GRPO direction.** Let $x$ be a prompt, $Y$ a finite type of responses, $E$ a real
Hilbert space and $\theta \mapsto \pi_\theta(\cdot \mid x)$ a family of probability mass functions
on $Y$ indexed by $E$, let $r(x, \cdot) : Y \to \mathbb{R}$ be a reward and $\varepsilon$ a real
number. With the expected reward $J_x(\theta) = \sum_{y} \pi_\theta(y \mid x)\, r(x, y)$, the
variance $\mathrm{Var}_x(\theta) = \sum_y \pi_\theta(y \mid x) (r(x, y) - J_x(\theta))^2$ of the
reward and $\sigma_\varepsilon(x, \theta) = \sqrt{\mathrm{Var}_x(\theta) + \varepsilon}$, the
population advantage of a response $y$ is
$A_\theta(x, y) = (r(x, y) - J_x(\theta)) / \sigma_\varepsilon(x, \theta)$, and the population
GRPO direction at $\theta$ is

$$d_\varepsilon(x, \theta) = \sum_{y \in Y} \pi_\theta(y \mid x)\, A_\theta(x, y)\,
  \nabla_\theta \log \pi_\theta(y \mid x),$$

the expectation, under the policy, of the advantage times the score. Here $\nabla$ is the gradient,
taken to be $0$ at a point where the function is not differentiable, $\log$ is the natural
logarithm, with $\log 0 = 0$, $\sqrt{t} = 0$ for $t < 0$, and a quotient by $0$ is $0$. The
definition is stated here.

Source: Background for the standard-deviation normalization of GRPO: [Z. Liu, C. Chen, W. Li, P. Qi,
T. Pang, C. Du, W. S. Lee and M. Lin, *Understanding R1-Zero-Like Training: A Critical
Perspective*][liu2025understanding] (not read; unverified). -/
noncomputable def stdNormalizedDirection (p : E → X → PMF Y) (r : X → Y → ℝ) (ε : ℝ) (x : X)
    (θ : E) : E :=
  ∑ y, ((p θ x y).toReal * populationAdvantage (fun x => (p θ x).toMeasure) r ε x y) •
    ∇ (fun θ' => Real.log (p θ' x y).toReal) θ

/-- **The population GRPO direction is the policy gradient divided by the reward standard
deviation.** Let $x$ be a prompt, $Y$ a finite type of responses, $E$ a real Hilbert space and
$\theta \mapsto \pi_\theta(\cdot \mid x)$ a family of probability mass functions on $Y$ indexed by
$E$, let $r(x, \cdot) : Y \to \mathbb{R}$ be a reward and $\varepsilon$ a real number, and let
$\theta$ be a parameter at which $\pi_\theta(y \mid x) > 0$ and
$\theta' \mapsto \pi_{\theta'}(y \mid x)$ is differentiable for every $y \in Y$. With
$J_x(\theta) = \sum_y \pi_\theta(y \mid x)\, r(x, y)$ and
$\sigma_\varepsilon(x, \theta) = \sqrt{\sum_y \pi_\theta(y \mid x) (r(x, y) - J_x(\theta))^2 +
\varepsilon}$,

$$\sum_{y \in Y} \pi_\theta(y \mid x)\, \frac{r(x, y) - J_x(\theta)}{\sigma_\varepsilon(x, \theta)}
  \, \nabla_\theta \log \pi_\theta(y \mid x) = \frac{1}{\sigma_\varepsilon(x, \theta)}\,
  \nabla_\theta J_x(\theta),$$

the policy gradient of the prompt scaled by $1/\sigma_\varepsilon(x, \theta)$. Here $\log$ is the
natural logarithm, $\sqrt{t} = 0$ for $t < 0$ and a quotient by $0$ is $0$; the identity holds for
every real $\varepsilon$, both sides being $0$ when $\sigma_\varepsilon(x, \theta) = 0$. The
identity is derived here from the definitions and the score identities.

Source: Background for the standard-deviation normalization of GRPO: [Z. Liu, C. Chen, W. Li,
P. Qi, T. Pang, C. Du, W. S. Lee and M. Lin, *Understanding R1-Zero-Like Training: A Critical
Perspective*][liu2025understanding] (not read; unverified). -/
theorem stdNormalizedDirection_eq (p : E → X → PMF Y) (r : X → Y → ℝ) (ε : ℝ) (x : X) {θ : E}
    (hpos : ∀ y, 0 < p θ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ) :
    stdNormalizedDirection p r ε x θ =
      (normalizer (fun x => (p θ x).toMeasure) r ε x)⁻¹ •
        ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ := by
  have hscore := PMF.sum_toReal_smul_gradient_log_eq_zero (fun θ => p θ x) hpos hdiff
  have hgrad := PMF.gradient_sum_toReal_mul (fun θ => p θ x) (r x) hpos hdiff
  set σ := normalizer (fun x => (p θ x).toMeasure) r ε x
  set J := ∑ y, (p θ x y).toReal * r x y
  have hμ : ∫ y, r x y ∂(p θ x).toMeasure = J := integral_toMeasure_eq_expectation _ _
  have hterm : ∀ y, ((p θ x y).toReal *
      populationAdvantage (fun x => (p θ x).toMeasure) r ε x y) •
        ∇ (fun θ' => Real.log (p θ' x y).toReal) θ =
      σ⁻¹ • (((p θ x y).toReal * r x y) • ∇ (fun θ' => Real.log (p θ' x y).toReal) θ) -
        (σ⁻¹ * J) • ((p θ x y).toReal • ∇ (fun θ' => Real.log (p θ' x y).toReal) θ) := by
    intro y
    rw [populationAdvantage, hμ, smul_smul, smul_smul, ← sub_smul]
    congr 1
    simp only [σ]
    ring
  unfold stdNormalizedDirection
  rw [sum_congr rfl fun y _ => hterm y, sum_sub_distrib, ← smul_sum, ← smul_sum, hscore,
    smul_zero, sub_zero, hgrad]

/-! ### Binary rewards -/

-- For rewards in `{0, 1}`, the expected reward lies in `[0, 1]` and the variance is `J (1 - J)`.
theorem variance_toMeasure_of_binary (q : PMF Y) (f : Y → ℝ) (hf : ∀ y, f y = 0 ∨ f y = 1) :
    (0 ≤ ∑ y, (q y).toReal * f y ∧ ∑ y, (q y).toReal * f y ≤ 1) ∧
      variance f q.toMeasure =
        (∑ y, (q y).toReal * f y) * (1 - ∑ y, (q y).toReal * f y) := by
  have hq1 := sum_toReal_eq_one q
  have hsq : ∀ y, f y ^ 2 = f y := fun y => by rcases hf y with h | h <;> simp [h]
  have h0 : ∀ y, 0 ≤ f y := fun y => by rcases hf y with h | h <;> simp [h]
  have h1 : ∀ y, f y ≤ 1 := fun y => by rcases hf y with h | h <;> simp [h]
  refine ⟨⟨sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (h0 y), ?_⟩, ?_⟩
  · calc ∑ y, (q y).toReal * f y ≤ ∑ y, (q y).toReal :=
          sum_le_sum fun y _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 y)
      _ = 1 := hq1
  · rw [variance_toMeasure_eq]
    change ∑ y, (q y).toReal * (f y - ∑ y', (q y').toReal * f y') ^ 2 = _
    set J := ∑ y, (q y).toReal * f y
    have : ∀ y, (q y).toReal * (f y - J) ^ 2 =
        (1 - 2 * J) * ((q y).toReal * f y) + J ^ 2 * (q y).toReal := fun y => by
      have := hsq y
      linear_combination (q y).toReal * this
    rw [sum_congr rfl fun y _ => this y, sum_add_distrib, ← mul_sum, ← mul_sum, hq1]
    ring

-- The gradient of `θ ↦ arcsin ((2 J(θ) - 1) / √(1 + 4ε))`, for binary rewards, is the population
-- GRPO direction, when `J(θ) (1 - J(θ)) + ε > 0`.
theorem hasGradientAt_arcsin (p : E → X → PMF Y) (r : X → Y → ℝ) (ε : ℝ) (x : X) {θ : E}
    (hr : ∀ y, r x y = 0 ∨ r x y = 1) (hpos : ∀ y, 0 < p θ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ)
    (hV : 0 < (∑ y, (p θ x y).toReal * r x y) * (1 - ∑ y, (p θ x y).toReal * r x y) + ε) :
    HasGradientAt
      (fun θ' => Real.arcsin ((2 * ∑ y, (p θ' x y).toReal * r x y - 1) / √(1 + 4 * ε)))
      (stdNormalizedDirection p r ε x θ) θ := by
  set J : E → ℝ := fun θ' => ∑ y, (p θ' x y).toReal * r x y with hJ
  set V := J θ * (1 - J θ) + ε
  have hε : 0 < 1 + 4 * ε := by nlinarith [sq_nonneg (J θ - 1 / 2)]
  set s := √(1 + 4 * ε)
  have hs : 0 < s := Real.sqrt_pos.2 hε
  have hss : s ^ 2 = 1 + 4 * ε := Real.sq_sqrt hε.le
  set u := (2 * J θ - 1) / s
  have h1u : 1 - u ^ 2 = (2 * √V / s) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hV.le, hss]
    field_simp
    simp only [V]
    ring
  have hroot : √(1 - u ^ 2) = 2 * √V / s := by
    rw [h1u, Real.sqrt_sq (by positivity)]
  have hu2 : u ^ 2 < 1 := by
    have : 0 < (2 * √V / s) ^ 2 := by have := Real.sqrt_pos.2 hV; positivity
    linarith
  have hu1 : u ≠ 1 := fun h => by rw [h] at hu2; norm_num at hu2
  have hum1 : u ≠ -1 := fun h => by rw [h] at hu2; norm_num at hu2
  -- The expected reward is differentiable at `θ`.
  have hJd : HasFDerivAt J (fderiv ℝ J θ) θ := by
    refine DifferentiableAt.hasFDerivAt ?_
    simp only [hJ]
    exact DifferentiableAt.fun_sum fun y _ => (hdiff y).mul_const _
  have hu : HasFDerivAt (fun θ' => (2 * J θ' - 1) / s) ((2 / s) • fderiv ℝ J θ) θ := by
    have := ((hJd.const_mul 2).sub_const 1).mul_const s⁻¹
    simp only [div_eq_mul_inv]
    convert this using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hcomp := (Real.hasDerivAt_arcsin hum1 hu1).comp_hasFDerivAt θ hu
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  -- Identify the derivative with the population GRPO direction.
  have hgradJ : ∇ J θ = ∑ y, ((p θ x y).toReal * r x y) •
      ∇ (fun θ' => Real.log (p θ' x y).toReal) θ :=
    PMF.gradient_sum_toReal_mul (fun θ => p θ x) (r x) hpos hdiff
  have hσ : normalizer (fun x => (p θ x).toMeasure) r ε x = √V := by
    rw [normalizer, (variance_toMeasure_of_binary (p θ x) (r x) hr).2]
  rw [stdNormalizedDirection_eq p r ε x hpos hdiff, hσ, map_smulₛₗ, starRingEnd_apply,
    star_trivial, toDual_gradient, smul_smul, hroot]
  have hV' : 0 < √V := Real.sqrt_pos.2 hV
  congr 1
  field_simp

/-- **Binary rewards: the population GRPO direction is an arcsine gradient.** Let $x$ be a prompt,
$Y$ a finite type of responses, $E$ a real Hilbert space and $\theta \mapsto \pi_\theta(\cdot \mid
x)$ a family of probability mass functions on $Y$ indexed by $E$, let $r(x, \cdot) : Y \to \{0, 1\}$
be a binary reward and $\varepsilon$ a real number, and let $\theta$ be a parameter at which
$\pi_\theta(y \mid x) > 0$ and $\theta' \mapsto \pi_{\theta'}(y \mid x)$ is differentiable for
every $y \in Y$. Write $p(\theta) = \sum_y \pi_\theta(y \mid x)\, r(x, y)$ for the probability of
reward $1$, and let $d_\varepsilon(x, \theta)$ be the population GRPO direction: the sum over
$y \in Y$ of $\pi_\theta(y \mid x) \frac{r(x, y) - p(\theta)}{\sigma} \nabla_\theta \log
\pi_\theta(y \mid x)$, with $\sigma = \sqrt{\mathrm{Var} + \varepsilon}$ and
$\mathrm{Var} = \sum_y \pi_\theta(y \mid x) (r(x, y) - p(\theta))^2$. Then:

1. $0 \le p(\theta) \le 1$ and $\mathrm{Var} = p(\theta)(1 - p(\theta))$;
2. $d_\varepsilon(x, \theta) = \nabla_\theta p(\theta) / \sqrt{p(\theta)(1 - p(\theta)) +
   \varepsilon}$;
3. if $p(\theta)(1 - p(\theta)) + \varepsilon > 0$, for instance if $\varepsilon > 0$, or if
   $\varepsilon = 0$ and $0 < p(\theta) < 1$, then $d_\varepsilon(x, \theta) = \nabla_\theta
   \arcsin\bigl((2 p(\theta) - 1) / \sqrt{1 + 4 \varepsilon}\bigr)$.

Here $\log$ is the natural logarithm, $\sqrt{t} = 0$ for $t < 0$ and a quotient by $0$ is $0$. All
three statements are derived here from the definitions and the score identities; the second holds
for every real $\varepsilon$, and the third for every real $\varepsilon$ with
$p(\theta)(1 - p(\theta)) + \varepsilon > 0$.

Source: Background for the standard-deviation normalization of GRPO: [Z. Liu, C. Chen, W. Li, P. Qi,
T. Pang, C. Du, W. S. Lee and M. Lin, *Understanding R1-Zero-Like Training: A Critical
Perspective*][liu2025understanding] (not read; unverified). -/
theorem stdNormalizedDirection_eq_gradient_arcsin (p : E → X → PMF Y) (r : X → Y → ℝ) (ε : ℝ)
    (x : X) {θ : E} (hr : ∀ y, r x y = 0 ∨ r x y = 1) (hpos : ∀ y, 0 < p θ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ) :
    (0 ≤ ∑ y, (p θ x y).toReal * r x y ∧ ∑ y, (p θ x y).toReal * r x y ≤ 1) ∧
    variance (r x) (p θ x).toMeasure =
      (∑ y, (p θ x y).toReal * r x y) * (1 - ∑ y, (p θ x y).toReal * r x y) ∧
    stdNormalizedDirection p r ε x θ =
      (√((∑ y, (p θ x y).toReal * r x y) * (1 - ∑ y, (p θ x y).toReal * r x y) + ε))⁻¹ •
        ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ ∧
    (0 < (∑ y, (p θ x y).toReal * r x y) * (1 - ∑ y, (p θ x y).toReal * r x y) + ε →
      stdNormalizedDirection p r ε x θ =
        ∇ (fun θ' => Real.arcsin ((2 * ∑ y, (p θ' x y).toReal * r x y - 1) / √(1 + 4 * ε))) θ) := by
  obtain ⟨hJ01, hvar⟩ := variance_toMeasure_of_binary (p θ x) (r x) hr
  refine ⟨hJ01, hvar, ?_, fun hV => (hasGradientAt_arcsin p r ε x hr hpos hdiff hV).gradient.symm⟩
  rw [stdNormalizedDirection_eq p r ε x hpos hdiff, normalizer, hvar]

/-- **Binary rewards: GRPO reweights prompts by their difficulty.** Let $X$ be a finite type of
prompts with a probability mass function $\rho$, $Y$ a finite type of responses, $E$ a real Hilbert
space and $\theta \mapsto \pi_\theta(\cdot \mid x)$ a family of probability mass functions on $Y$
indexed by $E$ for every prompt $x$, let $r : X \times Y \to \{0, 1\}$ be a binary reward and
$\varepsilon$ a real number, and let $\theta$ be a parameter at which, for every prompt $x$ and
every response $y$, $\pi_\theta(y \mid x) > 0$ and $\theta' \mapsto \pi_{\theta'}(y \mid x)$ is
differentiable. Write $p_x(\theta) = \sum_y \pi_\theta(y \mid x)\, r(x, y)$ and assume
$p_x(\theta)(1 - p_x(\theta)) + \varepsilon > 0$ for every prompt $x$. Then the population GRPO
direction averaged over prompts is

$$\sum_{x \in X} \rho(x)\, d_\varepsilon(x, \theta) = \nabla_\theta \sum_{x \in X} \rho(x) \arcsin
  \frac{2 p_x(\theta) - 1}{\sqrt{1 + 4 \varepsilon}},$$

where $d_\varepsilon(x, \theta)$ is the sum over $y \in Y$ of
$\pi_\theta(y \mid x) \frac{r(x, y) - p_x(\theta)}{\sigma_x} \nabla_\theta \log
\pi_\theta(y \mid x)$,
with $\sigma_x = \sqrt{\sum_y \pi_\theta(y \mid x)(r(x, y) - p_x(\theta))^2 + \varepsilon}$: the
gradient of a sum of arcsines of the success probabilities, not of the mean success probability
$\sum_x \rho(x)\, p_x(\theta)$. Here $\log$ is the natural logarithm. The statement is derived here
from the definitions and the score identities.

Source: Background for the standard-deviation normalization of GRPO: [Z. Liu, C. Chen, W. Li, P. Qi,
T. Pang, C. Du, W. S. Lee and M. Lin, *Understanding R1-Zero-Like Training: A Critical
Perspective*][liu2025understanding] (not read; unverified). -/
theorem sum_stdNormalizedDirection_eq_gradient_arcsin [Fintype X] (ρ : PMF X)
    (p : E → X → PMF Y) (r : X → Y → ℝ) (ε : ℝ) {θ : E} (hr : ∀ x y, r x y = 0 ∨ r x y = 1)
    (hpos : ∀ x y, 0 < p θ x y)
    (hdiff : ∀ x y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ)
    (hV : ∀ x,
      0 < (∑ y, (p θ x y).toReal * r x y) * (1 - ∑ y, (p θ x y).toReal * r x y) + ε) :
    ∑ x, (ρ x).toReal • stdNormalizedDirection p r ε x θ =
      ∇ (fun θ' => ∑ x, (ρ x).toReal *
        Real.arcsin ((2 * ∑ y, (p θ' x y).toReal * r x y - 1) / √(1 + 4 * ε))) θ := by
  refine HasGradientAt.gradient ?_ |>.symm
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ x ∈ (univ : Finset X), HasFDerivAt
      (fun θ' => (ρ x).toReal *
        Real.arcsin ((2 * ∑ y, (p θ' x y).toReal * r x y - 1) / √(1 + 4 * ε)))
      ((ρ x).toReal • toDual ℝ E (stdNormalizedDirection p r ε x θ)) θ := fun x _ =>
    ((hasGradientAt_iff_hasFDerivAt.1
      (hasGradientAt_arcsin p r ε x (hr x) (hpos x) (hdiff x) (hV x))).const_mul _)
  refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_smulₛₗ, starRingEnd_apply, star_trivial]

end Measurable

/-! ### Length normalization -/

/-- **Length normalization changes the objective.** Let $x$ be a prompt, $Y$ a finite type of
responses with lengths $|y| \in \mathbb{N}$, $E$ a real Hilbert space and
$\theta \mapsto \pi_\theta(\cdot \mid x)$ a family of probability mass functions on $Y$ indexed by
$E$, let $r(x, \cdot) : Y \to \mathbb{R}$ be a reward and $b$ a real baseline, and let $\theta$ be a
parameter at which $\pi_\theta(y \mid x) > 0$ and $\theta' \mapsto \pi_{\theta'}(y \mid x)$ is
differentiable for every $y \in Y$. Then the expected direction obtained by dividing the term of
each response by its length is

$$\sum_{y \in Y} \pi_\theta(y \mid x)\, \frac{r(x, y) - b}{|y|}\, \nabla_\theta \log
  \pi_\theta(y \mid x) = \nabla_\theta \Bigl(\sum_{y \in Y} \pi_\theta(y \mid x)\,
  \frac{r(x, y)}{|y|} - b \sum_{y \in Y} \frac{\pi_\theta(y \mid x)}{|y|}\Bigr),$$

the gradient of $\mathbb{E}[r/|y|] - b\, \mathbb{E}[1/|y|]$ under $\pi_\theta(\cdot \mid x)$, not of
the expected reward. Here $\log$ is the natural logarithm and a quotient by $0$ is $0$, so lengths
$0$ are allowed. The identity is derived here from the score identity.

Source: Background for the length normalization of GRPO: [Z. Liu, C. Chen, W. Li, P. Qi, T. Pang,
C. Du, W. S. Lee and M. Lin, *Understanding R1-Zero-Like Training: A Critical
Perspective*][liu2025understanding] (not read; unverified). -/
theorem lengthNormalized_eq_gradient (p : E → X → PMF Y) (r : X → Y → ℝ) (len : Y → ℕ) (b : ℝ)
    (x : X) {θ : E} (hpos : ∀ y, 0 < p θ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ) :
    ∑ y, ((p θ x y).toReal * ((r x y - b) / len y)) •
        ∇ (fun θ' => Real.log (p θ' x y).toReal) θ =
      ∇ (fun θ' => ∑ y, (p θ' x y).toReal * (r x y / len y) -
        b * ∑ y, (p θ' x y).toReal / len y) θ := by
  rw [← PMF.gradient_sum_toReal_mul (fun θ => p θ x) (fun y => (r x y - b) / len y) hpos hdiff]
  congr 1
  funext θ'
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  ring

end Cslib.MachineLearning.GroupNormalizationBias
