/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.KLLossGradient
public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import CSLibExt.Algorithms.Lean.MDP.MCTSRegularizedPolicy
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Analysis.Complex.ExponentialBounds
import CSLibExt.MachineLearning.Discriminative.LogisticRegression
import CSLibExt.MachineLearning.KLRegularizedPolicyGradient
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.FiniteProbability

/-!
# The stationary law of a KL penalty differentiated as a loss

A penalty for leaving a reference law $q$ is estimated at a sampled answer $y$ as $x - 1 - \log x$
with $x = q(y)/\pi(y)$, and one option is to differentiate the estimate as a loss, with the answer
held fixed. Which law does this training stop at? For a softmax policy, a reference law that charges
every answer and a positive coefficient $\beta$ of the penalty, the mean update vanishes exactly at
the law $\beta q(y)/(\lambda - r(y))$, normalized with $\lambda > \max_y r(y)$. This law differs
from the exponential tilt $q(y)e^{r(y)/\beta}/Z$ when the reward takes at least three distinct
values.

Let $Y$ be a finite nonempty set of answers, $\theta \in \mathbb{R}^Y$ logits with the Euclidean
inner product, $\pi_\theta(y) = e^{\theta_y}/\sum_z e^{\theta_z}$ the softmax policy, $q$ a law on
$Y$ with $q(y) > 0$ for every $y$, $r : Y \to \mathbb{R}$ a reward and $\beta$ a real coefficient.
Let $k_1(y) = -\log(q(y)/\pi_\theta(y))$ and $k_3(y) = q(y)/\pi_\theta(y) - 1 -
\log(q(y)/\pi_\theta(y))$. The update is $U(\theta) = \sum_y \pi_\theta(y)\bigl(r(y)\nabla_\theta
\log \pi_\theta(y) - \beta\nabla_\theta k_3(y)\bigr)$: the mean over an answer $y$ drawn from
$\pi_\theta$ of the gradient, with $y$ held fixed, of $r(y)\log\pi_\theta(y) - \beta k_3(y)$.

The estimate enters an update in two forms, whose means can differ. In the loss form it is
differentiated at the sampled answer, and the mean of $\nabla_\theta k_3$ under $\pi_\theta$ is
$\nabla_\theta\mathrm{KL}(q \,\|\, \pi_\theta)$ (`sum_smul_gradient_klEstimates`, used in
`ratioPenaltyUpdate_eq`). In the score form it is a part of the reward and multiplies the score
$\nabla_\theta\log\pi_\theta$: the mean of $k_1\nabla_\theta\log\pi_\theta$ is
$\nabla_\theta\mathrm{KL}(\pi_\theta \,\|\, q)$
(`KLRegularizedReward.hasGradientAt_realPromptObjective` with reward $0$ and coefficient $-1$), and
that of $k_3\nabla_\theta\log\pi_\theta$ is $\nabla_\theta\mathrm{KL}(\pi_\theta \,\|\, q) -
\nabla_\theta\mathrm{KL}(q \,\|\, \pi_\theta)$ (`score_klEstimate`).

* `softmaxPolicy`: the softmax policy $\pi_\theta$.
* `ratioPenaltyUpdate`: the update $U(\theta)$.
* `ratioPenaltyUpdate_eq`: for $q > 0$, $U(\theta)$ has the coordinates $\pi_\theta(y)(r(y) - \sum_z
  \pi_\theta(z) r(z)) - \beta(\pi_\theta(y) - q(y))$, and it is the gradient of $\sum_y
  \pi_\theta(y) r(y) - \beta\,\mathrm{KL}(q \,\|\, \pi_\theta)$.
* `ratioPenaltyUpdate_eq_zero_iff`: for $q > 0$ and $\beta > 0$, $U(\theta) = 0$ exactly when
  $\pi_\theta(y) = \beta q(y)/(\lambda - r(y))$ for every $y$, for some $\lambda > \max_y r(y)$;
  exactly one such $\lambda$ makes these numbers add up to $1$, and the logits $\log(\beta
  q(y)/(\lambda - r(y)))$ give this law.
* `stationary_vs_tilt`: for $\beta > 0$, a prompt $x$, a reference law $\pi_{\mathrm{ref}}(\cdot
  \mid x)$ that charges every answer and $\lambda > \max_y r(x,y)$ such that the law
  $\beta\pi_{\mathrm{ref}}(y \mid x)/(\lambda - r(x, y))$ has total mass $1$: if the reward takes at
  least three distinct values at $x$, this law differs from the exponential tilt
  $\pi_{\mathrm{ref}}(y \mid x)e^{r(x, y)/\beta}/Z(x)$; if the reward is constant at $x$, both laws
  are $\pi_{\mathrm{ref}}(\cdot \mid x)$.
* `score_klEstimate`: for a family $\theta \mapsto \pi_\theta$ of laws indexed by a real Hilbert
  space, at a point where every $\pi_\theta(y)$ is positive and differentiable, and a reference law
  $q$ that charges every answer, the mean of $k_3\nabla_\theta\log\pi_\theta$ above.
* `two_answers`: two answers, the uniform reference and the logits $(\log 3, 0)$: the first
  coordinate of $\nabla_\theta\mathrm{KL}(\pi_\theta \,\|\, q)$ is $\frac{3}{16}\log 3 > 0$ and that
  of $\sum_y \pi_\theta(y) k_3(y)\nabla_\theta\log\pi_\theta(y)$ is $\frac{3}{16}(\log 3 -
  \frac{4}{3}) < 0$; for $r = (1, 0)$ and $\beta = 1$ the law $\beta q/(\lambda - r)$ gives the
  first answer the probability $1/\sqrt2$ and the tilt gives it $e/(1 + e)$.

**Reading.** Let the policy be a softmax policy, let $q$ charge every answer and let $\beta > 0$.
The mean update $U(\theta)$, which differentiates $k_3$ with the sampled answer held fixed and then
averages over answers drawn from $\pi_\theta$, is the gradient of $\sum_y \pi_\theta(y)r(y) -
\beta\,\mathrm{KL}(q \,\|\, \pi_\theta)$, with the divergence of $q$ from $\pi_\theta$. It vanishes
exactly at the law $\beta q(y)/(\lambda - r(y))$, with the only $\lambda > \max r$ that gives total
mass $1$, the maximizer of that objective over the laws that charge every answer
(`regularizedPolicy_isMax`). This law is the tilt $q(y)e^{r(y)/\beta}/Z$ when $r$ is constant, and
differs from it whenever $r$ takes at least three distinct values; with two distinct values the two
laws can agree (a test). With two answers, the uniform reference, $r = (1, 0)$ and $\beta = 1$, the
first answer has the probability $1/\sqrt2$ in the first law and $e/(1 + e)$ in the tilt. In the
score form, the mean of $k_3\nabla_\theta\log\pi_\theta$ is the difference of the gradients of the
two divergences, and at the logits $(\log 3, 0)$ with the uniform reference its first coordinate has
the sign opposite to that of the first coordinate of $\nabla_\theta\mathrm{KL}(\pi_\theta \,\|\,
q)$.



## References

* Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo,
  *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, preprint,
  arXiv:2402.03300, 2024, §4.1.1, equation (4), for the estimate $k_3$ and its use in a KL penalty.
* J. Schulman, *Approximating KL Divergence*, blog post, 2020, for the estimates $k_1$ and $k_3$.
* Y. Tang and R. Munos, *On a Few Pitfalls in KL Divergence Gradient Estimation for RL*, preprint,
  arXiv:2506.09477, 2025, in substance: an estimate of the divergence put in the loss gives only a
  part of the gradient of the divergence, and $k_3$ in the loss gives in the mean the gradient of
  $\mathrm{KL}(q \,\|\, \pi)$.
* R. J. Williams, *Simple statistical gradient-following algorithms for connectionist reinforcement
  learning*, Machine Learning 8 (1992), 229–256, for the score-function gradient.
* J.-B. Grill, F. Altché, Y. Tang, T. Hubert, M. Valko, I. Antonoglou and R. Munos, *Monte-Carlo
  Tree Search as Regularized Policy Optimization*, Proceedings of the 37th International Conference
  on Machine Learning (ICML), 2020, for the law $\beta q/(\lambda - r)$ as the maximizer of $\sum_y
  \pi(y)r(y) - \beta\,\mathrm{KL}(q \,\|\, \pi)$.
* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, Advances in Neural Information
  Processing Systems 36 (NeurIPS), 2023, for the exponential tilt as the maximizer of $\sum_y
  \pi(y)r(y) - \beta\,\mathrm{KL}(\pi \,\|\, q)$.
* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
  Optimality, Approximation, and Distribution Shift*, Journal of Machine Learning Research 22
  (2021), equation (3), for the softmax policy.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.KLPenaltyStationary

open Finset Real MeasureTheory InformationTheory
open scoped ENNReal Gradient
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

variable {Y : Type*} [Fintype Y]

/-- **The softmax policy on a finite nonempty set of answers.** Let $Y$ be a finite nonempty set and
$\theta \in \mathbb{R}^Y$, with the Euclidean inner product on $\mathbb{R}^Y$. The softmax policy of
the logits $\theta$ is the law $\pi_\theta(y) = e^{\theta_y}/\sum_{z \in Y} e^{\theta_z}$ on $Y$.

Source: the softmax policy of A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of
Policy Gradient Methods: Optimality, Approximation, and Distribution Shift*, Journal of Machine
Learning Research 22 (2021), equation (3); written here as a law on $Y$ indexed by the Euclidean
space of logits. -/
noncomputable def softmaxPolicy [Nonempty Y] (θ : EuclideanSpace ℝ Y) : PMF Y :=
  PMF.ofFintype (fun y => ENNReal.ofReal (softmax (WithLp.ofLp θ) y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => (softmax_pos _ y).le, sum_softmax,
      ENNReal.ofReal_one])

-- The probabilities of the softmax policy.
private theorem softmaxPolicy_toReal [Nonempty Y] (θ : EuclideanSpace ℝ Y) (y : Y) :
    (softmaxPolicy θ y).toReal = softmax (WithLp.ofLp θ) y := by
  rw [softmaxPolicy, PMF.ofFintype_apply, ENNReal.toReal_ofReal (softmax_pos _ y).le]

-- The softmax policy charges every answer.
private theorem softmaxPolicy_pos [Nonempty Y] (θ : EuclideanSpace ℝ Y) (y : Y) :
    0 < softmaxPolicy θ y := by
  have h := softmaxPolicy_toReal θ y
  have hp := softmax_pos (WithLp.ofLp θ) y
  rw [← h] at hp
  exact ENNReal.toReal_pos_iff.1 hp |>.1

-- The gradient of the log-probability of an answer under the softmax policy: minus the gradient of
-- the cross-entropy.
private theorem hasGradientAt_log_softmaxPolicy [Nonempty Y] [DecidableEq Y]
    (θ : EuclideanSpace ℝ Y) (y : Y) :
    HasGradientAt (fun θ' => log (softmaxPolicy θ' y).toReal)
      (WithLp.toLp 2 (Pi.single y 1 - softmax (WithLp.ofLp θ))) θ := by
  have h := (LogisticRegression.hasGradientAt_crossEntropy y (WithLp.ofLp θ)).hasFDerivAt.neg
  rw [WithLp.toLp_ofLp, ← map_neg] at h
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  · funext θ'
    rw [Pi.neg_apply, LogisticRegression.crossEntropy_eq_neg_log_softmax, neg_neg,
      softmaxPolicy_toReal]
  · rw [← WithLp.toLp_neg, neg_sub]

-- The probability of an answer under the softmax policy is differentiable in the logits.
private theorem differentiableAt_softmaxPolicy [Nonempty Y] (θ : EuclideanSpace ℝ Y) (y : Y) :
    DifferentiableAt ℝ (fun θ' => (softmaxPolicy θ' y).toReal) θ := by
  classical
  have h := (hasGradientAt_log_softmaxPolicy θ y).differentiableAt.exp
  convert h using 1
  funext θ'
  rw [exp_log (by rw [softmaxPolicy_toReal]; exact softmax_pos _ y)]

-- The gradient in the logits of KL(q ‖ π_θ), for any reference law q.
private theorem hasGradientAt_klDiv_softmaxPolicy [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (q : PMF Y) (θ : EuclideanSpace ℝ Y) :
    HasGradientAt (fun θ' => (klDiv q.toMeasure (softmaxPolicy θ').toMeasure).toReal)
      (WithLp.toLp 2 (softmax (WithLp.ofLp θ) - fun y => (q y).toReal)) θ := by
  classical
  have e : (fun θ' => (klDiv q.toMeasure (softmaxPolicy θ').toMeasure).toReal) =
      fun θ' => ∑ y, (q y).toReal * log (q y).toReal -
        ∑ y, (q y).toReal * log (softmaxPolicy θ' y).toReal := by
    funext θ'
    rw [toReal_klDiv_toMeasure fun y hy => absurd hy (softmaxPolicy_pos θ' y).ne',
      ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases eq_or_ne (q y).toReal 0 with h0 | h0
    · simp [h0]
    · rw [log_div h0 (by rw [softmaxPolicy_toReal]; exact (softmax_pos _ y).ne')]
      ring
  rw [e]
  have hs : HasGradientAt (fun θ' => ∑ y, (q y).toReal * log (softmaxPolicy θ' y).toReal)
      (∑ y, (q y).toReal • WithLp.toLp 2 (Pi.single y 1 - softmax (WithLp.ofLp θ))) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    refine HasFDerivAt.fun_sum fun y _ => ?_
    rw [map_smul]
    exact (hasGradientAt_log_softmaxPolicy θ y).hasFDerivAt.const_mul _
  have h : HasGradientAt (fun θ' => ∑ y, (q y).toReal * log (q y).toReal -
      ∑ y, (q y).toReal * log (softmaxPolicy θ' y).toReal)
      (-∑ y, (q y).toReal • WithLp.toLp 2 (Pi.single y 1 - softmax (WithLp.ofLp θ))) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact hs.hasFDerivAt.const_sub _
  convert h using 1
  ext z
  simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.neg_apply,
    Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub,
    mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_mul, sum_toReal_eq_one, sum_ite_eq,
    mem_univ, ite_true]
  ring

/-- **The update of a softmax policy with a reward and the ratio estimate of the divergence in the
loss.** Let $Y$ be a finite nonempty set, $\theta \in \mathbb{R}^Y$ logits with the Euclidean inner
product, $\pi_\theta(y) = e^{\theta_y}/\sum_z e^{\theta_z}$, $q$ a law on $Y$, $r : Y \to
\mathbb{R}$ and $\beta \in \mathbb{R}$. With $k_3(\theta, y) = q(y)/\pi_\theta(y) - 1 -
\log(q(y)/\pi_\theta(y))$, where a quotient by $0$ is $0$ and $\log 0 = 0$, the update is the mean
over an answer $y$ drawn from $\pi_\theta$ of the gradient in $\theta$, with $y$ held fixed, of
$r(y)\log\pi_\theta(y) - \beta k_3(\theta, y)$:

$$U(\theta) = \sum_{y \in Y} \pi_\theta(y)\bigl(r(y)\,\nabla_\theta \log\pi_\theta(y) -
\beta\,\nabla_\theta k_3(\theta, y)\bigr).$$

Source: the score-function gradient of R. J. Williams, *Simple statistical gradient-following
algorithms for connectionist reinforcement learning*, Machine Learning 8 (1992), 229–256, for the
reward, and the estimate $k_3$ of J. Schulman, *Approximating KL Divergence*, blog post, 2020; Z.
Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo,
*DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, preprint,
arXiv:2402.03300, 2024, §4.1.1, equation (4); written here as notation for the estimate
differentiated as a loss. -/
noncomputable def ratioPenaltyUpdate [Nonempty Y] (β : ℝ) (q : PMF Y)
    (r : Y → ℝ) (θ : EuclideanSpace ℝ Y) : EuclideanSpace ℝ Y :=
  ∑ y, (softmaxPolicy θ y).toReal • (r y • ∇ (fun θ' => log (softmaxPolicy θ' y).toReal) θ -
    β • ∇ (fun θ' => klEstimate (softmaxPolicy θ') q y) θ)

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **For a softmax policy, a reference law $q$ that charges every answer and a real $\beta$, the
update with a reward $r$ and the ratio estimate of the divergence in the loss has the coordinates
$\pi_\theta(y)(r(y) - \sum_z \pi_\theta(z)r(z)) - \beta(\pi_\theta(y) - q(y))$, and it is the
gradient of $\sum_y \pi_\theta(y)r(y) - \beta\,\mathrm{KL}(q \,\|\, \pi_\theta)$.** Let $Y$ be a
finite nonempty set with a σ-algebra in which every singleton is measurable, $\theta \in
\mathbb{R}^Y$ with the Euclidean inner product, $\pi_\theta(y) = e^{\theta_y}/\sum_z e^{\theta_z}$,
$q$ a law on $Y$ with $q(y) > 0$ for every $y$, $r : Y \to \mathbb{R}$ and $\beta \in \mathbb{R}$.
Let $k_3(\theta, y) = q(y)/\pi_\theta(y) - 1 - \log(q(y)/\pi_\theta(y))$, $U(\theta) = \sum_y
\pi_\theta(y)(r(y)\nabla_\theta\log\pi_\theta(y) - \beta\nabla_\theta k_3(\theta, y))$,
$\mathrm{KL}(q \,\|\, \pi_\theta) = \sum_y q(y)\log(q(y)/\pi_\theta(y))$ and $g(y) =
\pi_\theta(y)(r(y) - \sum_z \pi_\theta(z)r(z)) - \beta(\pi_\theta(y) - q(y))$. Then:

1. $\pi_\theta(y) = e^{\theta_y}/\sum_z e^{\theta_z}$ for every $y$;
2. $U(\theta) = g$;
3. $g$ is the gradient at $\theta$ of $\theta' \mapsto \sum_y \pi_{\theta'}(y)r(y) -
   \beta\,\mathrm{KL}(q \,\|\, \pi_{\theta'})$.

Source: the gradient $\sum_y \pi_\theta(y)r(y)\nabla_\theta\log\pi_\theta(y)$ of the mean reward is
the score-function form of R. J. Williams, *Simple statistical gradient-following algorithms for
connectionist reinforcement learning*, Machine Learning 8 (1992), 229–256. In substance, that the
estimate $k_3$ differentiated as a loss has the mean $\nabla_\theta\mathrm{KL}(q \,\|\, \pi_\theta)$
is in Y. Tang and R. Munos, *On a Few Pitfalls in KL Divergence Gradient Estimation for RL*,
arXiv:2506.09477, 2025. Derived here: the update formula for the softmax policy, items 2 and 3, with
their proofs. -/
theorem ratioPenaltyUpdate_eq [Nonempty Y] (β : ℝ) {q : PMF Y} (hq : ∀ y, q y ≠ 0) (r : Y → ℝ)
    (θ : EuclideanSpace ℝ Y) :
    let pr : Y → ℝ := fun y => (softmaxPolicy θ y).toReal
    let g : Y → ℝ := fun y => pr y * (r y - ∑ z, pr z * r z) - β * (pr y - (q y).toReal)
    (∀ y, pr y = softmax (WithLp.ofLp θ) y) ∧
      ratioPenaltyUpdate β q r θ = WithLp.toLp 2 g ∧
      HasGradientAt (fun θ' => ∑ y, (softmaxPolicy θ' y).toReal * r y -
        β * (klDiv q.toMeasure (softmaxPolicy θ').toMeasure).toReal) (WithLp.toLp 2 g) θ := by
  classical
  intro pr g
  have hpos := softmaxPolicy_pos θ
  have hdiff := differentiableAt_softmaxPolicy (Y := Y) θ
  have hlog : ∀ y, ∇ (fun θ' => log (softmaxPolicy θ' y).toReal) θ =
      WithLp.toLp 2 (Pi.single y 1 - softmax (WithLp.ofLp θ)) := fun y =>
    (hasGradientAt_log_softmaxPolicy θ y).gradient
  have hkl := (hasGradientAt_klDiv_softmaxPolicy q θ)
  have hk3 := (sum_smul_gradient_klEstimates softmaxPolicy q hpos hdiff hq).2.2
  have hpr : ∀ y, pr y = softmax (WithLp.ofLp θ) y := fun y => softmaxPolicy_toReal θ y
  -- the common value
  have hval : (∑ y, (pr y * r y) • ∇ (fun θ' => log (softmaxPolicy θ' y).toReal) θ) -
      β • WithLp.toLp 2 (softmax (WithLp.ofLp θ) - fun y => (q y).toReal) = WithLp.toLp 2 g := by
    ext z
    simp only [hlog, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_sub,
      mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul, g]
    rw [← hpr z]
    ring
  refine ⟨hpr, ?_, ?_⟩
  · have e : ratioPenaltyUpdate β q r θ =
        (∑ y, (pr y * r y) • ∇ (fun θ' => log (softmaxPolicy θ' y).toReal) θ) -
          β • ∑ y, (softmaxPolicy θ y).toReal •
            ∇ (fun θ' => klEstimate (softmaxPolicy θ') q y) θ := by
      simp only [ratioPenaltyUpdate, smul_sub, sum_sub_distrib, smul_smul, Finset.smul_sum]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      rw [mul_comm β]
    rw [e, hk3, hkl.gradient, hval]
  · have h1 := PMF.hasGradientAt_sum_toReal_mul softmaxPolicy r hpos hdiff
    rw [← hval, hasGradientAt_iff_hasFDerivAt, map_sub, map_smul]
    exact h1.hasFDerivAt.sub (hkl.hasFDerivAt.const_mul β)

/-- **For a softmax policy, a reference law $q$ that charges every answer and $\beta > 0$, the
update with a reward $r$ and the ratio estimate of the divergence in the loss vanishes exactly when
$\pi_\theta(y) = \beta q(y)/(\lambda - r(y))$ for every answer $y$, for some $\lambda > \max_y
r(y)$; exactly one $\lambda > \max_y r(y)$ makes these numbers add up to $1$, and the logits
$\log(\beta q(y)/(\lambda - r(y)))$ give this law.** Let $Y$ be a finite nonempty set with a
σ-algebra in which every singleton is measurable, $q$ a law on $Y$ with $q(y) > 0$ for every $y$, $r
: Y \to \mathbb{R}$ and $\beta > 0$. For $\theta \in \mathbb{R}^Y$ with the Euclidean inner product,
let $\pi_\theta(y) = e^{\theta_y}/\sum_z e^{\theta_z}$, $k_3(\theta, y) = q(y)/\pi_\theta(y) - 1 -
\log(q(y)/\pi_\theta(y))$ and $U(\theta) = \sum_y \pi_\theta(y)(r(y)\nabla_\theta\log\pi_\theta(y) -
\beta\nabla_\theta k_3(\theta, y))$. Then:

1. for every $\theta$, $U(\theta) = 0$ if and only if there is a real $\lambda$ with $\lambda >
   r(y)$ and $\pi_\theta(y) = \beta q(y)/(\lambda - r(y))$ for every $y$;
2. there is exactly one real $\lambda$ with $\lambda > r(y)$ for every $y$ and $\sum_y \beta
   q(y)/(\lambda - r(y)) = 1$;
3. for such a $\lambda$, the logits $\theta^*_y = \log(\beta q(y)/(\lambda - r(y)))$ give
   $\pi_{\theta^*}(y) = \beta q(y)/(\lambda - r(y))$ for every $y$.

Source: the law $\beta q(y)/(\lambda - r(y))$, with its normalizing $\lambda$, is the maximizer of
$\sum_y \pi(y)r(y) - \beta\,\mathrm{KL}(q \,\|\, \pi)$ over the laws $\pi$ on $Y$ that charge every
answer in J.-B. Grill, F. Altché, Y. Tang, T. Hubert, M. Valko, I. Antonoglou and R. Munos,
*Monte-Carlo Tree Search as Regularized Policy Optimization*, Proceedings of the 37th International
Conference on Machine Learning (ICML), 2020. Derived here: the characterization of the zeros of the
update, item 1, with its proof. -/
theorem ratioPenaltyUpdate_eq_zero_iff [Nonempty Y] {β : ℝ} (hβ : 0 < β) {q : PMF Y}
    (hq : ∀ y, q y ≠ 0) (r : Y → ℝ) :
    (∀ θ, ratioPenaltyUpdate β q r θ = 0 ↔ ∃ lam : ℝ, (∀ y, r y < lam) ∧
      ∀ y, (softmaxPolicy θ y).toReal = β * (q y).toReal / (lam - r y)) ∧
      (∃! lam : ℝ, (∀ y, r y < lam) ∧ ∑ y, β * (q y).toReal / (lam - r y) = 1) ∧
      ∀ lam : ℝ, (∀ y, r y < lam) → ∑ y, β * (q y).toReal / (lam - r y) = 1 → ∀ y,
        (softmaxPolicy (WithLp.toLp 2 fun z => log (β * (q z).toReal / (lam - r z))) y).toReal =
          β * (q y).toReal / (lam - r y) := by
  have hq0 : ∀ y, 0 < (q y).toReal := fun y => ENNReal.toReal_pos (hq y) (q.apply_ne_top y)
  have hq1 := sum_toReal_eq_one q
  refine ⟨fun θ => ?_, ?_, ?_⟩
  · obtain ⟨-, hU, -⟩ := ratioPenaltyUpdate_eq β hq r θ
    set pr : Y → ℝ := fun y => (softmaxPolicy θ y).toReal with hprdef
    have hpr1 : ∑ y, pr y = 1 := sum_toReal_eq_one _
    have hprpos : ∀ y, 0 < pr y := fun y =>
      ENNReal.toReal_pos (softmaxPolicy_pos θ y).ne' ((softmaxPolicy θ).apply_ne_top y)
    set R := ∑ z, pr z * r z with hR
    rw [hU]
    constructor
    · intro h0 
      have hg : ∀ y, pr y * (r y - R) - β * (pr y - (q y).toReal) = 0 := fun y => by
        have := congrArg (fun v : EuclideanSpace ℝ Y => v y) h0
        simpa using this
      have e : ∀ y, pr y * (R + β - r y) = β * (q y).toReal := fun y => by
        have := hg y
        linarith
      have hl : ∀ y, 0 < R + β - r y := fun y => by
        have hpos : 0 < pr y * (R + β - r y) := by rw [e]; exact mul_pos hβ (hq0 y)
        exact (pos_iff_pos_of_mul_pos hpos).1 (hprpos y)
      refine ⟨R + β, fun y => by linarith [hl y], fun y => ?_⟩
      rw [eq_div_iff (hl y).ne', e]
    · rintro ⟨lam, hlam, hpreq⟩
      have hm : ∀ y, pr y * (lam - r y) = β * (q y).toReal := fun y => by
        simp only [hprdef]
        rw [hpreq y, div_mul_cancel₀ _ (sub_pos.2 (hlam y)).ne']
      have hRv : R = lam - β := by
        have e : ∀ y, pr y * r y = lam * pr y - pr y * (lam - r y) := fun y => by ring
        rw [hR, sum_congr rfl fun y _ => e y, sum_sub_distrib, ← mul_sum, hpr1,
          sum_congr rfl fun y _ => hm y, ← mul_sum, hq1]
        ring
      ext y
      simp only [WithLp.ofLp_zero, Pi.zero_apply]
      rw [hRv]
      have := hm y
      linarith
  · have h := Cslib.Algorithms.Lean.MarkovDecision.MCTSRegularizedPolicy.exists_unique_normalizer
      hβ hq0 hq1 r
    simpa only [mul_div_assoc] using h.1
  · intro lam hlam hsum y
    have hp : ∀ y, 0 < β * (q y).toReal / (lam - r y) := fun y =>
      div_pos (mul_pos hβ (hq0 y)) (sub_pos.2 (hlam y))
    rw [softmaxPolicy_toReal]
    simp only [softmax, exp_log (hp _), hsum, div_one]

-- The function `x ↦ log (λ - x) + x / β` cannot take one value at three points
-- `a < b < c < λ`.
private theorem ne_of_three {β lam a b c C : ℝ} (hab : a < b) (hbc : b < c) (hc : c < lam)
    (ha' : log (lam - a) + a / β = C) (hb' : log (lam - b) + b / β = C)
    (hc' : log (lam - c) + c / β = C) : False := by
  set μ := (c - b) / (c - a)
  have hca : 0 < c - a := by linarith
  have hμ0 : 0 < μ := div_pos (by linarith) hca
  have hμ1 : 0 < 1 - μ := by
    rw [show 1 - μ = (b - a) / (c - a) by simp only [μ]; field_simp; ring]
    exact div_pos (by linarith) hca
  have hb : b = μ * a + (1 - μ) * c := by
    simp only [μ]
    field_simp
    ring
  have hx : lam - a ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith
  have hy : lam - c ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith
  have hne : lam - a ≠ lam - c := by intro h; linarith
  have hconc := strictConcaveOn_log_Ioi.2 hx hy hne hμ0 hμ1 (by ring)
  simp only [smul_eq_mul] at hconc
  have e : μ * (lam - a) + (1 - μ) * (lam - c) = lam - b := by rw [hb]; ring
  rw [e] at hconc
  have hlin : b / β = μ * (a / β) + (1 - μ) * (c / β) := by
    rw [hb]
    ring
  nlinarith [hconc, ha', hb', hc', hlin]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **For $\beta > 0$, a prompt $x$, a reference law $\pi_{\mathrm{ref}}(\cdot \mid x)$ that charges
every answer and a real $\lambda > r(x, y)$ for every answer $y$ such that the numbers
$\beta\pi_{\mathrm{ref}}(y \mid x)/(\lambda - r(x, y))$ add up to $1$: if the reward takes at least
three distinct values at $x$, this law differs from the exponential tilt $\pi_{\mathrm{ref}}(y \mid
x)e^{r(x, y)/\beta}/Z(x)$; if the reward is constant at $x$, both laws equal
$\pi_{\mathrm{ref}}(\cdot \mid x)$.** Let $X$ be a set of prompts, $Y$ a finite set of answers, $r :
X \times Y \to \mathbb{R}$, $\pi_{\mathrm{ref}}(\cdot \mid x)$ a law on $Y$ for every prompt $x$,
and $\beta > 0$. Fix a prompt $x$ with $\pi_{\mathrm{ref}}(y \mid x) > 0$ for every $y$ and a real
$\lambda$ with $\lambda > r(x, y)$ for every $y$ and $\sum_y \beta\pi_{\mathrm{ref}}(y \mid
x)/(\lambda - r(x, y)) = 1$. Let $Z(x) = \sum_y \pi_{\mathrm{ref}}(y \mid x)e^{r(x, y)/\beta}$ and
$\pi_r(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)e^{r(x, y)/\beta}/Z(x)$. Then:

1. if $r(x, y) = r(x, z)$ for all $y, z$, then $\beta\pi_{\mathrm{ref}}(y \mid x)/(\lambda - r(x,
   y)) = \pi_{\mathrm{ref}}(y \mid x)$ and $\pi_r(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)$ for
   every $y$;
2. if $\beta\pi_{\mathrm{ref}}(y \mid x)/(\lambda - r(x, y)) = \pi_r(y \mid x)$ for every $y$, then
   among any three answers $y_1, y_2, y_3$ two have the same reward at $x$; so with at least three
   distinct reward values at $x$ the two laws differ.

Source: the tilt $\pi_r$ is the KL-regularized optimal policy of R. Rafailov, A. Sharma, E.
Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model
is Secretly a Reward Model*, Advances in Neural Information Processing Systems 36 (NeurIPS), 2023,
and the law $\beta\pi_{\mathrm{ref}}/(\lambda - r)$ is that of J.-B. Grill, F. Altché, Y. Tang, T.
Hubert, M. Valko, I. Antonoglou and R. Munos, *Monte-Carlo Tree Search as Regularized Policy
Optimization*, Proceedings of the 37th International Conference on Machine Learning (ICML), 2020.
Derived here: the comparison, items 1 and 2, with their proofs. -/
theorem stationary_vs_tilt {X : Type*} {β : ℝ} (hβ : 0 < β) (r : X × Y → ℝ)
    (πref : X → PMF Y) (x : X) (hπ : ∀ y, πref x y ≠ 0) {lam : ℝ} (hlam : ∀ y, r (x, y) < lam)
    (hnorm : ∑ y, β * (πref x y).toReal / (lam - r (x, y)) = 1) :
    ((∀ y z, r (x, y) = r (x, z)) → ∀ y,
      β * (πref x y).toReal / (lam - r (x, y)) = (πref x y).toReal ∧
        (KLRegularizedReward.optimalPolicy r πref β x y).toReal = (πref x y).toReal) ∧
      ((∀ y, β * (πref x y).toReal / (lam - r (x, y)) =
          (KLRegularizedReward.optimalPolicy r πref β x y).toReal) →
        ∀ y₁ y₂ y₃, r (x, y₁) = r (x, y₂) ∨ r (x, y₁) = r (x, y₃) ∨ r (x, y₂) = r (x, y₃)) := by
  have hq0 : ∀ y, 0 < (πref x y).toReal := fun y =>
    ENNReal.toReal_pos (hπ y) ((πref x).apply_ne_top y)
  have hq1 := sum_toReal_eq_one (πref x)
  have hZ := KLRegularizedReward.partitionFunction_pos r πref β x
  refine ⟨fun hr y => ?_, fun heq y₁ y₂ y₃ => ?_⟩
  · obtain ⟨y₀⟩ : Nonempty Y := ⟨y⟩
    have hc : ∀ y, r (x, y) = r (x, y₀) := fun y => hr y y₀
    have hl : lam - r (x, y₀) = β := by
      have e' : ∀ y, β * (πref x y).toReal / (lam - r (x, y)) =
          β / (lam - r (x, y₀)) * (πref x y).toReal := fun y => by
        rw [hc y]
        ring
      rw [sum_congr rfl fun y _ => e' y, ← mul_sum, hq1, mul_one,
        div_eq_one_iff_eq (sub_pos.2 (hlam y₀)).ne'] at hnorm
      exact hnorm.symm
    refine ⟨by rw [hc y, hl]; field_simp, ?_⟩
    rw [KLRegularizedReward.optimalPolicy_toReal, KLRegularizedReward.partitionFunction]
    simp only [hc]
    rw [← sum_mul, hq1, one_mul]
    field_simp
  · -- the function `x ↦ log (λ - x) + x / β` takes one value at every reward
    set C := log (β * KLRegularizedReward.partitionFunction r πref β x)
    have hval : ∀ y, log (lam - r (x, y)) + r (x, y) / β = C := by
      intro y
      have h := heq y
      rw [KLRegularizedReward.optimalPolicy_toReal] at h
      have hl := sub_pos.2 (hlam y)
      have e : β * KLRegularizedReward.partitionFunction r πref β x =
          (lam - r (x, y)) * exp (r (x, y) / β) := by
        rw [div_eq_div_iff hl.ne' hZ.ne'] at h
        have := hq0 y
        nlinarith [h]
      simp only [C, e, log_mul hl.ne' (exp_pos _).ne', log_exp]
    by_contra hall
    push Not at hall
    obtain ⟨h12, h13, h23⟩ := hall
    rcases lt_or_gt_of_ne h12 with h12 | h12 <;> rcases lt_or_gt_of_ne h13 with h13 | h13 <;>
      rcases lt_or_gt_of_ne h23 with h23 | h23
    · exact ne_of_three h12 h23 (hlam y₃) (hval y₁) (hval y₂) (hval y₃)
    · exact ne_of_three h13 h23 (hlam y₂) (hval y₁) (hval y₃) (hval y₂)
    · linarith
    · exact ne_of_three h13 h12 (hlam y₂) (hval y₃) (hval y₁) (hval y₂)
    · exact ne_of_three h12 h13 (hlam y₃) (hval y₂) (hval y₁) (hval y₃)
    · linarith
    · exact ne_of_three h23 h13 (hlam y₁) (hval y₂) (hval y₃) (hval y₁)
    · exact ne_of_three h23 h12 (hlam y₁) (hval y₃) (hval y₂) (hval y₁)

-- The gradient of a product of two differentiable functions.
private theorem gradient_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {θ : E} (hf : DifferentiableAt ℝ f θ)
    (hg : DifferentiableAt ℝ g θ) :
    ∇ (fun θ' => f θ' * g θ') θ = f θ • ∇ g θ + g θ • ∇ f θ := by
  have h := (hf.hasGradientAt.hasFDerivAt).mul (hg.hasGradientAt.hasFDerivAt)
  have h' : HasGradientAt (fun θ' => f θ' * g θ') (f θ • ∇ g θ + g θ • ∇ f θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
    exact h
  exact h'.gradient

-- The gradient of `KL(π_θ ‖ q)` in score form: the policy gradient for the reward `0` and the
-- coefficient `-1`.
private theorem gradient_klDiv_eq_score {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P : E → PMF Y) (πref : PMF Y) {θ : E} (hpos : ∀ y, 0 < P θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (P θ' y).toReal) θ) (href : ∀ y, πref y ≠ 0) :
    ∇ (fun θ' => (klDiv (P θ').toMeasure πref.toMeasure).toReal) θ =
      ∑ y, ((P θ y).toReal * logRatioEstimate (P θ) πref y) •
        ∇ (fun θ' => log (P θ' y).toReal) θ := by
  have h := (KLRegularizedReward.hasGradientAt_realPromptObjective P
    (fun _ : Unit × Y => (0 : ℝ)) (fun _ => πref) (-1) () href hpos hdiff).gradient
  have e : (fun θ' => (klDiv (P θ').toMeasure πref.toMeasure).toReal) = fun θ' =>
      KLRegularizedReward.realPromptObjective (fun _ : Unit × Y => (0 : ℝ)) (fun _ => πref) (-1) ()
        (P θ') := by
    funext θ'
    rw [toReal_klDiv_toMeasure fun y hy => absurd hy (href y)]
    simp [KLRegularizedReward.realPromptObjective]
  rw [e, h]
  refine sum_congr rfl fun y _ => ?_
  congr 2
  rw [logRatioEstimate, ← log_inv, inv_div]
  ring

/-- **For a family $\theta \mapsto \pi_\theta$ of laws on a finite set indexed by a real Hilbert
space, a point $\theta$ where every $\pi_\theta(y)$ is positive and differentiable, and a reference
law $q$ that charges every answer, the mean of $k_3 = q/\pi_\theta - 1 - \log(q/\pi_\theta)$ times
the score is $\nabla\mathrm{KL}(\pi_\theta \,\|\, q) - \nabla\mathrm{KL}(q \,\|\, \pi_\theta)$.**
Let $Y$ be a finite set with a σ-algebra in which every singleton is measurable, $E$ a real Hilbert
space, $\theta' \mapsto \pi_{\theta'}$ a map from $E$ to laws on $Y$, and $\theta \in E$ a point
with $\pi_\theta(y) > 0$ for every $y$ and $\theta' \mapsto \pi_{\theta'}(y)$ differentiable at
$\theta$. Let $q$ be a law on $Y$ with $q(y) > 0$ for every $y$, and $k_3(y) = q(y)/\pi_\theta(y) -
1 - \log(q(y)/\pi_\theta(y))$. Let $\mathrm{KL}$ be the Kullback–Leibler divergence of the laws, as
a real number. Then

$$\sum_y \pi_\theta(y)k_3(y)\,\nabla_\theta\log\pi_\theta(y) = \nabla_\theta\mathrm{KL}(\pi_\theta
\,\|\, q) - \nabla_\theta\mathrm{KL}(q \,\|\, \pi_\theta).$$

Source: the estimate $k_3$ of J. Schulman, *Approximating KL Divergence*, blog post, 2020, as in Z.
Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo,
*DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, preprint,
arXiv:2402.03300, 2024, §4.1.1, equation (4); the score-function gradient of R. J. Williams, *Simple
statistical gradient-following algorithms for connectionist reinforcement learning*, Machine
Learning 8 (1992), 229–256. Derived here: the identity, with its proof. -/
theorem score_klEstimate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P : E → PMF Y) (πref : PMF Y) {θ : E} (hpos : ∀ y, 0 < P θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (P θ' y).toReal) θ) (href : ∀ y, πref y ≠ 0) :
    ∑ y, ((P θ y).toReal * klEstimate (P θ) πref y) • ∇ (fun θ' => log (P θ' y).toReal) θ =
      ∇ (fun θ' => (klDiv (P θ').toMeasure πref.toMeasure).toReal) θ -
        ∇ (fun θ' => (klDiv πref.toMeasure (P θ').toMeasure).toReal) θ := by
  have hp : ∀ y, 0 < (P θ y).toReal := fun y =>
    ENNReal.toReal_pos (hpos y).ne' ((P θ).apply_ne_top y)
  have hq : ∀ y, 0 < (πref y).toReal := fun y => ENNReal.toReal_pos (href y) (πref.apply_ne_top y)
  -- the score `∇ log π_θ(y) = π_θ(y)⁻¹ ∇ π_θ(y)`
  have hscore : ∀ y, ∇ (fun θ' => log (P θ' y).toReal) θ =
      ((P θ y).toReal)⁻¹ • ∇ (fun θ' => (P θ' y).toReal) θ := by
    intro y
    have h := ((hdiff y).hasGradientAt.hasFDerivAt).log (hp y).ne'
    have h' : HasGradientAt (fun θ' => log (P θ' y).toReal)
        (((P θ y).toReal)⁻¹ • ∇ (fun θ' => (P θ' y).toReal) θ) θ := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact h
    exact h'.gradient
  -- the estimate is differentiable
  have hdiv : ∀ y, DifferentiableAt ℝ (fun θ' => (πref y).toReal / (P θ' y).toReal) θ :=
    fun y => by
      have h := ((hdiff y).inv (hp y).ne').const_mul ((πref y).toReal)
      convert h using 1
      funext θ'
      simp [div_eq_mul_inv]
  have hd3 : ∀ y, DifferentiableAt ℝ (fun θ' => klEstimate (P θ') πref y) θ := fun y =>
    ((hdiv y).sub ((hdiv y).log (div_pos (hq y) (hp y)).ne')).sub_const 1
  -- the gradient of a mean under `π_θ` of a differentiable estimate
  have hprod : ∀ k : E → Y → ℝ, (∀ y, DifferentiableAt ℝ (fun θ' => k θ' y) θ) →
      ∇ (fun θ' => ∑ y, (P θ' y).toReal * k θ' y) θ =
        ∑ y, ((P θ y).toReal * k θ y) • ∇ (fun θ' => log (P θ' y).toReal) θ +
          ∑ y, (P θ y).toReal • ∇ (fun θ' => k θ' y) θ := by
    intro k hk
    have hsum : HasGradientAt (fun θ' => ∑ y, (P θ' y).toReal * k θ' y)
        (∑ y, ∇ (fun θ' => (P θ' y).toReal * k θ' y) θ) θ := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sum]
      exact HasFDerivAt.fun_sum fun y _ => ((hdiff y).mul (hk y)).hasGradientAt.hasFDerivAt
    rw [hsum.gradient, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [gradient_mul (hdiff y) (hk y), hscore, smul_smul, add_comm]
    congr 2
    field_simp [(hp y).ne']
  obtain ⟨-, -, g3⟩ := sum_smul_gradient_klEstimates P πref hpos hdiff href
  obtain ⟨-, m3⟩ := gradient_sum_mul_klEstimates P πref hpos hdiff href
  have e3 := hprod (fun θ' y => klEstimate (P θ') πref y) hd3
  rw [m3, g3] at e3
  exact eq_sub_of_add_eq e3.symm

/-- **For two answers, the uniform reference and the logits $(\log 3, 0)$, the first coordinate of
$\nabla\mathrm{KL}(\pi_\theta \,\|\, q)$ is $\frac{3}{16}\log 3 > 0$ and that of $\sum_y
\pi_\theta(y)k_3(y)\nabla\log\pi_\theta(y)$ is $\frac{3}{16}(\log 3 - \frac{4}{3}) < 0$; for the
reward $(1, 0)$ and $\beta = 1$, the law $\beta q/(\lambda - r)$ with $\lambda = 1 + \sqrt2/2$ gives
the first answer $1/\sqrt2$, and the exponential tilt gives it $e/(1 + e) > 1/\sqrt2$.** Let $Y =
\{0, 1\}$, $q = (1/2, 1/2)$, $\theta = (\log 3, 0)$ with the Euclidean inner product, $\pi_\theta(y)
= e^{\theta_y}/(e^{\theta_0} + e^{\theta_1})$, $k_3(y) = q(y)/\pi_\theta(y) - 1 -
\log(q(y)/\pi_\theta(y))$, $\mathrm{KL}$ the Kullback–Leibler divergence of the laws as a real
number, $r = (1, 0)$ and $\lambda = 1 + \sqrt2/2$. Then:

1. $\pi_\theta(0) = 3/4$ and $\pi_\theta(1) = 1/4$;
2. the first coordinate of $\nabla_\theta\mathrm{KL}(\pi_\theta \,\|\, q)$ is $\frac{3}{16}\log 3$,
   and $\frac{3}{16}\log 3 > 0$;
3. the first coordinate of $\sum_y \pi_\theta(y)k_3(y)\nabla_\theta\log\pi_\theta(y)$ is
   $\frac{3}{16}(\log 3 - \frac{4}{3})$, and $\frac{3}{16}(\log 3 - \frac{4}{3}) < 0$;
4. $\lambda > r(y)$ for both answers, $\sum_y q(y)/(\lambda - r(y)) = 1$ and $q(0)/(\lambda - r(0))
   = 1/\sqrt2$;
5. $q(0)e^{r(0)}/(q(0)e^{r(0)} + q(1)e^{r(1)}) = e/(1 + e)$, and $1/\sqrt2 < e/(1 + e)$.

Source: derived here, with its proof. -/
theorem two_answers :
    let q : PMF (Fin 2) :=
      PMF.ofFintype (fun _ => 1 / 2) (by rw [Fin.sum_univ_two, ENNReal.add_halves])
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![log 3, 0]
    let r : Fin 2 → ℝ := ![1, 0]
    let lam : ℝ := 1 + √2 / 2
    ((softmaxPolicy θ 0).toReal = 3 / 4 ∧ (softmaxPolicy θ 1).toReal = 1 / 4) ∧
      (∇ (fun θ' => (klDiv (softmaxPolicy θ').toMeasure q.toMeasure).toReal) θ) 0 =
        3 / 16 * log 3 ∧
      0 < 3 / 16 * log 3 ∧
      (∑ y, ((softmaxPolicy θ y).toReal * klEstimate (softmaxPolicy θ) q y) •
        ∇ (fun θ' => log (softmaxPolicy θ' y).toReal) θ) 0 = 3 / 16 * (log 3 - 4 / 3) ∧
      3 / 16 * (log 3 - 4 / 3) < 0 ∧
      (∀ y, r y < lam) ∧ ∑ y, 1 * (q y).toReal / (lam - r y) = 1 ∧
      1 * (q 0).toReal / (lam - r 0) = 1 / √2 ∧
      (KLRegularizedReward.optimalPolicy (fun p : Unit × Fin 2 => r p.2) (fun _ => q) 1 ()
        0).toReal = exp 1 / (1 + exp 1) ∧
      1 / √2 < exp 1 / (1 + exp 1) := by
  intro q θ r lam
  have h3 : exp (log 3) = 3 := exp_log (by norm_num)
  have hq : ∀ y, (q y).toReal = 1 / 2 := fun y => by
    simp [q, PMF.ofFintype_apply]
  have hπ0 : (softmaxPolicy θ 0).toReal = 3 / 4 := by
    rw [softmaxPolicy_toReal]
    simp only [softmax, θ, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, h3, exp_zero]
    norm_num
  have hπ1 : (softmaxPolicy θ 1).toReal = 1 / 4 := by
    rw [softmaxPolicy_toReal]
    simp only [softmax, θ, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, h3, exp_zero]
    norm_num
  have hsm : softmax (WithLp.ofLp θ) = ![3 / 4, 1 / 4] := by
    funext y
    rw [← softmaxPolicy_toReal]
    fin_cases y
    · exact hπ0
    · exact hπ1
  have hlog : ∀ y, ∇ (fun θ' => log (softmaxPolicy θ' y).toReal) θ =
      WithLp.toLp 2 (Pi.single y 1 - softmax (WithLp.ofLp θ)) := fun y =>
    (hasGradientAt_log_softmaxPolicy θ y).gradient
  have hpos := softmaxPolicy_pos θ
  have hdiff := differentiableAt_softmaxPolicy (Y := Fin 2) θ
  have href : ∀ y, q y ≠ 0 := fun y => by simp [q, PMF.ofFintype_apply]
  have hs1 := gradient_klDiv_eq_score softmaxPolicy q hpos hdiff href
  have l32 : log (1 / 2 / (3 / 4)) = log 2 - log 3 := by
    rw [show (1 / 2 / (3 / 4) : ℝ) = 2 / 3 by norm_num, log_div (by norm_num) (by norm_num)]
  have l2 : log (1 / 2 / (1 / 4)) = log 2 := by
    rw [show (1 / 2 / (1 / 4) : ℝ) = 2 by norm_num]
  have hlog3 : log 3 < 4 / 3 := by
    have h1 := add_one_le_exp (1 / 3 : ℝ)
    have h2 : exp (4 / 3 : ℝ) = exp (1 / 3) ^ 4 := by
      rw [← exp_nat_mul]
      norm_num
    have h4 : (3 : ℝ) < exp (4 / 3) := by
      rw [h2]
      have : (4 / 3 : ℝ) ^ 4 ≤ exp (1 / 3) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 4
      norm_num at this ⊢
      linarith
    rw [log_lt_iff_lt_exp (by norm_num)]
    exact h4
  have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs2 : 0 < √2 := sqrt_pos.2 (by norm_num)
  have he := exp_one_gt_d9
  have hs2' : (1.41 : ℝ) < √2 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  refine ⟨⟨hπ0, hπ1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1]
    have e0 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 1 := Pi.single_eq_same _ _
    have e1 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 :=
      Pi.single_eq_of_ne (by decide) _
    simp only [hlog, hsm, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
      Pi.sub_apply, Fin.sum_univ_two, smul_eq_mul, e0, e1,
      logRatioEstimate, hπ0, hπ1, hq, Matrix.cons_val_zero, l32, l2]
    ring
  · exact mul_pos (by norm_num) (log_pos (by norm_num))
  · have e0 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 1 := Pi.single_eq_same _ _
    have e1 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 :=
      Pi.single_eq_of_ne (by decide) _
    simp only [hlog, hsm, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
      Pi.sub_apply, Fin.sum_univ_two, smul_eq_mul, e0, e1, klEstimate,
      hπ0, hπ1, hq, Matrix.cons_val_zero, l32, l2]
    ring
  · nlinarith
  · intro y
    fin_cases y
    · change (1 : ℝ) < 1 + √2 / 2
      linarith
    · change (0 : ℝ) < 1 + √2 / 2
      positivity
  · simp only [Fin.sum_univ_two, hq, r, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show (1 : ℝ) + √2 / 2 - 1 = √2 / 2 by ring,
      show (1 : ℝ) + √2 / 2 - 0 = (2 + √2) / 2 by ring]
    have h2 : (2 + √2 : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination -hsq
  · simp only [hq, r, lam, Matrix.cons_val_zero]
    rw [show (1 : ℝ) + √2 / 2 - 1 = √2 / 2 by ring]
    field_simp
  · rw [KLRegularizedReward.optimalPolicy_toReal, KLRegularizedReward.partitionFunction]
    simp only [Fin.sum_univ_two, hq, r, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, div_one, exp_zero]
    field_simp
    ring
  · rw [div_lt_div_iff₀ hs2 (by positivity)]
    nlinarith

end Cslib.MachineLearning.VerifiableRewards.KLPenaltyStationary
