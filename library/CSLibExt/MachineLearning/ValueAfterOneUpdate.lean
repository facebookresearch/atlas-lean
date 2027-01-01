/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
public import MathlibExt.Analysis.Calculus.DotProductGradient
import CSLibExt.MachineLearning.SoftmaxBanditGradients

/-!
# The value after one sampled policy-gradient step

A softmax policy will be adapted by one step of policy gradient computed from its own sample. Which
starting policy is best before this step? The value after the step depends on the start in two ways:
through the parameters that are moved, and through the law of the sample that moves them.

**Setting.** A finite set $A$ of arms has rewards $r : A \to \mathbb{R}$ of any sign; preferences
$\theta \in \mathbb{R}^A$ give the softmax policy $\pi_\theta(b) = e^{\theta_b}/\sum_c e^{\theta_c}$
and the value $J(\theta) = \sum_b \pi_\theta(b) r(b)$. An arm $a$ drawn from $\pi_\theta$ gives the
step $\theta'(a) = \theta + \eta \, r(a)(e_a - \pi_\theta)$, with the reward itself and no baseline,
and the value after the step is $\mathcal L(\theta) = \sum_a \pi_\theta(a) J(\theta'(a))$.

* `valueGradient`, `sampledStep`, `valueAfterStep`: the gradient $\nabla J(\theta)$, with
  coordinates $\pi_\theta(i)(r(i) - J(\theta))$, the step $\theta'(a)$ and the value after the step
  $\mathcal L(\theta)$.
* `paramTerm`, `samplingTerm`, `samplingSlope`: the change of $\mathcal L$ through the updated
  parameters, $\sum_a \pi_\theta(a)(I - \eta r(a)(\mathrm{diag}\,\pi_\theta -
  \pi_\theta\pi_\theta^\top))\nabla J(\theta'(a))$; the change through the law of the sample,
  $\sum_a \pi_\theta(a) J(\theta'(a))(e_a - \pi_\theta)$; and $M \nabla J(\theta)$ with $M = \sum_a
  \pi_\theta(a) r(a)(e_a - \pi_\theta)(e_a - \pi_\theta)^\top$.
* `hasFDerivAt_valueAfterStep`: for a nonempty set of arms and every real $\eta$, $\mathcal L$ is
  differentiable and its gradient is the sum of the two changes.
* `valueAfterStep_small_steps`: for a nonempty set of arms, $\mathcal L = J$ at $\eta = 0$, and the
  derivative of $\mathcal L(\theta)$ in $\eta$ at $0$ is $\|\nabla J(\theta)\|^2$.
* `samplingTerm_spec`: for a nonempty set of arms, at $\eta = 0$ the first change is $\nabla
  J(\theta)$ and the second is $0$; the derivative of the second in $\eta$ at $0$ is $M \nabla
  J(\theta)$, and $\langle \nabla J(\theta), M \nabla J(\theta)\rangle = \sum_a \pi_\theta(a) r(a)
  \langle e_a - \pi_\theta, \nabla J(\theta)\rangle^2$, nonnegative for nonnegative rewards.
* `paramTerm_opposite_sign`: for two arms with the rewards $(2, 1)$, $\theta = 0$ and $\eta = 4$,
  the first change and the full gradient have opposite signs in the first coordinate.

**Reading.** The derivative of the value after the step in $\eta$ at $0$ is $\|\nabla
J(\theta)\|^2$: to first order in $\eta$ the value after the step is $J(\theta) + \eta \|\nabla
J(\theta)\|^2$. The change through the law of the sample vanishes at $\eta = 0$; for nonnegative
rewards its first-order change in $\eta$ has a nonnegative inner product with $\nabla J(\theta)$. In
the example with two arms and the step size $4$, the change through the updated parameters alone and
the full gradient have opposite signs in the first coordinate.

Not claimed: several steps, estimates of these gradients from samples, baselines, or policies other
than the softmax of a bandit.

## References

* C. Finn, P. Abbeel and S. Levine, *Model-agnostic meta-learning for fast adaptation of deep
  networks*, International Conference on Machine Learning (ICML 2017), PMLR 70, 2017.
* M. Al-Shedivat, T. Bansal, Y. Burda, I. Sutskever, I. Mordatch and P. Abbeel, *Continuous
  adaptation via meta-learning in nonstationary and competitive environments*, International
  Conference on Learning Representations (ICLR 2018), 2018.
* Y. Tang, T. Kozuno, M. Rowland, R. Munos and M. Valko, *Unifying gradient estimators for
  meta-reinforcement learning via off-policy evaluation*, Advances in Neural Information Processing
  Systems 34 (NeurIPS 2021), 2021.
* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press, 2018,
  Section 2.8.
-/

@[expose] public section

open Finset Real

namespace Cslib.MachineLearning.ValueAfterOneUpdate

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Gradient of the value of a softmax policy.** For a finite set $A$ of arms, rewards $r : A \to
\mathbb{R}$ and preferences $\theta \in \mathbb{R}^A$, with the softmax policy $\pi_\theta(b) =
e^{\theta_b} / \sum_c e^{\theta_c}$ and the value $J(\theta) = \sum_b \pi_\theta(b) r(b)$, the
vector $\nabla J(\theta)$ with coordinates $\pi_\theta(i) (r(i) - J(\theta))$.

Source: introduced here as notation. -/
noncomputable def valueGradient (r θ : A → ℝ) (i : A) : ℝ :=
  softmax θ i * (r i - r ⬝ᵥ softmax θ)

/-- **One sampled policy-gradient step.** For a finite set $A$ of arms, a step size $\eta$, rewards
$r : A \to \mathbb{R}$, preferences $\theta \in \mathbb{R}^A$ with the softmax policy $\pi_\theta$,
and an arm $a$, the preferences after the step from the sample $a$ are $\theta'(a) = \theta + \eta
\, r(a) (e_a - \pi_\theta)$, where $e_a$ is the indicator vector of $a$. The step uses the reward
$r(a)$ itself, without a baseline.

Source: the update of the gradient-bandit algorithm, with the baseline $0$: R. S. Sutton and A. G.
Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press, 2018, Section 2.8. -/
noncomputable def sampledStep (η : ℝ) (r θ : A → ℝ) (a : A) : A → ℝ :=
  θ + (η * r a) • (Pi.single a 1 - softmax θ)

/-- **Value after one sampled policy-gradient step.** For a finite set $A$ of arms, a step size
$\eta$, rewards $r : A \to \mathbb{R}$ and preferences $\theta \in \mathbb{R}^A$, with the softmax
policy $\pi_\theta$ and the value $J$ of a softmax policy, the number $\mathcal L(\theta) = \sum_a
\pi_\theta(a) \, J(\theta'(a))$, where $\theta'(a) = \theta + \eta \, r(a) (e_a - \pi_\theta)$ is
the step from the sample $a$: the mean value after one step computed from an arm drawn from
$\pi_\theta$.

Source: the value after one adaptation step of C. Finn, P. Abbeel and S. Levine, *Model-agnostic
meta-learning for fast adaptation of deep networks*, International Conference on Machine Learning
(ICML 2017), PMLR 70, 2017, here for one sampled policy-gradient step of a softmax bandit. -/
noncomputable def valueAfterStep (η : ℝ) (r θ : A → ℝ) : ℝ :=
  ∑ a, softmax θ a * (r ⬝ᵥ softmax (sampledStep η r θ a))

/-- **Change of the value after the step through the updated parameters.** For a finite set $A$ of
arms, a step size $\eta$, rewards $r : A \to \mathbb{R}$ and preferences $\theta \in \mathbb{R}^A$,
with the softmax policy $\pi_\theta$ and the steps $\theta'(a) = \theta + \eta \, r(a) (e_a -
\pi_\theta)$, the vector

$$\sum_a \pi_\theta(a) \Big(\nabla J(\theta'(a)) -
  \eta \, r(a) \big(\mathrm{diag}\,\pi_\theta - \pi_\theta \pi_\theta^\top\big)
  \nabla J(\theta'(a))\Big),$$

where $\nabla J(\theta')$ has coordinates $\pi_{\theta'}(i)(r(i) - J(\theta'))$: the gradient of
$\theta \mapsto J(\theta'(a))$ with the sample $a$ held fixed, averaged over $a$.

Source: introduced here as notation. -/
noncomputable def paramTerm (η : ℝ) (r θ : A → ℝ) (i : A) : ℝ :=
  ∑ a, softmax θ a * (valueGradient r (sampledStep η r θ a) i -
    η * r a * softmax θ i * (valueGradient r (sampledStep η r θ a) i -
      softmax θ ⬝ᵥ valueGradient r (sampledStep η r θ a)))

/-- **Change of the value after the step through the law of the sample.** For a finite set $A$ of
arms, a step size $\eta$, rewards $r : A \to \mathbb{R}$ and preferences $\theta \in \mathbb{R}^A$,
with the softmax policy $\pi_\theta$ and the steps $\theta'(a) = \theta + \eta \, r(a) (e_a -
\pi_\theta)$, the vector $\sum_a \pi_\theta(a) \, J(\theta'(a)) (e_a - \pi_\theta)$.

Source: in substance, the term of the law of the sample in the gradient of the value after an
adaptation step of M. Al-Shedivat, T. Bansal, Y. Burda, I. Sutskever, I. Mordatch and P. Abbeel,
*Continuous adaptation via meta-learning in nonstationary and competitive environments*,
International Conference on Learning Representations (ICLR 2018), 2018. -/
noncomputable def samplingTerm (η : ℝ) (r θ : A → ℝ) (i : A) : ℝ :=
  ∑ a, softmax θ a * (r ⬝ᵥ softmax (sampledStep η r θ a)) *
    ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i)

-- The derivative of the softmax vector.
private noncomputable def softmaxDeriv (θ : A → ℝ) : (A → ℝ) →L[ℝ] (A → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ softmax θ i • (ContinuousLinearMap.proj i - dotL (softmax θ))

omit [DecidableEq A] in
-- The coordinates of the derivative of the softmax vector.
private theorem softmaxDeriv_apply (θ v : A → ℝ) (i : A) :
    softmaxDeriv θ v i = softmax θ i * (v i - v ⬝ᵥ softmax θ) := by
  simp [softmaxDeriv, dotL_apply]

omit [DecidableEq A] in
-- The softmax vector has the derivative `softmaxDeriv`, from its coordinates.
private theorem hasFDerivAt_softmax_vec [Nonempty A] (θ : A → ℝ) :
    HasFDerivAt (fun w : A → ℝ ↦ softmax w) (softmaxDeriv θ) θ := by
  rw [hasFDerivAt_pi']
  intro i
  simpa [softmaxDeriv] using hasFDerivAt_softmax_apply θ i

-- The derivative of the sampled step in the preferences, the sample held fixed.
private theorem hasFDerivAt_sampledStep [Nonempty A] (η : ℝ) (r θ : A → ℝ) (a : A) :
    HasFDerivAt (fun w ↦ sampledStep η r w a)
      (ContinuousLinearMap.id ℝ (A → ℝ) - (η * r a) • softmaxDeriv θ) θ := by
  have h := (hasFDerivAt_id θ).add
    (((hasFDerivAt_const (Pi.single a 1 : A → ℝ) θ).sub (hasFDerivAt_softmax_vec θ)).const_smul
      (η * r a))
  convert h using 1
  · funext w
    rfl
  · ext v i
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, zero_sub,
      smul_neg, neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring

/-- **For a nonempty finite set of arms, every real step size $\eta$ and all real rewards, the value
after one sampled policy-gradient step of a softmax policy is differentiable in the preferences, and
its gradient is the change through the updated parameters, with the sample held fixed, plus the
change through the law of the sample.**

Let $A$ be a finite set of arms, $r : A \to \mathbb{R}$ rewards of any sign, $\theta \in
\mathbb{R}^A$ preferences, $\pi_\theta(b) = e^{\theta_b} / \sum_c e^{\theta_c}$ the softmax policy
and $J(\theta) = \sum_b \pi_\theta(b) r(b)$ its value. For a real step size $\eta$ let $\theta'(a) =
\theta + \eta \, r(a)(e_a - \pi_\theta)$, where $e_a$ is the indicator vector of $a$, and $\mathcal
L(\theta) = \sum_a \pi_\theta(a) J(\theta'(a))$. Then $\mathcal L$ is differentiable at $\theta$,
with gradient

$$\nabla \mathcal L(\theta) = \sum_a \pi_\theta(a)
  \big(I - \eta \, r(a) (\mathrm{diag}\,\pi_\theta - \pi_\theta \pi_\theta^\top)\big)
  \nabla J(\theta'(a)) + \sum_a \pi_\theta(a) \, J(\theta'(a)) (e_a - \pi_\theta),$$

where $\nabla J(\theta')$ has coordinates $\pi_{\theta'}(i)(r(i) - J(\theta'))$. The first sum is
the change of the updated parameters with the sample held fixed, the second the change of the law of
the sample.

Source: the objective is that of C. Finn, P. Abbeel and S. Levine, *Model-agnostic meta-learning for
fast adaptation of deep networks*, International Conference on Machine Learning (ICML 2017), PMLR
70, 2017; in substance, the gradient of the value after an adaptation step has the term of the law
of the sample in M. Al-Shedivat, T. Bansal, Y. Burda, I. Sutskever, I. Mordatch and P. Abbeel,
*Continuous adaptation via meta-learning in nonstationary and competitive environments*,
International Conference on Learning Representations (ICLR 2018), 2018; estimators of this gradient
from samples are the subject of Y. Tang, T. Kozuno, M. Rowland, R. Munos and M. Valko, *Unifying
gradient estimators for meta-reinforcement learning via off-policy evaluation*, Advances in Neural
Information Processing Systems 34 (NeurIPS 2021), 2021. Derived here: the closed form for a softmax
bandit, with its proof. -/
theorem hasFDerivAt_valueAfterStep [Nonempty A] (η : ℝ) (r θ : A → ℝ) :
    HasFDerivAt (valueAfterStep η r) (dotL (paramTerm η r θ + samplingTerm η r θ)) θ := by
  have hterm : ∀ a, HasFDerivAt (fun w ↦ softmax w a * (r ⬝ᵥ softmax (sampledStep η r w a)))
      (softmax θ a • ((dotL (valueGradient r (sampledStep η r θ a))).comp
          (ContinuousLinearMap.id ℝ (A → ℝ) - (η * r a) • softmaxDeriv θ)) +
        (r ⬝ᵥ softmax (sampledStep η r θ a)) •
          (softmax θ a • (ContinuousLinearMap.proj a - dotL (softmax θ)))) θ := by
    intro a
    have h1 := hasFDerivAt_softmax_apply θ a
    have h2 := (hasFDerivAt_dotProduct_softmax r (sampledStep η r θ a)).comp θ
      (hasFDerivAt_sampledStep η r θ a)
    exact h1.mul h2
  have hsum := HasFDerivAt.fun_sum (u := univ) fun a _ ↦ hterm a
  have hfun : valueAfterStep η r =
      fun w ↦ ∑ a, softmax w a * (r ⬝ᵥ softmax (sampledStep η r w a)) := rfl
  rw [hfun]
  convert hsum using 1
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, dotL_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [dotProduct_add]
  have hP : v ⬝ᵥ paramTerm η r θ = ∑ a, ∑ i, v i * (softmax θ a *
      (valueGradient r (sampledStep η r θ a) i - η * r a * softmax θ i *
        (valueGradient r (sampledStep η r θ a) i -
          softmax θ ⬝ᵥ valueGradient r (sampledStep η r θ a)))) := by
    simp only [dotProduct, paramTerm, mul_sum]
    exact sum_comm
  have hS : v ⬝ᵥ samplingTerm η r θ = ∑ a, ∑ i, v i * (softmax θ a *
      (r ⬝ᵥ softmax (sampledStep η r θ a)) * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i)) := by
    simp only [dotProduct, samplingTerm, mul_sum]
    exact sum_comm
  rw [hP, hS, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  set g := valueGradient r (sampledStep η r θ a)
  set J := r ⬝ᵥ softmax (sampledStep η r θ a)
  set p := softmax θ
  set c := η * r a
  have hδ : ∑ i, v i * (Pi.single a (1 : ℝ) : A → ℝ) i = v a := by
    rw [sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  have hL : ∑ i, v i * (p a * (g i - c * p i * (g i - p ⬝ᵥ g))) +
      ∑ i, v i * (p a * J * ((Pi.single a (1 : ℝ) : A → ℝ) i - p i)) =
      p a * ∑ i, v i * g i - p a * c * ∑ i, v i * p i * g i +
        p a * c * (p ⬝ᵥ g) * ∑ i, v i * p i +
          p a * J * ∑ i, v i * (Pi.single a (1 : ℝ) : A → ℝ) i - p a * J * ∑ i, v i * p i := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hR : p a * (v - c • softmaxDeriv θ v) ⬝ᵥ g + J * (p a * (v a - v ⬝ᵥ p)) =
      p a * ∑ i, v i * g i - p a * c * ∑ i, v i * p i * g i +
        p a * c * (p ⬝ᵥ g) * ∑ i, v i * p i +
          p a * J * v a - p a * J * ∑ i, v i * p i := by
    have e : (v - c • softmaxDeriv θ v) ⬝ᵥ g =
        ∑ i, v i * g i - c * ∑ i, v i * p i * g i + c * (v ⬝ᵥ p) * (p ⬝ᵥ g) := by
      have hi : ∀ i, (v - c • softmaxDeriv θ v) i * g i =
          v i * g i - c * (v i * p i * g i) + c * (v ⬝ᵥ p) * (p i * g i) := fun i ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, softmaxDeriv_apply]
        ring
      rw [dotProduct, sum_congr rfl fun i _ ↦ hi i, sum_add_distrib, sum_sub_distrib, ← mul_sum,
        ← mul_sum]
      rfl
    have eV : v ⬝ᵥ p = ∑ i, v i * p i := rfl
    rw [e, eV]
    ring
  rw [hL, hR, hδ]

/-- **First-order change of the term of the law of the sample.** For a finite set $A$ of arms,
rewards $r : A \to \mathbb{R}$ and preferences $\theta \in \mathbb{R}^A$, with the softmax policy
$\pi_\theta$ and the gradient $\nabla J(\theta)$ of its value, the vector $M \nabla J(\theta)$ with
$M = \sum_a \pi_\theta(a) \, r(a) (e_a - \pi_\theta)(e_a - \pi_\theta)^\top$, that is, with
coordinates $\sum_a \pi_\theta(a) \, r(a) \, \langle e_a - \pi_\theta, \nabla J(\theta) \rangle
(e_a(i) - \pi_\theta(i))$.

Source: introduced here as notation. -/
noncomputable def samplingSlope (r θ : A → ℝ) (i : A) : ℝ :=
  ∑ a, softmax θ a * r a * ((Pi.single a (1 : ℝ) - softmax θ) ⬝ᵥ valueGradient r θ) *
    ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i)

-- The sampled step lies on a line through the starting parameters.
private theorem sampledStep_eq (η : ℝ) (r θ : A → ℝ) (a : A) :
    sampledStep η r θ a = θ + η • (r a • (Pi.single a (1 : ℝ) - softmax θ)) := by
  rw [sampledStep, smul_smul]

-- The step of length `0` stays at the starting parameters.
private theorem sampledStep_zero (r θ : A → ℝ) (a : A) : sampledStep 0 r θ a = θ := by
  simp [sampledStep]

-- Sums of the weights of the softmax against the indicator of an arm.
private theorem sum_softmax_mul_single (θ : A → ℝ) (i : A) :
    ∑ a, softmax θ a * (Pi.single a (1 : ℝ) : A → ℝ) i = softmax θ i := by
  rw [sum_eq_single i (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
  simp

-- The mean step of the policy gradient is the gradient of the value: the case of Dirac reward laws,
-- the step size `1` and the baseline `0` of the gradient-bandit update.
private theorem sum_softmax_mul_step [Nonempty A] (r θ : A → ℝ) (i : A) :
    ∑ a, softmax θ a * (r a * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i)) =
      valueGradient r θ i := by
  obtain ⟨-, h2, h3, -⟩ := SoftmaxBandit.gradientBandit_update r θ 1 0
    (fun a ↦ MeasureTheory.Measure.dirac (r a)) (fun a ↦ MeasureTheory.integrable_dirac (by simp))
    (fun a ↦ by simp)
  have h := h3 i
  rw [h2 i] at h
  simp only [MeasureTheory.integral_dirac, one_mul, sub_zero] at h
  have hJ : r ⬝ᵥ softmax θ = ∑ a, softmax θ a * r a := by
    rw [dotProduct]
    exact sum_congr rfl fun a _ ↦ mul_comm _ _
  rw [valueGradient, hJ, ← h]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [Pi.single_apply, eq_comm]

/-- **For a nonempty finite set of arms and all real rewards, the value after one sampled
policy-gradient step of a softmax policy equals the value for the step size $0$, and its derivative
in the step size at $0$ is the squared norm of the gradient of the value.**

Let $A$ be a finite set of arms, $r : A \to \mathbb{R}$ rewards of any sign, $\theta \in
\mathbb{R}^A$ preferences, $\pi_\theta(b) = e^{\theta_b} / \sum_c e^{\theta_c}$ the softmax policy
and $J(\theta) = \sum_b \pi_\theta(b) r(b)$ its value. For a step size $\eta$ let $\mathcal
L_\eta(\theta) = \sum_a \pi_\theta(a) J(\theta + \eta \, r(a)(e_a - \pi_\theta))$. Then

1. $\mathcal L_0(\theta) = J(\theta)$;
2. $\eta \mapsto \mathcal L_\eta(\theta)$ has the derivative $\|\nabla J(\theta)\|^2 = \sum_i
   \pi_\theta(i)^2 (r(i) - J(\theta))^2$ at $\eta = 0$.

To first order in $\eta$, the value after the step is $J(\theta) + \eta \|\nabla J(\theta)\|^2$.

Source: derived here, with its proof. In substance, item 2 follows from the fact that the mean of
the sampled step is $\nabla J(\theta)$, shown for the gradient-bandit algorithm by R. S. Sutton and
A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press, 2018, Section 2.8. -/
theorem valueAfterStep_small_steps [Nonempty A] (r θ : A → ℝ) :
    valueAfterStep 0 r θ = r ⬝ᵥ softmax θ ∧
    HasDerivAt (fun η ↦ valueAfterStep η r θ) (∑ i, valueGradient r θ i ^ 2) 0 := by
  refine ⟨?_, ?_⟩
  · simp only [valueAfterStep, sampledStep_zero, ← sum_mul, sum_softmax, one_mul]
  · have h : HasDerivAt (fun η : ℝ ↦ ∑ a, softmax θ a *
        (r ⬝ᵥ softmax (θ + η • (r a • (Pi.single a (1 : ℝ) - softmax θ)))))
        (∑ a, softmax θ a * ((r a • (Pi.single a (1 : ℝ) - softmax θ)) ⬝ᵥ valueGradient r θ))
        0 :=
      HasDerivAt.fun_sum fun a _ ↦ (hasDerivAt_line_of_hasFDerivAt (g := valueGradient r θ)
        (hasFDerivAt_dotProduct_softmax r θ) _).const_mul (softmax θ a)
    have hf : (fun η ↦ valueAfterStep η r θ) = fun η ↦ ∑ a, softmax θ a *
        (r ⬝ᵥ softmax (θ + η • (r a • (Pi.single a (1 : ℝ) - softmax θ)))) := by
      funext η
      simp only [valueAfterStep, sampledStep_eq]
    rw [hf]
    refine h.congr_deriv ?_
    symm
    calc ∑ i, valueGradient r θ i ^ 2
        = ∑ i, valueGradient r θ i * ∑ a, softmax θ a *
            (r a * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i)) :=
          sum_congr rfl fun i _ ↦ by rw [sum_softmax_mul_step, sq]
      _ = _ := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [smul_dotProduct, smul_eq_mul, dotProduct, mul_sum, mul_sum]
          exact sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring

/-- **For a nonempty finite set of arms and all real rewards, at step size $0$ the first term of the
gradient of the value after one sampled policy-gradient step of a softmax policy is the gradient
$\nabla J$ of the value and the second term is $0$; the derivative of the second term in the step
size at $0$ is $M \nabla J$, whose inner product with $\nabla J$ is $\sum_a \pi(a) r(a) \langle
e_a - \pi, \nabla J \rangle^2$, nonnegative for nonnegative rewards.**

Let $A$ be a finite set of arms, $r : A \to \mathbb{R}$ rewards of any sign, $\theta \in
\mathbb{R}^A$ preferences, $\pi_\theta(b) = e^{\theta_b} / \sum_c e^{\theta_c}$ the softmax policy
and $J(\theta) = \sum_b \pi_\theta(b) r(b)$ its value. Let $P_\eta$ and $S_\eta$ be the two terms of
the gradient of the value after one sampled step of size $\eta$: $P_\eta$ the change through the
updated parameters, $S_\eta = \sum_a \pi_\theta(a) J(\theta + \eta \, r(a)(e_a - \pi_\theta))(e_a -
\pi_\theta)$ the change through the law of the sample. Let $M = \sum_a \pi_\theta(a) \, r(a) (e_a -
\pi_\theta)(e_a - \pi_\theta)^\top$. Then

1. $P_0 = \nabla J(\theta)$;
2. $S_0 = 0$;
3. for every arm $i$, $\eta \mapsto S_\eta(i)$ has the derivative $(M \nabla J(\theta))(i)$ at $\eta
   = 0$;
4. $\langle \nabla J(\theta), M \nabla J(\theta) \rangle = \sum_a \pi_\theta(a) \, r(a) \langle
   e_a - \pi_\theta, \nabla J(\theta) \rangle^2$;
5. if $r(a) \ge 0$ for every arm $a$, then $\langle \nabla J(\theta), M \nabla J(\theta) \rangle \ge
   0$: for nonnegative rewards the first-order change of the second term has a nonnegative inner
   product with $\nabla J(\theta)$.

Source: derived here, with its proof. -/
theorem samplingTerm_spec [Nonempty A] (r θ : A → ℝ) :
    paramTerm 0 r θ = valueGradient r θ ∧ samplingTerm 0 r θ = 0 ∧
    (∀ i, HasDerivAt (fun η ↦ samplingTerm η r θ i) (samplingSlope r θ i) 0) ∧
    ∑ i, valueGradient r θ i * samplingSlope r θ i =
      ∑ a, softmax θ a * r a * ((Pi.single a (1 : ℝ) - softmax θ) ⬝ᵥ valueGradient r θ) ^ 2 ∧
    ((∀ a, 0 ≤ r a) → 0 ≤ ∑ i, valueGradient r θ i * samplingSlope r θ i) := by
  have hid : ∑ i, valueGradient r θ i * samplingSlope r θ i =
      ∑ a, softmax θ a * r a * ((Pi.single a (1 : ℝ) - softmax θ) ⬝ᵥ valueGradient r θ) ^ 2 := by
    simp only [samplingSlope, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    have e : ∀ C : ℝ, ∑ i, valueGradient r θ i * (C *
        ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i)) =
        C * ((Pi.single a (1 : ℝ) - softmax θ) ⬝ᵥ valueGradient r θ) := fun C ↦ by
      rw [dotProduct, mul_sum]
      exact sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
    rw [e, sq, mul_assoc]
  refine ⟨?_, ?_, fun i ↦ ?_, hid, fun hr ↦ ?_⟩
  · funext i
    simp only [paramTerm, sampledStep_zero, zero_mul, sub_zero, ← sum_mul,
      sum_softmax, one_mul]
  · funext i
    simp only [samplingTerm, sampledStep_zero, Pi.zero_apply]
    have e : ∑ a, softmax θ a * (r ⬝ᵥ softmax θ) * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) =
        (r ⬝ᵥ softmax θ) * (∑ a, softmax θ a * (Pi.single a (1 : ℝ) : A → ℝ) i -
          (∑ a, softmax θ a) * softmax θ i) := by
      rw [sum_mul, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ ↦ by ring
    rw [e, sum_softmax_mul_single, sum_softmax, one_mul, sub_self, mul_zero]
  · have h : HasDerivAt (fun η : ℝ ↦ ∑ a, softmax θ a *
        (r ⬝ᵥ softmax (θ + η • (r a • (Pi.single a (1 : ℝ) - softmax θ)))) *
          ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i))
        (∑ a, softmax θ a * ((r a • (Pi.single a (1 : ℝ) - softmax θ)) ⬝ᵥ valueGradient r θ) *
          ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i)) 0 :=
      HasDerivAt.fun_sum fun a _ ↦
        ((hasDerivAt_line_of_hasFDerivAt (g := valueGradient r θ)
        (hasFDerivAt_dotProduct_softmax r θ) _).const_mul (softmax θ a)).mul_const _
    have hf : (fun η ↦ samplingTerm η r θ i) = fun η ↦ ∑ a, softmax θ a *
        (r ⬝ᵥ softmax (θ + η • (r a • (Pi.single a (1 : ℝ) - softmax θ)))) *
          ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) := by
      funext η
      simp only [samplingTerm, sampledStep_eq]
    rw [hf]
    refine h.congr_deriv (sum_congr rfl fun a _ ↦ ?_)
    rw [smul_dotProduct, smul_eq_mul]
    ring
  · rw [hid]
    exact sum_nonneg fun a _ ↦
      mul_nonneg (mul_nonneg (softmax_pos θ a).le (hr a)) (sq_nonneg _)

/-! ### An example with two arms -/

-- The uniform softmax of the zero preferences on two arms.
private theorem softmax_zero_two (i : Fin 2) : softmax (0 : Fin 2 → ℝ) i = 1 / 2 := by
  simp [softmax]

-- On two arms the second weight is one minus the first.
private theorem softmax_one_two (z : Fin 2 → ℝ) : softmax z 1 = 1 - softmax z 0 := by
  have := sum_softmax z
  rw [Fin.sum_univ_two] at this
  linarith

/-- **For two arms with the rewards $(2, 1)$, the preferences $0$ and the step size $4$, the first
term of the gradient of the value after one sampled policy-gradient step and the full gradient have
opposite signs in the first coordinate.**

Let two arms have the rewards $r = (2, 1)$, let $\theta = 0$, so that $\pi_\theta = (1/2, 1/2)$, and
let $\eta = 4$. Write $p = e^4/(e^4 + e^{-4})$ and $q = e^{-2}/(e^{-2} + e^2)$. In the first
coordinate:

1. the change through the updated parameters is $-(3p(1 - p) + q(1 - q))/2$;
2. the change through the law of the sample is $(p - q)/4$;
3. the first is negative, and their sum, the full gradient of the value after the step, is positive.

Source: derived here, with its proof. -/
theorem paramTerm_opposite_sign :
    let p : ℝ := exp 4 / (exp 4 + exp (-4))
    let q : ℝ := exp (-2) / (exp (-2) + exp 2)
    paramTerm 4 ![2, 1] 0 0 = -(3 * (p * (1 - p)) + q * (1 - q)) / 2 ∧
      samplingTerm 4 ![2, 1] 0 0 = (p - q) / 4 ∧
      paramTerm 4 ![2, 1] 0 0 < 0 ∧ 0 < paramTerm 4 ![2, 1] 0 0 + samplingTerm 4 ![2, 1] 0 0 := by
  intro p q
  set r : Fin 2 → ℝ := ![2, 1]
  have hs0 : sampledStep 4 r 0 0 = ![4, -4] := by
    funext i
    fin_cases i <;> norm_num [sampledStep, r, softmax_zero_two]
  have hs1 : sampledStep 4 r 0 1 = ![-2, 2] := by
    funext i
    fin_cases i <;> norm_num [sampledStep, r, softmax_zero_two]
  have hpdef : softmax (sampledStep 4 r 0 0) 0 = p := by
    rw [hs0]
    simp [softmax, Fin.sum_univ_two, p]
  have hqdef : softmax (sampledStep 4 r 0 1) 0 = q := by
    rw [hs1]
    simp [softmax, Fin.sum_univ_two, q]
  have hP : paramTerm 4 r 0 0 = -(3 * (p * (1 - p)) + q * (1 - q)) / 2 := by
    simp only [paramTerm, valueGradient, Fin.sum_univ_two, dotProduct, softmax_zero_two,
      softmax_one_two (sampledStep 4 r 0 0), softmax_one_two (sampledStep 4 r 0 1), hpdef,
      hqdef, r, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hS : samplingTerm 4 r 0 0 = (p - q) / 4 := by
    simp only [samplingTerm, Fin.sum_univ_two, dotProduct, softmax_zero_two,
      softmax_one_two (sampledStep 4 r 0 0), softmax_one_two (sampledStep 4 r 0 1), hpdef,
      hqdef, r, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp
    ring
  have hF : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
  have hF0 : 0 < exp 2 := exp_pos 2
  have h4 : exp 4 = exp 2 ^ 2 := by rw [← exp_nat_mul]; norm_num
  have hu : 1 - p = 1 / (exp 2 ^ 4 + 1) := by
    simp only [p]
    rw [exp_neg, h4]
    field_simp
    ring
  have hq : q = 1 / (1 + exp 2 ^ 2) := by
    simp only [q]
    rw [exp_neg]
    field_simp
  have hp1 : 0 < 1 - p := by rw [hu]; positivity
  have hp0 : 0 < p := by simp only [p]; positivity
  have hq0 : 0 < q := by rw [hq]; positivity
  have hu' : 1 - p ≤ 1 / 82 := by
    rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hF 4]
  have hq' : q ≤ 1 / 10 := by
    rw [hq, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hF 2]
  have hq1 : 0 < 1 - q := by linarith
  refine ⟨hP, hS, ?_⟩
  rw [hP, hS]
  constructor
  · nlinarith [mul_pos hp0 hp1, mul_pos hq0 hq1]
  · nlinarith [mul_pos hp0 hp1, mul_pos hq0 hq1]

end Cslib.MachineLearning.ValueAfterOneUpdate
