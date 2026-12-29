/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Reinforcement learning with a noisy verifier

A verifier gives each response a verdict, correct or not. A noisy verifier reports a wrong
verdict: it accepts an incorrect response with probability $a$ (false positives) and rejects a
correct one with probability $b$ (false negatives). Its mean verdict on a response is
$\bar r = (1 - a - b)\, r + a$, where $r \in \{0, 1\}$ is the true verdict. So training on the noisy
verdicts rescales the objective and its gradient by $1 - a - b$, and, for KL-regularized reward
maximization, multiplies the temperature by $1/(1 - a - b)$.

## Main definitions and statements

* `noisyReward a b r`: the mean noisy verdict, `1 - b` on correct responses and `a` on the others.
* `sum_noisyReward`: the expected noisy verdict of a policy is `(1 - a - b) J + a`, with `J` its
  success probability.
* `gradient_sum_noisyReward`: its gradient is `(1 - a - b)` times that of the success probability,
  for every family of policies.
* `optimalPolicy_const_mul_add`: rescaling a reward by `c` and adding a function of the prompt
  gives the KL-regularized optimal policy at `β / c`.
* `optimalPolicy_noisyReward`: the KL-regularized optimal policy of the mean noisy verdict is that
  of the true verdict at `β / (1 - a - b)`.

## Implementation notes

The noisy verdict enters only through its conditional mean, the probability that it accepts the
response, so the module defines that mean and no random verdict. Verdicts are booleans, `true`
for correct. Division by zero is zero, as in `optimalPolicy`: at `a + b = 1` the temperature
`β / 0 = 0` gives the reference policy.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards

open KLRegularizedReward Finset
open scoped Gradient

variable {Z Y X : Type*}

/-- **Mean verdict of a noisy verifier.** Let $r$ be a verdict on a set of responses, correct
($r = 1$) or incorrect ($r = 0$), and let $a, b$ be real numbers. For $0 \le a, b \le 1$, a noisy
verifier with false-positive rate $a$ and false-negative rate $b$ accepts a response $z$ with
probability $1 - b$ when $r(z) = 1$ and with probability $a$ when $r(z) = 0$, and its mean verdict
on $z$, the probability that it accepts $z$, is

$$\bar r(z) = \begin{cases} 1 - b & \text{if } r(z) = 1, \\ a & \text{if } r(z) = 0. \end{cases}$$

The same formula defines $\bar r$ for all real $a$ and $b$.

Source: derived here. -/
noncomputable def noisyReward (a b : ℝ) (r : Z → Bool) (z : Z) : ℝ :=
  if r z then 1 - b else a

-- The mean noisy verdict is affine in the true verdict.
theorem noisyReward_eq (a b : ℝ) (r : Z → Bool) (z : Z) :
    noisyReward a b r z = (1 - a - b) * (if r z then 1 else 0) + a := by
  unfold noisyReward
  split_ifs <;> ring

/-! ### The objective and its gradient -/

/-- **Expected reward under a noisy verifier.** Let $Y$ be a finite set of responses, $r$ a verdict
on $Y$, correct ($r = 1$) or incorrect ($r = 0$), and $a, b$ real numbers. Let $\bar r$ be the mean
verdict of the noisy verifier with false-positive rate $a$ and false-negative rate $b$:
$\bar r(y) = 1 - b$ if $r(y) = 1$ and $\bar r(y) = a$ if $r(y) = 0$. For every probability mass
function $\pi$ on $Y$, with success probability $J(\pi) = \sum_{y : r(y) = 1} \pi(y)$,

$$\sum_{y \in Y} \pi(y)\, \bar r(y) = (1 - a - b)\, J(\pi) + a.$$

Source: derived here. -/
theorem sum_noisyReward [Fintype Y] (a b : ℝ) (r : Y → Bool) (π : PMF Y) :
    ∑ y, (π y).toReal * noisyReward a b r y =
      (1 - a - b) * ∑ y, (π y).toReal * (if r y then 1 else 0) + a := by
  have h1 : ∑ y, (π y).toReal = 1 := by
    have h := π.tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun y _ => π.apply_ne_top y, h, ENNReal.toReal_one]
  simp_rw [noisyReward_eq, mul_add, sum_add_distrib, ← sum_mul, h1, one_mul, mul_sum]
  congr 1
  exact sum_congr rfl fun y _ => by ring

/-- **Policy gradient under a noisy verifier.** Let $Y$ be a finite set of responses, $r$ a verdict
on $Y$, correct ($r = 1$) or incorrect ($r = 0$), $a, b$ real numbers and $\bar r$ the mean verdict
of the noisy verifier with false-positive rate $a$ and false-negative rate $b$:
$\bar r(y) = 1 - b$ if $r(y) = 1$ and $\bar r(y) = a$ if $r(y) = 0$. Let $E$ be a real Hilbert
space and $\theta \mapsto \pi_\theta$ a family of probability mass functions on $Y$ indexed by
$E$, with noisy objective $\tilde J(\theta) = \sum_{y} \pi_\theta(y)\, \bar r(y)$ and success
probability $J(\theta) = \sum_{y : r(y) = 1} \pi_\theta(y)$. Then at every $\theta \in E$

$$\nabla \tilde J(\theta) = (1 - a - b)\, \nabla J(\theta),$$

where a gradient is taken to be $0$ at a point where the function is not differentiable; no
differentiability is assumed. So for $a + b < 1$ the noisy gradient points along the true one,
for $a + b = 1$ it vanishes, and for $a + b > 1$ it points the opposite way.

Source: derived here. -/
theorem gradient_sum_noisyReward [Fintype Y] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a b : ℝ) (r : Y → Bool) (p : E → PMF Y) (θ : E) :
    ∇ (fun θ' => ∑ y, (p θ' y).toReal * noisyReward a b r y) θ =
      (1 - a - b) • ∇ (fun θ' => ∑ y, (p θ' y).toReal * (if r y then 1 else 0)) θ := by
  set J : E → ℝ := fun θ' => ∑ y, (p θ' y).toReal * (if r y then 1 else 0) with hJ
  have hf : (fun θ' => ∑ y, (p θ' y).toReal * noisyReward a b r y) =
      fun θ' => ((1 - a - b) • J) θ' + a := by
    funext θ'
    rw [sum_noisyReward, Pi.smul_apply, smul_eq_mul]
  rw [hf, gradient, fderiv_add_const, fderiv_const_smul_field, Pi.smul_apply, map_smul]
  rfl

/-! ### KL-regularized optimal policies -/

/-- **Rescaling a reward changes the temperature of the KL-regularized optimal policy.** Let $X$
be a type of prompts, $Y$ a finite type of responses, $\pi_{\mathrm{ref}}$ a reference policy, a map
assigning to each prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on
$Y$, and $\beta$ a real number. For a reward $r : X \times Y \to \mathbb{R}$ and a temperature
$\tau$, let $\pi_{r, \tau}$ be the KL-regularized optimal policy
$\pi_{r, \tau}(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\tau} / Z(x)$, with $Z(x)$ the
sum of the numerators over $y$ and $t / 0 = 0$, so that $\tau = 0$ gives the reference policy.
For every real $c$ and every function $d$ of the prompt alone, the reward
$(x, y) \mapsto c\, r(x, y) + d(x)$ at temperature $\beta$ has the optimal policy of $r$ at
temperature $\beta / c$:

$$\pi_{c r + d, \beta} = \pi_{r, \beta / c}.$$

Source: derived here. -/
theorem optimalPolicy_const_mul_add [Fintype Y] (c : ℝ) (d : X → ℝ) (r : X × Y → ℝ)
    (πref : X → PMF Y) (β : ℝ) :
    optimalPolicy (fun q => c * r q + d q.1) πref β = optimalPolicy r πref (β / c) := by
  have hset : rewardSetoid X Y (fun q => c * r q + d q.1) (fun q => c * r q) :=
    rewardSetoid_apply.2 ⟨d, fun x y => by ring⟩
  rw [optimalPolicy_eq_of_rewardSetoid hset]
  have hexp : ∀ q : X × Y, c * r q / β = r q / (β / c) := fun q => by
    rw [div_div_eq_mul_div, mul_comm]
  funext x
  ext y
  simp only [optimalPolicy, PMF.ofFintype_apply, partitionFunction, hexp]

/-- **A noisy verifier raises the temperature of the KL-regularized optimal policy.** Let $X$ be
a type of prompts, $Y$ a finite type of responses, $\pi_{\mathrm{ref}}$ a reference policy, a map
assigning to each prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on
$Y$, $r$ a verdict on prompt-response pairs, correct ($r = 1$) or incorrect ($r = 0$), and
$a, b, \beta$ real numbers. Let $\bar r$ be the mean verdict of the noisy verifier with
false-positive rate $a$ and false-negative rate $b$: $\bar r(x, y) = 1 - b$ if $r(x, y) = 1$ and
$\bar r(x, y) = a$ if $r(x, y) = 0$. For a reward $\rho$ and a temperature $\tau$, let
$\pi_{\rho, \tau}$ be the KL-regularized optimal policy
$\pi_{\rho, \tau}(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{\rho(x, y)/\tau} / Z(x)$, with
$Z(x)$ the sum of the numerators over $y$ and $t / 0 = 0$, so that $\tau = 0$ gives the reference
policy. Then

$$\pi_{\bar r, \beta} = \pi_{r, \beta / (1 - a - b)}.$$

For $0 < \beta$ and $0 \le a + b < 1$, training on the noisy verdicts at temperature $\beta$ gives
the optimal policy of the true verdicts at the temperature $\beta / (1 - a - b) \ge \beta$; at
$a + b = 1$ it gives the reference policy.

Source: derived here. -/
theorem optimalPolicy_noisyReward [Fintype Y] (a b : ℝ) (r : X × Y → Bool) (πref : X → PMF Y)
    (β : ℝ) :
    optimalPolicy (noisyReward a b r) πref β =
      optimalPolicy (fun q => if r q then 1 else 0) πref (β / (1 - a - b)) := by
  have h : noisyReward a b r = fun q => (1 - a - b) * (if r q then 1 else 0) + a :=
    funext fun q => noisyReward_eq a b r q
  rw [h]
  exact optimalPolicy_const_mul_add (1 - a - b) (fun _ => a) (fun q => if r q then 1 else 0) πref β

end Cslib.MachineLearning.VerifiableRewards
