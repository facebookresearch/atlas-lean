/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.LeaveOneOutBaseline
import MathlibExt.Probability.FiniteProbability
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rejection-sampling fine-tuning and the optimal constant baseline

Let $\theta \mapsto \pi_\theta(\cdot \mid x)$ be a family of probability mass functions on a finite
set $Y$ of responses to a prompt $x$, indexed by a real Hilbert space, positive and differentiable
at a parameter $\theta$, let $r$ be a reward, $J(\theta) = \sum_y \pi_\theta(y \mid x)\, r(x, y)$
the expected reward, and $g(y) = \nabla_\theta \log \pi_\theta(y \mid x)$ the score.

Rejection-sampling fine-tuning draws responses from the policy, keeps those of reward $1$ and
raises their log-probability. For a reward in $\{0, 1\}$ with success probability
$p = J(\theta) > 0$, the expected score of a kept response is $\nabla_\theta p / p =
\nabla_\theta \log p$, so this update ascends $\log p$ while REINFORCE, whose expected direction
$\mathbb{E}[r\, g]$ is $\nabla_\theta p$, ascends $p$. The same holds for $K \ge 1$ independent
draws whose kept responses are averaged, conditionally on at least one success, which has
probability $1 - (1 - p)^K$.

The single-sample REINFORCE estimator with a constant baseline $b$, $(r(x, y) - b)\, g(y)$, has
mean $\nabla_\theta J$ for every $b$, and its second moment
$\mathbb{E}\|(r - b)\, g\|^2$ is a quadratic in $b$, minimized exactly at
$b^\star = \mathbb{E}[r \|g\|^2] / \mathbb{E}[\|g\|^2]$ when $\mathbb{E}[\|g\|^2] > 0$. The baseline
$b^\star$ differs in general from the expected reward. These statements are derived here.

## Main definitions

* The rejection-sampling fine-tuning update of a group of responses: the average score of the
  responses of reward $1$.
* The optimal constant baseline $b^\star$.
* The score, an undocumented helper.

## Main statements

* The reward-weighted expected score is $\nabla_\theta J / J$, which is $\nabla_\theta \log J$ when
  $J \ne 0$.
* With $K \ge 1$ independent draws and binary rewards, the probability of at least one success and
  the conditional expectation of the update given it.
* The mean, the variance and the second moment of the REINFORCE estimator with a constant baseline,
  and the minimizing baseline.

## Conventions

The gradient is Mathlib's, $\log$ is the natural logarithm with $\log 0 = 0$, and $t^{-1} = 0$ and
$t / 0 = 0$ for $t = 0$. The expectation over $K$ independent draws is the sum over $Y^K$ weighted
by the product of the probabilities of the draws, and a conditional expectation is
$\mathbb{E}[X \mathbf{1}_A] / P(A)$. Responses are indexed from $0$.

## References

* E. Zelikman et al., *STaR: Bootstrapping Reasoning With Reasoning*, 2022 (not read; unverified)
* E. Greensmith, P. L. Bartlett and J. Baxter, *Variance Reduction Techniques for Gradient
  Estimates in Reinforcement Learning*, Journal of Machine Learning Research 5, 2004
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.RejectionSamplingAndBaseline

open Finset InnerProductSpace
open scoped Gradient

variable {E X Y : Type*} {K : ℕ}

/-! ### Rejection-sampling fine-tuning -/

section Update

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Rejection-sampling fine-tuning update.** Let $x$ be a prompt, $y_1, \dots, y_K$ responses with
rewards $r_i = r(x, y_i)$, and $\pi_\theta(y \mid x)$ a real function of a parameter $\theta$ in a
real Hilbert space $E$, standing for a policy. With $N = \sum_i r_i$, the rejection-sampling
fine-tuning update at a parameter $\theta$ is

$$u = \frac{1}{N} \sum_{i=1}^{K} r_i\, \nabla_\theta \log \pi_\theta(y_i \mid x).$$

For rewards in $\{0, 1\}$, $N$ is the number of responses of reward $1$ and $u$ is the average of
their scores $\nabla_\theta \log \pi_\theta(y_i \mid x)$, and $u = 0$ when no response has reward
$1$. Here $\nabla$ is the gradient, taken to be $0$ at a point where the function is not
differentiable, $\log$ is the natural logarithm, with $\log 0 = 0$, and $\frac{1}{N} = 0$ when
$N = 0$. In the formal statement the responses are indexed from $0$.

Source: Background for rejection-sampling fine-tuning: E. Zelikman et al., *STaR: Bootstrapping
Reasoning With Reasoning*, 2022 (not read; unverified). -/
noncomputable def rejectionSamplingUpdate (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X)
    (y : Fin K → Y) (θ : E) : E :=
  (∑ i, r x (y i))⁻¹ • ∑ i, r x (y i) • ∇ (fun θ' => Real.log (π θ' x (y i))) θ

end Update

section Expectation

variable [Fintype Y]

-- Under independent draws with weights `q`, the success-weighted average of `G` over the draws
-- factors through the expectation of `r G`: the factor is the same for every `G`.
theorem sum_prod_smul_inv_sum_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (q r : Y → ℝ)
    (hr : ∀ u, r u = 0 ∨ r u = 1) (G : Y → M) (n : ℕ) :
    ∑ y : Fin (n + 1) → Y, (∏ k, q (y k)) • ((∑ i, r (y i))⁻¹ • ∑ i, r (y i) • G (y i)) =
      (((n : ℝ) + 1) * ∑ z : Fin n → Y, (∏ k, q (z k)) * (1 + ∑ j, r (z j))⁻¹) •
        ∑ u, (q u * r u) • G u := by
  have h1 : ∀ y : Fin (n + 1) → Y,
      (∏ k, q (y k)) • ((∑ i, r (y i))⁻¹ • ∑ i, r (y i) • G (y i)) =
        ∑ i, ((∏ k, q (y k)) * (∑ j, r (y j))⁻¹ * r (y i)) • G (y i) := by
    intro y
    rw [smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, mul_assoc]
  rw [sum_congr rfl fun y _ => h1 y, sum_comm]
  have h2 : ∀ i : Fin (n + 1), ∑ y : Fin (n + 1) → Y,
      ((∏ k, q (y k)) * (∑ j, r (y j))⁻¹ * r (y i)) • G (y i) =
        (∑ z : Fin n → Y, (∏ k, q (z k)) * (1 + ∑ j, r (z j))⁻¹) • ∑ u, (q u * r u) • G u := by
    intro i
    rw [← (Fin.insertNthEquiv (fun _ => Y) i).sum_comp, Fintype.sum_prod_type, smul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ i,
      Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [← sum_smul, smul_smul]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rcases hr u with h | h
    · rw [h]
      ring
    · rw [h]
      ring
  rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  ring_nf

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- The reward-weighted expected score divided by the expected reward is the gradient of the log
-- expected reward. For a reward in {0, 1} it is the expected score given success, and the case
-- K = 1 of the K-draw statement below covers it, so it gets no page of its own.
theorem gradient_log_expectedReward (p : E → X → PMF Y) (r : X → Y → ℝ) (x : X) {θ : E}
    (hpos : ∀ y, 0 < p θ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ) :
    (∑ y, (p θ x y).toReal * r x y)⁻¹ •
        ∑ y, ((p θ x y).toReal * r x y) • ∇ (fun θ' => Real.log (p θ' x y).toReal) θ =
      (∑ y, (p θ x y).toReal * r x y)⁻¹ • ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ ∧
    (∑ y, (p θ x y).toReal * r x y ≠ 0 →
      (∑ y, (p θ x y).toReal * r x y)⁻¹ • ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ =
        ∇ (fun θ' => Real.log (∑ y, (p θ' x y).toReal * r x y)) θ) := by
  refine ⟨by rw [PMF.gradient_sum_toReal_mul (fun θ => p θ x) (r x) hpos hdiff], fun hJ => ?_⟩
  have hJd : DifferentiableAt ℝ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ :=
    DifferentiableAt.fun_sum fun y _ => (hdiff y).mul_const _
  have hg : HasGradientAt (fun θ' => Real.log (∑ y, (p θ' x y).toReal * r x y))
      ((∑ y, (p θ x y).toReal * r x y)⁻¹ •
        ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simp only [map_smulₛₗ, starRingEnd_apply, star_trivial, toDual_gradient]
    exact hJd.hasFDerivAt.log hJ
  exact hg.gradient.symm

open scoped Classical in
/-- **Rejection-sampling fine-tuning ascends the log success probability.** Let $x$ be a prompt, $Y$
a finite type of responses, $E$ a real Hilbert space and $\theta \mapsto \pi_\theta(\cdot \mid x)$ a
family of probability mass functions on $Y$ indexed by $E$, let $r(x, \cdot) : Y \to \{0, 1\}$ be a
binary reward, $K \ge 1$, and $\theta$ a parameter at which $\pi_\theta(y \mid x) > 0$ and
$\theta' \mapsto \pi_{\theta'}(y \mid x)$ is differentiable for every $y \in Y$. Let
$p(\theta) = \sum_y \pi_\theta(y \mid x)\, r(x, y)$ be the success probability. Draw
$y_1, \dots, y_K$ independently from $\pi_\theta(\cdot \mid x)$, let $N = \sum_i r(x, y_i)$ be the
number of successes, $A$ the event $N \ge 1$, and
$u = \frac{1}{N} \sum_i r(x, y_i)\, \nabla_\theta \log \pi_\theta(y_i \mid x)$ the
rejection-sampling fine-tuning update, the average score of the successful responses. Then:

1. $P(A) = 1 - (1 - p(\theta))^K$;
2. the conditional expectation of $u$ given $A$, written $\mathbb{E}[u\, \mathbf{1}_A] / P(A)$, is
   $\frac{1}{p(\theta)}\, \nabla_\theta p(\theta)$;
3. if $p(\theta) \ne 0$, this conditional expectation is $\nabla_\theta \log p(\theta)$.

The expectations are sums over all $(y_1, \dots, y_K) \in Y^K$ weighted by
$\prod_i \pi_\theta(y_i \mid x)$, $\log$ is the natural logarithm, $\frac{1}{N} = 0$ when $N = 0$,
and a quotient by $0$ is $0$, so the second statement holds with both sides $0$ when
$p(\theta) = 0$. In the formal statement the responses are indexed from $0$.

Source: derived here. Background for rejection-sampling fine-tuning: E. Zelikman et al., *STaR:
Bootstrapping Reasoning With Reasoning*, 2022 (not read; unverified). -/
theorem rejectionSamplingUpdate_conditionalExpectation (p : E → X → PMF Y) (r : X → Y → ℝ)
    (x : X) {θ : E} (hK : 1 ≤ K) (hr : ∀ y, r x y = 0 ∨ r x y = 1) (hpos : ∀ y, 0 < p θ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ) :
    ∑ y : Fin K → Y, (∏ i, (p θ x (y i)).toReal) * (if ∑ i, r x (y i) = 0 then 0 else 1) =
      1 - (1 - ∑ y, (p θ x y).toReal * r x y) ^ K ∧
    (∑ y : Fin K → Y, (∏ i, (p θ x (y i)).toReal) * (if ∑ i, r x (y i) = 0 then 0 else 1))⁻¹ •
        ∑ y : Fin K → Y, (∏ i, (p θ x (y i)).toReal) •
          rejectionSamplingUpdate (fun θ x y => (p θ x y).toReal) r x y θ =
      (∑ y, (p θ x y).toReal * r x y)⁻¹ • ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ ∧
    (∑ y, (p θ x y).toReal * r x y ≠ 0 →
      (∑ y : Fin K → Y, (∏ i, (p θ x (y i)).toReal) *
          (if ∑ i, r x (y i) = 0 then 0 else 1))⁻¹ •
        ∑ y : Fin K → Y, (∏ i, (p θ x (y i)).toReal) •
          rejectionSamplingUpdate (fun θ x y => (p θ x y).toReal) r x y θ =
        ∇ (fun θ' => Real.log (∑ y, (p θ' x y).toReal * r x y)) θ) := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have hq1 : ∑ z, (p θ x z).toReal = 1 :=
    MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one (p θ x)
  have hq0 : ∀ z, 0 ≤ (p θ x z).toReal := fun z => ENNReal.toReal_nonneg
  have hr0 : ∀ z, 0 ≤ r x z := fun z => by rcases hr z with h | h <;> simp [h]
  obtain ⟨J, hJ⟩ : ∃ J, J = ∑ y, (p θ x y).toReal * r x y := ⟨_, rfl⟩
  rw [← hJ]
  have hJ0 : 0 ≤ J := by
    rw [hJ]
    exact sum_nonneg fun z _ => mul_nonneg (hq0 z) (hr0 z)
  have hJ1 : J ≤ 1 := by
    rw [hJ, ← hq1]
    exact sum_le_sum fun z _ => by rcases hr z with h | h <;> simp [h, hq0 z]
  -- Under independent draws, a product over the draws has the product of the means as mean.
  have hfact : ∀ h : Y → ℝ, ∑ y : Fin (n + 1) → Y, (∏ k, (p θ x (y k)).toReal) * ∏ k, h (y k) =
      (∑ u, (p θ x u).toReal * h u) ^ (n + 1) := fun h => by
    rw [← Fin.prod_const, Fintype.prod_sum]
    exact sum_congr rfl fun y _ => (prod_mul_distrib).symm
  -- The indicator of at least one success.
  have hind : ∀ y : Fin (n + 1) → Y,
      (if ∑ i, r x (y i) = 0 then (0 : ℝ) else 1) = 1 - ∏ i, (1 - r x (y i)) := by
    intro y
    split_ifs with h
    · have hall : ∀ i, r x (y i) = 0 :=
        fun i => (sum_eq_zero_iff_of_nonneg fun i _ => hr0 (y i)).1 h i (mem_univ i)
      simp [hall]
    · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
      have hi1 : r x (y i) = 1 := (hr (y i)).resolve_left hi
      rw [prod_eq_zero (mem_univ i) (by rw [hi1]; ring), sub_zero]
  have hP : ∑ y : Fin (n + 1) → Y, (∏ i, (p θ x (y i)).toReal) *
      (if ∑ i, r x (y i) = 0 then 0 else 1) = 1 - (1 - J) ^ (n + 1) := by
    have h1 := hfact fun _ => 1
    simp only [prod_const_one, mul_one, hq1, one_pow] at h1
    have h2 := hfact fun z => 1 - r x z
    have hJ' : ∑ u, (p θ x u).toReal * (1 - r x u) = 1 - J := by
      rw [hJ]
      simp only [mul_sub, mul_one, sum_sub_distrib, hq1]
    rw [hJ'] at h2
    simp only [hind, mul_sub, mul_one, sum_sub_distrib, h1, h2]
  -- The common factor of the success-weighted averages.
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ z : Fin n → Y, (∏ k, (p θ x (z k)).toReal) *
      (1 + ∑ j, r x (z j))⁻¹ := ⟨_, rfl⟩
  have hscalar := sum_prod_smul_inv_sum_smul (fun z => (p θ x z).toReal) (r x) hr
    (fun _ => (1 : ℝ)) n
  rw [← hc] at hscalar
  simp only [smul_eq_mul, mul_one] at hscalar
  rw [← hJ] at hscalar
  have hPc : ∑ y : Fin (n + 1) → Y, (∏ i, (p θ x (y i)).toReal) *
      (if ∑ i, r x (y i) = 0 then 0 else 1) = ((n : ℝ) + 1) * c * J := by
    rw [← hscalar]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [h, inv_zero, zero_mul]
    · rw [inv_mul_cancel₀ h]
  have hvec := sum_prod_smul_inv_sum_smul (fun z => (p θ x z).toReal) (r x) hr
    (fun u => ∇ (fun θ' => Real.log (p θ' x u).toReal) θ) n
  rw [← hc] at hvec
  have hgrad := PMF.gradient_sum_toReal_mul (fun θ => p θ x) (r x) hpos hdiff
  have hU : ∑ y : Fin (n + 1) → Y, (∏ i, (p θ x (y i)).toReal) •
      rejectionSamplingUpdate (fun θ x y => (p θ x y).toReal) r x y θ =
        (((n : ℝ) + 1) * c) • ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ := by
    rw [hgrad]
    exact hvec
  have hmain : (∑ y : Fin (n + 1) → Y, (∏ i, (p θ x (y i)).toReal) *
      (if ∑ i, r x (y i) = 0 then 0 else 1))⁻¹ •
        ∑ y : Fin (n + 1) → Y, (∏ i, (p θ x (y i)).toReal) •
          rejectionSamplingUpdate (fun θ x y => (p θ x y).toReal) r x y θ =
      J⁻¹ • ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ := by
    rw [hU, hPc]
    rcases eq_or_ne J 0 with hJz | hJz
    · rw [hJz]
      simp
    · have hJpos : 0 < J := lt_of_le_of_ne hJ0 (Ne.symm hJz)
      have hPpos : 0 < 1 - (1 - J) ^ (n + 1) := by
        have : (1 - J) ^ (n + 1) < 1 :=
          pow_lt_one₀ (by linarith) (by linarith) (Nat.succ_ne_zero n)
        linarith
      have hcz : ((n : ℝ) + 1) * c ≠ 0 := by
        intro h0
        have := hPc.symm.trans hP
        rw [h0, zero_mul] at this
        linarith
      rw [smul_smul]
      congr 1
      rw [mul_inv, mul_comm (((n : ℝ) + 1) * c)⁻¹ J⁻¹, mul_assoc, inv_mul_cancel₀ hcz, mul_one]
  refine ⟨hP, hmain, fun hJz => ?_⟩
  rw [hmain]
  have h := (gradient_log_expectedReward p r x hpos hdiff).2
  rw [← hJ] at h
  exact h hJz

end Expectation

/-! ### The optimal constant baseline -/

section Baseline

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype Y]

/- The score `∇_θ log π_θ(y | x)` of the response `y` at the parameter `θ`. -/
@[nolint docBlame]
noncomputable def score (p : E → X → PMF Y) (x : X) (θ : E) (y : Y) : E :=
  ∇ (fun θ' => Real.log (p θ' x y).toReal) θ

/-- **Optimal constant baseline.** Let $x$ be a prompt, $Y$ a finite type of responses, $E$ a real
Hilbert space and $\theta \mapsto \pi_\theta(\cdot \mid x)$ a family of probability mass functions
on $Y$ indexed by $E$, let $r(x, \cdot) : Y \to \mathbb{R}$ be a reward, and let
$g(y) = \nabla_\theta \log \pi_\theta(y \mid x)$ be the score at a parameter $\theta$. The optimal
constant baseline at $\theta$ is

$$b^\star = \frac{\sum_{y} \pi_\theta(y \mid x)\, r(x, y)\, \|g(y)\|^2}
  {\sum_{y} \pi_\theta(y \mid x)\, \|g(y)\|^2},$$

the ratio of $\mathbb{E}[r\, \|g\|^2]$ to $\mathbb{E}[\|g\|^2]$ under $\pi_\theta(\cdot \mid x)$.
Here $\nabla$ is the gradient, taken to be $0$ at a point where the function is not differentiable,
$\log$ is the natural logarithm, with $\log 0 = 0$, and a quotient by $0$ is $0$.

Source: Background for baselines in policy-gradient estimates: E. Greensmith, P. L. Bartlett and
J. Baxter, *Variance Reduction Techniques for Gradient Estimates in Reinforcement Learning*,
Journal of Machine Learning Research 5, 2004 (not read; unverified). -/
noncomputable def optimalBaseline (p : E → X → PMF Y) (r : X → Y → ℝ) (x : X) (θ : E) : ℝ :=
  (∑ y, (p θ x y).toReal * r x y * ‖score p x θ y‖ ^ 2) /
    ∑ y, (p θ x y).toReal * ‖score p x θ y‖ ^ 2

/-- **The optimal constant baseline minimizes the variance of REINFORCE.** Let $x$ be a prompt,
$Y$ a finite type of responses, $E$ a real Hilbert space and $\theta \mapsto \pi_\theta(\cdot \mid
x)$ a family of probability mass functions on $Y$ indexed by $E$, let $r(x, \cdot) : Y \to
\mathbb{R}$ be a reward, and let $\theta$ be a parameter at which $\pi_\theta(y \mid x) > 0$ and
$\theta' \mapsto \pi_{\theta'}(y \mid x)$ is differentiable for every $y \in Y$. Write
$g(y) = \nabla_\theta \log \pi_\theta(y \mid x)$ for the score,
$J(\theta) = \sum_y \pi_\theta(y \mid x)\, r(x, y)$ for the expected reward, and, for a real
baseline $b$,
$M(b) = \sum_y \pi_\theta(y \mid x)\, \|(r(x, y) - b)\, g(y)\|^2$ for the second moment of the
REINFORCE estimator $(r(x, y) - b)\, g(y)$ with $y \sim \pi_\theta(\cdot \mid x)$. Let
$A = \sum_y \pi_\theta(y \mid x)\, r(x, y)^2 \|g(y)\|^2$,
$B = \sum_y \pi_\theta(y \mid x)\, r(x, y) \|g(y)\|^2$,
$C = \sum_y \pi_\theta(y \mid x)\, \|g(y)\|^2$, and $b^\star = B / C$. Then:

1. for every $b$, the estimator has mean
   $\sum_y \pi_\theta(y \mid x)\, (r(x, y) - b)\, g(y) = \nabla_\theta J(\theta)$;
2. for every $b$, its variance
   $\sum_y \pi_\theta(y \mid x)\, \|(r(x, y) - b)\, g(y) - \nabla_\theta J(\theta)\|^2$ is
   $M(b) - \|\nabla_\theta J(\theta)\|^2$;
3. if $C > 0$, then $M(b) = M(b^\star) + C\, (b - b^\star)^2$ for every $b$, so
   $M(b^\star) \le M(b)$ with equality exactly when $b = b^\star$, and
   $M(b^\star) = A - B^2 / C$.

So $b^\star$ is the unique constant baseline of least variance. Here $\nabla$ is the gradient and
$\log$ the natural logarithm.

Source: derived here. Background for baselines in policy-gradient estimates: E. Greensmith,
P. L. Bartlett and J. Baxter, *Variance Reduction Techniques for Gradient Estimates in
Reinforcement Learning*, Journal of Machine Learning Research 5, 2004 (not read; unverified). -/
theorem optimalBaseline_spec (p : E → X → PMF Y) (r : X → Y → ℝ) (x : X) {θ : E}
    (hpos : ∀ y, 0 < p θ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ) :
    (∀ b : ℝ, ∑ y, (p θ x y).toReal • ((r x y - b) • score p x θ y) =
      ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ) ∧
    (∀ b : ℝ, ∑ y, (p θ x y).toReal *
        ‖(r x y - b) • score p x θ y - ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ‖ ^ 2 =
      ∑ y, (p θ x y).toReal * ‖(r x y - b) • score p x θ y‖ ^ 2 -
        ‖∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ‖ ^ 2) ∧
    (0 < ∑ y, (p θ x y).toReal * ‖score p x θ y‖ ^ 2 →
      (∀ b : ℝ, ∑ y, (p θ x y).toReal * ‖(r x y - b) • score p x θ y‖ ^ 2 =
        ∑ y, (p θ x y).toReal * ‖(r x y - optimalBaseline p r x θ) • score p x θ y‖ ^ 2 +
          (∑ y, (p θ x y).toReal * ‖score p x θ y‖ ^ 2) * (b - optimalBaseline p r x θ) ^ 2) ∧
      (∀ b : ℝ,
        ∑ y, (p θ x y).toReal * ‖(r x y - optimalBaseline p r x θ) • score p x θ y‖ ^ 2 ≤
          ∑ y, (p θ x y).toReal * ‖(r x y - b) • score p x θ y‖ ^ 2 ∧
        (∑ y, (p θ x y).toReal * ‖(r x y - b) • score p x θ y‖ ^ 2 =
            ∑ y, (p θ x y).toReal * ‖(r x y - optimalBaseline p r x θ) • score p x θ y‖ ^ 2 ↔
          b = optimalBaseline p r x θ)) ∧
      ∑ y, (p θ x y).toReal * ‖(r x y - optimalBaseline p r x θ) • score p x θ y‖ ^ 2 =
        ∑ y, (p θ x y).toReal * r x y ^ 2 * ‖score p x θ y‖ ^ 2 -
          (∑ y, (p θ x y).toReal * r x y * ‖score p x θ y‖ ^ 2) ^ 2 /
            ∑ y, (p θ x y).toReal * ‖score p x θ y‖ ^ 2) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ := ⟨_, rfl⟩
  rw [← hm]
  have hq1 : ∑ z, (p θ x z).toReal = 1 :=
    MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one (p θ x)
  have hscore : ∑ y, (p θ x y).toReal • score p x θ y = 0 :=
    PMF.sum_toReal_smul_gradient_log_eq_zero (fun θ => p θ x) hpos hdiff
  have hgrad : m = ∑ y, ((p θ x y).toReal * r x y) • score p x θ y := by
    rw [hm]
    exact PMF.gradient_sum_toReal_mul (fun θ => p θ x) (r x) hpos hdiff
  -- The mean of the estimator.
  have hmean : ∀ b : ℝ, ∑ y, (p θ x y).toReal • ((r x y - b) • score p x θ y) = m := by
    intro b
    have : ∀ y, (p θ x y).toReal • ((r x y - b) • score p x θ y) =
        ((p θ x y).toReal * r x y) • score p x θ y -
          b • ((p θ x y).toReal • score p x θ y) := fun y => by
      rw [sub_smul, smul_sub, smul_smul, smul_comm b ((p θ x y).toReal)]
    rw [sum_congr rfl fun y _ => this y, sum_sub_distrib, ← smul_sum, hscore, smul_zero,
      sub_zero, hgrad]
  refine ⟨hmean, fun b => ?_, fun hC => ?_⟩
  · -- The variance is the second moment minus the squared mean.
    have hexp : ∀ y, (p θ x y).toReal * ‖(r x y - b) • score p x θ y - m‖ ^ 2 =
        (p θ x y).toReal * ‖(r x y - b) • score p x θ y‖ ^ 2 -
          2 * inner ℝ ((p θ x y).toReal • ((r x y - b) • score p x θ y)) m +
          (p θ x y).toReal * ‖m‖ ^ 2 := fun y => by
      simp only [norm_sub_sq_real, real_inner_smul_left]
      ring
    rw [sum_congr rfl fun y _ => hexp y, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← sum_inner, hmean b, ← sum_mul, hq1, real_inner_self_eq_norm_sq]
    ring
  · -- The second moment is a quadratic in the baseline.
    obtain ⟨C, hCdef⟩ : ∃ C, C = ∑ y, (p θ x y).toReal * ‖score p x θ y‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B, B = ∑ y, (p θ x y).toReal * r x y * ‖score p x θ y‖ ^ 2 :=
      ⟨_, rfl⟩
    obtain ⟨A, hAdef⟩ : ∃ A, A = ∑ y, (p θ x y).toReal * r x y ^ 2 * ‖score p x θ y‖ ^ 2 :=
      ⟨_, rfl⟩
    have hb : optimalBaseline p r x θ = B / C := by
      rw [hBdef, hCdef]
      rfl
    rw [← hCdef] at hC ⊢
    rw [← hAdef, ← hBdef, hb]
    have hquad : ∀ b : ℝ, ∑ y, (p θ x y).toReal * ‖(r x y - b) • score p x θ y‖ ^ 2 =
        A - 2 * b * B + b ^ 2 * C := by
      intro b
      have : ∀ y, (p θ x y).toReal * ‖(r x y - b) • score p x θ y‖ ^ 2 =
          (p θ x y).toReal * r x y ^ 2 * ‖score p x θ y‖ ^ 2 -
            2 * b * ((p θ x y).toReal * r x y * ‖score p x θ y‖ ^ 2) +
            b ^ 2 * ((p θ x y).toReal * ‖score p x θ y‖ ^ 2) := fun y => by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      rw [sum_congr rfl fun y _ => this y, sum_add_distrib, sum_sub_distrib, ← mul_sum,
        ← mul_sum, hAdef, hBdef, hCdef]
    have hC0 : C ≠ 0 := hC.ne'
    have hid : ∀ b : ℝ, ∑ y, (p θ x y).toReal * ‖(r x y - b) • score p x θ y‖ ^ 2 =
        ∑ y, (p θ x y).toReal * ‖(r x y - B / C) • score p x θ y‖ ^ 2 +
          C * (b - B / C) ^ 2 := by
      intro b
      rw [hquad, hquad]
      field_simp
      ring
    refine ⟨hid, fun b => ⟨?_, ?_⟩, ?_⟩
    · rw [hid b]
      have := mul_nonneg hC.le (sq_nonneg (b - B / C))
      linarith
    · rw [hid b]
      constructor
      · intro h
        have h0 : C * (b - B / C) ^ 2 = 0 := by linarith
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact absurd h1 hC0
        · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
      · intro h
        rw [h, sub_self]
        ring
    · rw [hquad]
      field_simp
      ring

end Baseline

end Cslib.MachineLearning.RejectionSamplingAndBaseline
