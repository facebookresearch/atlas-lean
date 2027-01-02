/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# The KL-regularized optimum for a binary verifiable reward

Let $Y$ be a finite set of responses, $\pi_{\mathrm{ref}}$ a reference distribution on $Y$, $r$ a
reward with values in $\{0, 1\}$ (a response is correct when $r = 1$), $p$ the probability that
$\pi_{\mathrm{ref}}$ gives to the correct responses, and $\beta > 0$. The KL-regularized optimum
$\pi_\beta$ is the reference distribution tilted by $e^{r/\beta}$ and normalized. For a binary
reward everything about it is explicit in $p$ and $\beta$:

* its normalizer is $1 - p + p e^{1/\beta}$, and it gives the correct responses the probability
  $p e^{1/\beta} / (p e^{1/\beta} + 1 - p)$, so the odds of success are multiplied by
  $e^{1/\beta}$;
* it charges the same responses as $\pi_{\mathrm{ref}}$, and within the correct responses, as
  within the incorrect ones, its conditional law is that of $\pi_{\mathrm{ref}}$;
* the optimal value is $\beta \log(1 - p + p e^{1/\beta})$, and its divergence from
  $\pi_{\mathrm{ref}}$ is explicit;
* when $0 < p < 1$, its probability of success decreases strictly in $\beta$, from the limit $1$
  as $\beta \to 0^+$, where $\pi_\beta$ tends to $\pi_{\mathrm{ref}}$ conditioned on the correct
  responses, to the limit $p$ as $\beta \to \infty$, where $\pi_\beta$ tends to
  $\pi_{\mathrm{ref}}$.

The statements hold at each prompt of a reward on prompts and responses, as the optimum of the
KL-regularized problem is computed prompt by prompt. Where a statement needs no condition on
$\beta$, it holds for every real $\beta$, with $t / 0 = 0$, so that $\beta = 0$ gives
$\pi_0 = \pi_{\mathrm{ref}}$.

## References

* [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
  (not read; unverified)][rafailov2023direct], for the tilted form of the optimum.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards

open Filter Topology MeasureTheory InformationTheory KLRegularizedReward
open scoped ENNReal

variable {X Y : Type*} [Fintype Y]

private theorem sum_toReal_eq_one (q : PMF Y) : ∑ y, (q y).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => q.apply_ne_top y, h, ENNReal.toReal_one]

-- For a binary reward, the probability of the correct responses is the expected reward.
private theorem toReal_toOuterMeasure_eq_sum {r : X × Y → ℝ} (hr : ∀ z, r z = 0 ∨ r z = 1)
    (x : X) (δ : PMF Y) :
    (δ.toOuterMeasure {y | r (x, y) = 1}).toReal = ∑ y, (δ y).toReal * r (x, y) := by
  have hne : ∀ y ∈ Finset.univ, {y | r (x, y) = 1}.indicator δ y ≠ ∞ := fun y _ => by
    unfold Set.indicator
    split_ifs
    · exact δ.apply_ne_top y
    · exact ENNReal.zero_ne_top
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases hr (x, y) with h | h
  · rw [Set.indicator_of_notMem (by simp [h]), h, ENNReal.toReal_zero, mul_zero]
  · rw [Set.indicator_of_mem (by simp [h]), h, mul_one]

-- The probability of a set is at most `1`.
omit [Fintype Y] in
private theorem toReal_toOuterMeasure_le_one (s : Set Y) (δ : PMF Y) :
    (δ.toOuterMeasure s).toReal ≤ 1 := by
  have h : δ.toOuterMeasure s ≤ 1 := (measure_mono (Set.subset_univ s)).trans
    ((δ.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)).le
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

/-- **The normalizer of the KL-regularized optimum for a binary reward.** Let $X$ be a set of
prompts, $Y$ a finite set of responses, $\pi_{\mathrm{ref}}$ a reference policy, a map assigning to
each prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $r : X
\times Y \to \{0, 1\}$ a binary reward. For a prompt $x$, let $p = \pi_{\mathrm{ref}}(\{y : r(x,
y) = 1\} \mid x)$ be the probability of a correct response under $\pi_{\mathrm{ref}}$, and let
$\beta$ be a real number. Then the normalizer $Z(x) = \sum_{y \in Y} \pi_{\mathrm{ref}}(y \mid x)\,
e^{r(x,y)/\beta}$ of the tilted distribution is

$$Z(x) = 1 - p + p\, e^{1/\beta},$$

with $t / 0 = 0$, so that $Z(x) = 1$ when $\beta = 0$.

Source: [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
(not read; unverified)][rafailov2023direct], where, for $\beta > 0$, the normalized tilt of the
reference policy with this normalizer is the optimum of KL-regularized reward maximization; its
value for a binary reward is derived here. -/
theorem partitionFunction_of_binary {r : X × Y → ℝ} (hr : ∀ z, r z = 0 ∨ r z = 1)
    (πref : X → PMF Y) (β : ℝ) (x : X) :
    partitionFunction r πref β x =
      1 - ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal +
        ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal * Real.exp (1 / β) := by
  rw [toReal_toOuterMeasure_eq_sum hr]
  have h : ∀ y, (πref x y).toReal * Real.exp (r (x, y) / β) =
      (πref x y).toReal + (πref x y).toReal * r (x, y) * (Real.exp (1 / β) - 1) := by
    intro y
    rcases hr (x, y) with h | h
    · rw [h, zero_div, Real.exp_zero]
      ring
    · rw [h]
      ring
  unfold partitionFunction
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_toReal_eq_one]
  ring

-- The denominator `p e^{1/β} + 1 - p` is positive.
private theorem denom_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (β : ℝ) :
    0 < p * Real.exp (1 / β) + 1 - p := by
  have he := Real.exp_pos (1 / β)
  rcases hp1.lt_or_eq with h | h
  · nlinarith [mul_nonneg hp0 he.le]
  · rw [h]
    linarith

/-- **The KL-regularized optimum for a binary reward.** Let $X$ be a set of prompts, $Y$ a finite
set of responses, $\pi_{\mathrm{ref}}$ a reference policy, a map assigning to each prompt $x$ a
probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $r : X \times Y \to \{0,
1\}$ a binary reward. For a prompt $x$, let $p = \pi_{\mathrm{ref}}(\{y : r(x, y) = 1\} \mid x)$ be
the probability of a correct response under $\pi_{\mathrm{ref}}$, and let $\beta$ be a real number.
Let $\pi_\beta(\cdot \mid x)$ be the probability mass function on $Y$ proportional to
$\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$, with $t / 0 = 0$, so that $\pi_0 =
\pi_{\mathrm{ref}}$. Then for every response $y$,

$$\pi_\beta(y \mid x) =
  \frac{\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}}{1 - p + p\, e^{1/\beta}}.$$

Source: [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
(not read; unverified)][rafailov2023direct], where, for $\beta > 0$, this normalized tilt of the
reference policy is the optimum of KL-regularized reward maximization; its normalizer for a binary
reward is derived here. -/
theorem optimalPolicy_toReal_of_binary {r : X × Y → ℝ} (hr : ∀ z, r z = 0 ∨ r z = 1)
    (πref : X → PMF Y) (β : ℝ) (x : X) (y : Y) :
    (optimalPolicy r πref β x y).toReal =
      (πref x y).toReal * Real.exp (r (x, y) / β) /
        (1 - ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal +
          ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal * Real.exp (1 / β)) := by
  rw [optimalPolicy_toReal, partitionFunction_of_binary hr]

/-- **Success probability of the KL-regularized optimum for a binary reward.** Let $X$ be a set of
prompts, $Y$ a finite set of responses, $\pi_{\mathrm{ref}}$ a reference policy, a map assigning to
each prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $r : X
\times Y \to \{0, 1\}$ a binary reward. For a prompt $x$, let $p = \pi_{\mathrm{ref}}(\{y : r(x,
y) = 1\} \mid x)$ be the probability of a correct response under $\pi_{\mathrm{ref}}$, let $\beta$
be a real number, and let $\pi_\beta(\cdot \mid x)$ be the probability mass function on $Y$
proportional to $\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$, with $t / 0 = 0$, so that
$\pi_0 = \pi_{\mathrm{ref}}$. Then the probability of a correct response under $\pi_\beta$ is

$$\pi_\beta(\{y : r(x, y) = 1\} \mid x) = \frac{p\, e^{1/\beta}}{p\, e^{1/\beta} + 1 - p}.$$

Source: [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
(not read; unverified)][rafailov2023direct], where, for $\beta > 0$, this normalized tilt of the
reference policy is the optimum of KL-regularized reward maximization; its probability of success
for a binary reward is derived here. -/
theorem success_optimalPolicy {r : X × Y → ℝ} (hr : ∀ z, r z = 0 ∨ r z = 1)
    (πref : X → PMF Y) (β : ℝ) (x : X) :
    ((optimalPolicy r πref β x).toOuterMeasure {y | r (x, y) = 1}).toReal =
      ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal * Real.exp (1 / β) /
        (((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal * Real.exp (1 / β) + 1 -
          ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal) := by
  have hterm : ∀ y, (optimalPolicy r πref β x y).toReal * r (x, y) =
      (πref x y).toReal * r (x, y) * Real.exp (1 / β) / partitionFunction r πref β x := by
    intro y
    rw [optimalPolicy_toReal]
    rcases hr (x, y) with h | h
    · rw [h]
      simp
    · rw [h]
      ring
  rw [toReal_toOuterMeasure_eq_sum hr, Finset.sum_congr rfl fun y _ => hterm y, ← Finset.sum_div,
    ← Finset.sum_mul, ← toReal_toOuterMeasure_eq_sum hr, partitionFunction_of_binary hr]
  ring_nf

/-- **Odds of success of the KL-regularized optimum for a binary reward.** Let $X$ be a set of
prompts, $Y$ a finite set of responses, $\pi_{\mathrm{ref}}$ a reference policy, a map assigning to
each prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $r : X
\times Y \to \{0, 1\}$ a binary reward. For a prompt $x$, let $p = \pi_{\mathrm{ref}}(\{y : r(x,
y) = 1\} \mid x)$ be the probability of a correct response under $\pi_{\mathrm{ref}}$, let $\beta$
be a real number, let $\pi_\beta(\cdot \mid x)$ be the probability mass function on $Y$ proportional
to $\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$, with $t / 0 = 0$, so that $\pi_0 =
\pi_{\mathrm{ref}}$. Let $q = \pi_\beta(\{y : r(x, y) = 1\} \mid x)$. Then

$$\frac{q}{1 - q} = e^{1/\beta}\, \frac{p}{1 - p},$$

with $t / 0 = 0$. When $0 < p < 1$, both sides are odds of success; when $p = 0$ or $p = 1$, both
sides are $0$.

Source: [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
(not read; unverified)][rafailov2023direct], where, for $\beta > 0$, this normalized tilt of the
reference policy is the optimum of KL-regularized reward maximization; the odds for a binary reward
are derived here. -/
theorem odds_optimalPolicy {r : X × Y → ℝ} (hr : ∀ z, r z = 0 ∨ r z = 1)
    (πref : X → PMF Y) (β : ℝ) (x : X) :
    ((optimalPolicy r πref β x).toOuterMeasure {y | r (x, y) = 1}).toReal /
        (1 - ((optimalPolicy r πref β x).toOuterMeasure {y | r (x, y) = 1}).toReal) =
      Real.exp (1 / β) * (((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal /
        (1 - ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal)) := by
  rw [success_optimalPolicy hr]
  set p := ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal
  have hD : p * Real.exp (1 / β) + 1 - p ≠ 0 := (denom_pos ENNReal.toReal_nonneg
    (toReal_toOuterMeasure_le_one {y | r (x, y) = 1} (πref x)) β).ne'
  have h1 : 1 - p * Real.exp (1 / β) / (p * Real.exp (1 / β) + 1 - p) =
      (1 - p) / (p * Real.exp (1 / β) + 1 - p) := by
    field_simp
    ring
  rw [h1, div_div_div_cancel_right₀ hD]
  ring

/-! ### Support and conditional laws, for any reward -/

-- The optimum has the support of the reference policy, for every real β. This is the set form of
-- `optimalPolicy_eq_zero_iff`; main's page on the optimal policy of KL-regularized reward
-- maximization states it for β > 0, so this lemma gets no page of its own.
theorem support_optimalPolicy (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X) :
    (optimalPolicy r πref β x).support = (πref x).support := by
  ext y
  simp only [PMF.mem_support_iff, ne_eq, optimalPolicy_eq_zero_iff]

/-- **Conditional laws of the KL-regularized optimum on sets of equal reward.** Let $X$ be a set of
prompts, $Y$ a finite set of responses, $\pi_{\mathrm{ref}}$ a reference policy, a map assigning to
each prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, $r : X \times
Y \to \mathbb{R}$ a reward and $\beta$ a real number, and let $\pi_\beta(\cdot \mid x)$ be the
probability mass function on $Y$ proportional to $\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$,
with $t / 0 = 0$, so that $\pi_0 = \pi_{\mathrm{ref}}$. Let $x$ be a prompt and $S \subseteq Y$ a
set of responses on which $r(x, \cdot)$ is constant and which contains a response of positive
probability under $\pi_{\mathrm{ref}}(\cdot \mid x)$, hence also under $\pi_\beta(\cdot \mid x)$,
which has the same support. Then the law of $\pi_\beta(\cdot \mid x)$ conditioned on $S$ is the law
of $\pi_{\mathrm{ref}}(\cdot \mid x)$ conditioned on $S$. For a binary reward, this holds for the
set of correct responses and for the set of incorrect responses, whenever $\pi_{\mathrm{ref}}$ gives
it positive probability.

Source: [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
(not read; unverified)][rafailov2023direct], where, for $\beta > 0$, this normalized tilt of the
reference policy is the optimum of KL-regularized reward maximization; the conditional laws are
derived here. -/
theorem filter_optimalPolicy (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X) {s : Set Y}
    {c : ℝ} (hs : ∀ y ∈ s, r (x, y) = c) (h : ∃ y ∈ s, y ∈ (πref x).support) :
    (optimalPolicy r πref β x).filter s (support_optimalPolicy r πref β x ▸ h) =
      (πref x).filter s h := by
  set K := ENNReal.ofReal (Real.exp (c / β) / partitionFunction r πref β x)
  have hK0 : K ≠ 0 := by
    simp only [K, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos (Real.exp_pos _) (partitionFunction_pos r πref β x)
  have hKtop : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hind : s.indicator (optimalPolicy r πref β x) = fun y => s.indicator (πref x) y * K := by
    funext y
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, optimalPolicy, PMF.ofFintype_apply,
        hs y hy, mul_div_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  ext y
  rw [PMF.filter_apply, PMF.filter_apply, hind, ENNReal.tsum_mul_right,
    ENNReal.mul_inv (Or.inr hKtop) (Or.inr hK0)]
  calc s.indicator (πref x) y * K * ((∑' y', s.indicator (πref x) y')⁻¹ * K⁻¹)
      = s.indicator (πref x) y * (∑' y', s.indicator (πref x) y')⁻¹ * (K * K⁻¹) := by ring
    _ = s.indicator (πref x) y * (∑' y', s.indicator (πref x) y')⁻¹ := by
      rw [ENNReal.mul_inv_cancel hK0 hKtop, mul_one]

/-! ### The optimal value and the divergence -/

/-- **Optimal value of KL-regularized reward maximization for a binary reward.** Let $X$ be a set of
prompts, $Y$ a finite set of responses, with a σ-algebra in which every singleton is measurable,
$\pi_{\mathrm{ref}}$ a reference policy, a map assigning to each prompt $x$ a probability mass
function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, $r : X \times Y \to \{0, 1\}$ a binary reward
and $\beta > 0$. For a prompt $x$, let $p = \pi_{\mathrm{ref}}(\{y : r(x, y) = 1\} \mid x)$ be the
probability of a correct response under $\pi_{\mathrm{ref}}$, and for a probability mass function
$\delta$ on $Y$ let $J_x(\delta) = \sum_{y \in Y} \delta(y)\, r(x, y) - \beta\, \mathrm{KL}(\delta
\,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))$, where $\mathrm{KL} \in [0, \infty]$ is the
Kullback–Leibler divergence of the laws on $Y$, in the arithmetic of $[-\infty, \infty]$. Then the
largest value of $J_x$ over all probability mass functions $\delta$ on $Y$ exists and is

$$\beta \log\bigl(1 - p + p\, e^{1/\beta}\bigr),$$

with the natural logarithm.

Source: [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
(not read; unverified)][rafailov2023direct], for the optimum of $J_x$; its value for a binary
reward is derived here. -/
theorem isGreatest_promptObjective_of_binary [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {r : X × Y → ℝ} (hr : ∀ z, r z = 0 ∨ r z = 1) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β)
    (x : X) :
    IsGreatest (Set.range (promptObjective r πref β x))
      ((β * Real.log (1 - ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal +
        ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal * Real.exp (1 / β)) : ℝ) :
          EReal) := by
  rw [← partitionFunction_of_binary hr]
  exact ⟨⟨optimalPolicy r πref β x, (promptObjective_eq_iff r πref hβ x _).2 rfl⟩,
    by rintro _ ⟨δ, rfl⟩; exact promptObjective_le r πref hβ x δ⟩

/-- **Divergence of the KL-regularized optimum from the reference for a binary reward.** Let $X$ be
a set of prompts, $Y$ a finite set of responses, with a σ-algebra in which every singleton is
measurable, $\pi_{\mathrm{ref}}$ a reference policy, a map assigning to each prompt $x$ a
probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $r : X \times Y \to \{0,
1\}$ a binary reward. For a prompt $x$, let $p = \pi_{\mathrm{ref}}(\{y : r(x, y) = 1\} \mid x)$ be
the probability of a correct response under $\pi_{\mathrm{ref}}$, let $\beta$ be a real number, and
let $\pi_\beta(\cdot \mid x)$ be the probability mass function on $Y$ proportional to
$\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$, with $t / 0 = 0$, so that $\pi_0 =
\pi_{\mathrm{ref}}$. Then the Kullback–Leibler divergence of the law of $\pi_\beta(\cdot \mid x)$
from that of $\pi_{\mathrm{ref}}(\cdot \mid x)$ is finite and equal to

$$\mathrm{KL}\bigl(\pi_\beta(\cdot \mid x) \,\big\|\, \pi_{\mathrm{ref}}(\cdot \mid x)\bigr) =
  \frac{p\, e^{1/\beta}}{\beta\,(1 - p + p\, e^{1/\beta})} -
  \log\bigl(1 - p + p\, e^{1/\beta}\bigr),$$

with the natural logarithm and $t / 0 = 0$, so that both sides are $0$ when $\beta = 0$.

Source: [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
(not read; unverified)][rafailov2023direct], where, for $\beta > 0$, this normalized tilt of the
reference policy is the optimum of KL-regularized reward maximization; its divergence for a binary
reward is derived here. -/
theorem klDiv_optimalPolicy_of_binary [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {r : X × Y → ℝ} (hr : ∀ z, r z = 0 ∨ r z = 1) (πref : X → PMF Y) (β : ℝ) (x : X) :
    (klDiv (optimalPolicy r πref β x).toMeasure (πref x).toMeasure : EReal) =
      ((((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal * Real.exp (1 / β) /
          (β * (1 - ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal +
            ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal * Real.exp (1 / β))) -
        Real.log (1 - ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal +
          ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal * Real.exp (1 / β)) : ℝ) :
            EReal) := by
  have hsupp : ∀ y, πref x y = 0 → optimalPolicy r πref β x y = 0 := fun y h =>
    (optimalPolicy_eq_zero_iff r πref β x y).2 h
  have hne : klDiv (optimalPolicy r πref β x).toMeasure (πref x).toMeasure ≠ ⊤ :=
    klDiv_ne_top (toMeasure_absolutelyContinuous hsupp) Integrable.of_finite
  have hZ := partitionFunction_pos r πref β x
  have hterm : ∀ y, (optimalPolicy r πref β x y).toReal *
      Real.log ((optimalPolicy r πref β x y).toReal / (πref x y).toReal) =
      (optimalPolicy r πref β x y).toReal * r (x, y) / β -
        (optimalPolicy r πref β x y).toReal * Real.log (partitionFunction r πref β x) := by
    intro y
    rcases eq_or_ne (πref x y) 0 with h0 | h0
    · rw [(optimalPolicy_eq_zero_iff r πref β x y).2 h0]
      simp
    · have hp : 0 < (πref x y).toReal := ENNReal.toReal_pos h0 (PMF.apply_ne_top _ _)
      have hq : (πref x y).toReal * Real.exp (r (x, y) / β) / partitionFunction r πref β x /
          (πref x y).toReal = Real.exp (r (x, y) / β) / partitionFunction r πref β x := by
        field_simp
      rw [optimalPolicy_toReal, hq, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      ring
  rw [← EReal.coe_ennreal_toReal hne, toReal_klDiv_toMeasure hsupp, EReal.coe_eq_coe_iff,
    Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, sum_toReal_eq_one, ← toReal_toOuterMeasure_eq_sum hr,
    success_optimalPolicy hr, partitionFunction_of_binary hr, div_div]
  ring_nf

/-! ### Dependence on the coefficient -/

/-- **The success probability of the KL-regularized optimum decreases in the coefficient.** Let $X$
be a set of prompts, $Y$ a finite set of responses, $\pi_{\mathrm{ref}}$ a reference policy, a map
assigning to each prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$,
and $r : X \times Y \to \{0, 1\}$ a binary reward. For a prompt $x$, let $p = \pi_{\mathrm{ref}}(\{y
: r(x, y) = 1\} \mid x)$ be the probability of a correct response under $\pi_{\mathrm{ref}}$, and
for $\beta > 0$ let $\pi_\beta(\cdot \mid x)$ be the probability mass function on $Y$ proportional
to $\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$. If $0 < p < 1$, then $\beta \mapsto
\pi_\beta(\{y : r(x, y) = 1\} \mid x)$ is strictly decreasing on $(0, \infty)$.

Source: [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
(not read; unverified)][rafailov2023direct], where, for $\beta > 0$, this normalized tilt of the
reference policy is the optimum of KL-regularized reward maximization; the monotonicity is derived
here. -/
theorem strictAntiOn_success_optimalPolicy {r : X × Y → ℝ} (hr : ∀ z, r z = 0 ∨ r z = 1)
    (πref : X → PMF Y) (x : X)
    (hp0 : 0 < ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal)
    (hp1 : ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal < 1) :
    StrictAntiOn
      (fun β => ((optimalPolicy r πref β x).toOuterMeasure {y | r (x, y) = 1}).toReal)
      (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ _ hlt
  simp only [success_optimalPolicy hr]
  set p := ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal
  have hE : Real.exp (1 / β₂) < Real.exp (1 / β₁) :=
    Real.exp_lt_exp.2 (one_div_lt_one_div_of_lt hβ₁ hlt)
  rw [div_lt_div_iff₀ (denom_pos hp0.le hp1.le β₂) (denom_pos hp0.le hp1.le β₁)]
  nlinarith [mul_pos (mul_pos hp0 (sub_pos.2 hp1)) (sub_pos.2 hE)]

/-- **Success probability of the KL-regularized optimum as the coefficient tends to zero.** Let $X$
be a set of prompts, $Y$ a finite set of responses, $\pi_{\mathrm{ref}}$ a reference policy, a map
assigning to each prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$,
and $r : X \times Y \to \{0, 1\}$ a binary reward. For a prompt $x$, let $p = \pi_{\mathrm{ref}}(\{y
: r(x, y) = 1\} \mid x)$ be the probability of a correct response under $\pi_{\mathrm{ref}}$, and
for $\beta > 0$ let $\pi_\beta(\cdot \mid x)$ be the probability mass function on $Y$ proportional
to $\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$. If $p > 0$, then $\pi_\beta(\{y : r(x, y) =
1\} \mid x) \to 1$ as $\beta \to 0^+$.

Source: [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
(not read; unverified)][rafailov2023direct], where, for $\beta > 0$, this normalized tilt of the
reference policy is the optimum of KL-regularized reward maximization; the limit is derived here. -/
theorem tendsto_success_optimalPolicy_nhdsGT_zero {r : X × Y → ℝ}
    (hr : ∀ z, r z = 0 ∨ r z = 1) (πref : X → PMF Y) (x : X)
    (hp : 0 < ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal) :
    Tendsto (fun β => ((optimalPolicy r πref β x).toOuterMeasure {y | r (x, y) = 1}).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  simp only [success_optimalPolicy hr]
  set p := ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal
  have hp1 : p ≤ 1 := toReal_toOuterMeasure_le_one _ _
  have hE : Tendsto (fun β : ℝ => Real.exp (1 / β)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero
  have hlim : Tendsto (fun β : ℝ => p / (p + (1 - p) * (Real.exp (1 / β))⁻¹)) (𝓝[>] 0)
      (𝓝 (p / (p + (1 - p) * 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul hE.inv_tendsto_atTop))
      (by simpa using hp.ne')
  rw [mul_zero, add_zero, div_self hp.ne'] at hlim
  refine hlim.congr fun β => ?_
  have he := Real.exp_pos (1 / β)
  have hD1 : 0 < p + (1 - p) * (Real.exp (1 / β))⁻¹ := by
    have := mul_nonneg (sub_nonneg.2 hp1) (inv_pos.2 he).le
    linarith
  rw [div_eq_div_iff hD1.ne' (denom_pos hp.le hp1 β).ne']
  field_simp
  ring

/-- **Success probability of the KL-regularized optimum as the coefficient tends to infinity.** Let
$X$ be a set of prompts, $Y$ a finite set of responses, $\pi_{\mathrm{ref}}$ a reference policy, a
map assigning to each prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on
$Y$, and $r : X \times Y \to \{0, 1\}$ a binary reward. For a prompt $x$, let $p =
\pi_{\mathrm{ref}}(\{y : r(x, y) = 1\} \mid x)$ be the probability of a correct response under
$\pi_{\mathrm{ref}}$, and for $\beta > 0$ let $\pi_\beta(\cdot \mid x)$ be the probability mass
function on $Y$ proportional to $\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$. Then
$\pi_\beta(\{y : r(x, y) = 1\} \mid x) \to p$ as $\beta \to \infty$.

Source: [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
(not read; unverified)][rafailov2023direct], where, for $\beta > 0$, this normalized tilt of the
reference policy is the optimum of KL-regularized reward maximization; the limit is derived here. -/
theorem tendsto_success_optimalPolicy_atTop {r : X × Y → ℝ} (hr : ∀ z, r z = 0 ∨ r z = 1)
    (πref : X → PMF Y) (x : X) :
    Tendsto (fun β => ((optimalPolicy r πref β x).toOuterMeasure {y | r (x, y) = 1}).toReal)
      atTop (𝓝 ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal) := by
  simp only [success_optimalPolicy hr]
  set p := ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal
  have hE : Tendsto (fun β : ℝ => Real.exp (1 / β)) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp tendsto_inv_atTop_zero
    rw [Real.exp_zero] at h
    simpa only [one_div, Function.comp_def] using h
  have h : Tendsto (fun β : ℝ => p * Real.exp (1 / β) / (p * Real.exp (1 / β) + 1 - p)) atTop
      (𝓝 (p * 1 / (p * 1 + 1 - p))) :=
    ((tendsto_const_nhds (x := p)).mul hE).div
      ((((tendsto_const_nhds (x := p)).mul hE).add tendsto_const_nhds).sub tendsto_const_nhds)
      (by simp)
  rwa [show p * 1 / (p * 1 + 1 - p) = p by simp] at h

/-- **The KL-regularized optimum as the coefficient tends to infinity.** Let $X$ be a set of
prompts, $Y$ a finite set of responses, $\pi_{\mathrm{ref}}$ a reference policy, a map assigning to
each prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $r : X
\times Y \to \mathbb{R}$ a reward. For $\beta > 0$, let $\pi_\beta(\cdot \mid x)$ be the probability
mass function on $Y$ proportional to $\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$. Then for
every prompt $x$ and response $y$, $\pi_\beta(y \mid x) \to \pi_{\mathrm{ref}}(y \mid x)$ as $\beta
\to \infty$.

Source: [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
(not read; unverified)][rafailov2023direct], where, for $\beta > 0$, this normalized tilt of the
reference policy is the optimum of KL-regularized reward maximization; the limit is derived here. -/
theorem tendsto_optimalPolicy_atTop (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) (y : Y) :
    Tendsto (fun β => (optimalPolicy r πref β x y).toReal) atTop (𝓝 (πref x y).toReal) := by
  have he : ∀ y', Tendsto (fun β : ℝ => Real.exp (r (x, y') / β)) atTop (𝓝 1) := fun y' => by
    have h := (Real.continuous_exp.tendsto 0).comp
      ((tendsto_const_nhds (x := r (x, y'))).div_atTop tendsto_id)
    rw [Real.exp_zero] at h
    simpa only [Function.comp_def, id] using h
  have hZ : Tendsto (fun β => partitionFunction r πref β x) atTop (𝓝 1) := by
    have h := tendsto_finsetSum Finset.univ fun y' _ =>
      (tendsto_const_nhds (x := (πref x y').toReal)).mul (he y')
    simp only [mul_one, sum_toReal_eq_one] at h
    exact h
  have h := ((tendsto_const_nhds (x := (πref x y).toReal)).mul (he y)).div hZ one_ne_zero
  simp only [mul_one, div_one] at h
  refine h.congr fun β => ?_
  rw [optimalPolicy_toReal]
  rfl

/-- **The KL-regularized optimum as the coefficient tends to zero.** Let $X$ be a set of prompts,
$Y$ a finite set of responses, $\pi_{\mathrm{ref}}$ a reference policy, a map assigning to each
prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $r : X \times
Y \to \{0, 1\}$ a binary reward. For $\beta > 0$, let $\pi_\beta(\cdot \mid x)$ be the probability
mass function on $Y$ proportional to $\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$. Let $x$ be a
prompt such that some correct response has positive probability under $\pi_{\mathrm{ref}}(\cdot \mid
x)$. Then for every response $y$, $\pi_\beta(y \mid x)$ tends, as $\beta \to 0^+$, to the
probability of $y$ under $\pi_{\mathrm{ref}}(\cdot \mid x)$ conditioned on the correct responses:
$\pi_{\mathrm{ref}}(y \mid x) / p$ if $y$ is correct, where $p = \pi_{\mathrm{ref}}(\{y' : r(x,
y') = 1\} \mid x)$, and $0$ otherwise.

Source: [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model* (§4, equation (4))
(not read; unverified)][rafailov2023direct], where, for $\beta > 0$, this normalized tilt of the
reference policy is the optimum of KL-regularized reward maximization; the limit is derived here. -/
theorem tendsto_optimalPolicy_nhdsGT_zero {r : X × Y → ℝ} (hr : ∀ z, r z = 0 ∨ r z = 1)
    (πref : X → PMF Y) (x : X) (h : ∃ y ∈ {y | r (x, y) = 1}, y ∈ (πref x).support) (y : Y) :
    Tendsto (fun β => (optimalPolicy r πref β x y).toReal) (𝓝[>] 0)
      (𝓝 ((πref x).filter {y | r (x, y) = 1} h y).toReal) := by
  set p := ((πref x).toOuterMeasure {y | r (x, y) = 1}).toReal with hp_def
  have hp1 : p ≤ 1 := toReal_toOuterMeasure_le_one _ _
  have hp : 0 < p := by
    obtain ⟨y₀, hy₀, hs₀⟩ := h
    rw [hp_def, toReal_toOuterMeasure_eq_sum hr]
    have hnn : ∀ y ∈ Finset.univ, 0 ≤ (πref x y).toReal * r (x, y) := fun y _ =>
      mul_nonneg ENNReal.toReal_nonneg (by rcases hr (x, y) with h | h <;> simp [h])
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn (Finset.mem_univ y₀))
    rw [show r (x, y₀) = 1 from hy₀, mul_one]
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hs₀) (PMF.apply_ne_top _ _)
  have hE : Tendsto (fun β : ℝ => Real.exp (1 / β)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero
  have hfilter : ((πref x).filter {y | r (x, y) = 1} h y).toReal =
      {y | r (x, y) = 1}.indicator (fun y => (πref x y).toReal) y / p := by
    rw [PMF.filter_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ← PMF.toOuterMeasure_apply,
      div_eq_mul_inv]
    congr 1
    unfold Set.indicator
    split_ifs <;> simp
  rw [hfilter]
  simp only [optimalPolicy_toReal_of_binary hr]
  rcases hr (x, y) with hy | hy
  · rw [Set.indicator_of_notMem (by simp [hy]), zero_div, hy]
    simp only [zero_div, Real.exp_zero, mul_one]
    have hden : Tendsto (fun β : ℝ => 1 - p + p * Real.exp (1 / β)) (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_left _ _ (hE.const_mul_atTop hp)
    have h' := (tendsto_const_nhds (x := (πref x y).toReal)).mul hden.inv_tendsto_atTop
    rw [mul_zero] at h'
    exact h'.congr fun β => (div_eq_mul_inv _ _).symm
  · rw [Set.indicator_of_mem (by simp [hy]), hy]
    have hlim : Tendsto (fun β : ℝ => (πref x y).toReal / ((1 - p) * (Real.exp (1 / β))⁻¹ + p))
        (𝓝[>] 0) (𝓝 ((πref x y).toReal / ((1 - p) * 0 + p))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hE.inv_tendsto_atTop |>.add tendsto_const_nhds)
        (by simpa using hp.ne')
    rw [mul_zero, zero_add] at hlim
    refine hlim.congr fun β => ?_
    have he := Real.exp_pos (1 / β)
    have hD1 : 0 < (1 - p) * (Real.exp (1 / β))⁻¹ + p := by
      have := mul_nonneg (sub_nonneg.2 hp1) (inv_pos.2 he).le
      linarith
    have hD2 : 0 < 1 - p + p * Real.exp (1 / β) := by
      have := denom_pos hp.le hp1 β
      linarith
    rw [div_eq_div_iff hD1.ne' hD2.ne']
    field_simp

end Cslib.MachineLearning.VerifiableRewards
