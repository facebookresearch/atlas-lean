/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import CSLibExt.MachineLearning.PsiPreferenceOptimization
import MathlibExt.Probability.FiniteProbability

/-!
# Identity preference optimization losses

Identity preference optimization (IPO) fits a policy $\pi$ to preferences between responses by
regressing the gap between its log-likelihood ratios and those of a reference policy,

$$
h_\pi(y, y') = \log \frac{\pi(y)\, \pi_{\mathrm{ref}}(y')}{\pi(y')\, \pi_{\mathrm{ref}}(y)},
$$

onto a target built from real preference weights. Three losses do this: the root-finding loss, whose
target is the scaled difference of the total preference weights $p(y \succ \mu)$ of the two
responses over the behavior policy $\mu$; the population loss, which for weights in $[0,1]$ is the
expectation over a Bernoulli preference sample; and the sampled loss, whose target is the constant
$1/(2\tau)$ on recorded comparisons. Why may one minimize a loss built from samples when the
root-finding loss is the one whose zero is the optimal policy?

* `logRatioGap`: the gap $h_\pi(y, y')$, and `logRatioGap_eq_sub`: where the probabilities are
  positive, it is a difference of log-likelihood ratios.
* `rootFindingLoss`, `populationLoss`, `sampledLoss`: the three losses.
* `logRatioGap_optimalPolicy`, `rootFindingLoss_optimalPolicy`: the gap of a tilted policy is the
  scaled difference of the rewards, so the root-finding loss vanishes at the tilted total-preference
  policy; when $\tau > 0$, this policy maximizes the IPO objective.
* `symmetrized_eq_sampledLoss_add`: the two preference samples of each recorded comparison give
  the sampled loss plus $1/(4\tau^2)$.
* `populationLoss_eq_rootFindingLoss_add`: for complementary preferences,
  $p(y' \succ y) = 1 - p(y \succ y')$, and policies positive on the support of $\mu$, the
  population loss is the root-finding loss plus a constant that does not depend on the policy.

**Reading.** The two targets have different conditional means given the pair of responses, so the
two losses differ term by term; their difference is linear in the log-ratios, and complementarity
makes its average over two independent responses vanish.

## Conventions

As in `CSLibExt.MachineLearning.PsiPreferenceOptimization`, every object carries the prompt $x$,
which the source suppresses, and policies are maps from prompts to probability mass
functions. The losses at a prompt take a probability mass function $\delta$ on the responses, the
policy at that prompt. Values are real numbers with $\log 0 = 0$ and $a / 0 = 0$.

## References

* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.IdentityPreferenceOptimization

open Finset PsiPreferenceOptimization

variable {X Y : Type*} [Fintype Y]

/-- **The log-ratio gap of a policy.** Let $X$ be a type of prompts, $Y$ a finite type of
responses, $\pi_{\mathrm{ref}}$ a reference policy, assigning to each prompt $x$ a probability mass
function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $\delta$ a probability mass function on $Y$,
the policy at the prompt $x$. For responses $y$ and $y'$,

$$
h_\delta(y, y') = \log \frac{\delta(y)\, \pi_{\mathrm{ref}}(y' \mid x)}{\delta(y')\,
\pi_{\mathrm{ref}}(y \mid x)},
$$

with $\log 0 = 0$ and $a / 0 = 0$; where the four probabilities are positive, this is the
difference of the log-likelihood ratios $\log(\delta(y)/\pi_{\mathrm{ref}}(y \mid x))$ and
$\log(\delta(y')/\pi_{\mathrm{ref}}(y' \mid x))$.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos,
*A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, in
substance. -/
noncomputable def logRatioGap (πref : X → PMF Y) (x : X) (δ : PMF Y) (y y' : Y) : ℝ :=
  Real.log ((δ y).toReal * (πref x y').toReal / ((δ y').toReal * (πref x y).toReal))

/-- **The IPO root-finding loss.** Let $X$ be a type of prompts, $Y$ a finite type of responses,
$p(x, y, y')$ real preference weights, $\mu$ a behavior policy and $\pi_{\mathrm{ref}}$ a
reference policy, assigning to each prompt a probability mass function on $Y$, and $\tau$ a real
number. When the weights lie in $[0,1]$, $p(x,y,y')$ is the probability that $y$ is preferred to
$y'$ at the prompt $x$. With the total preference
$p(y \succ \mu) = \sum_{y'} \mu(y' \mid x)\, p(x, y, y')$ and the log-ratio gap $h_\delta$, the
root-finding loss of a probability mass function $\delta$ on $Y$ at the prompt $x$ is

$$
L(\delta) = \sum_{y, y' \in Y} \mu(y \mid x)\, \mu(y' \mid x) \Bigl(h_\delta(y, y') -
\frac{p(y \succ \mu) - p(y' \succ \mu)}{\tau}\Bigr)^2,
$$

the expectation over independent responses $y, y'$ drawn from $\mu(\cdot \mid x)$, with
$a / 0 = 0$.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos,
*A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, in
substance. -/
noncomputable def rootFindingLoss (p : X → Y → Y → ℝ) (μ πref : X → PMF Y) (τ : ℝ) (x : X)
    (δ : PMF Y) : ℝ :=
  ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
    (logRatioGap πref x δ y y' - (totalPreference p μ (x, y) - totalPreference p μ (x, y')) / τ) ^ 2

/-- **The population IPO loss.** Let $X$, $Y$, $p$, $\mu$, $\pi_{\mathrm{ref}}$ and $\tau$ be as for
the root-finding loss. For real preference weights $p(x,y,y')$, define the population loss of a
probability mass function $\delta$ on $Y$ at the prompt $x$ by the following algebraic expression.
When the weights lie in $[0,1]$, draw independent responses $y,y'$ from $\mu(\cdot \mid x)$ and,
given them, a Bernoulli preference sample $I(y,y')$ with mean $p(x,y,y')$; then this expression is
the expectation of $(h_\delta(y,y') - I(y,y')/\tau)^2$:

$$
\sum_{y, y' \in Y} \mu(y \mid x)\, \mu(y' \mid x) \Bigl(p(x, y, y') \Bigl(h_\delta(y, y') -
\frac{1}{\tau}\Bigr)^2 + \bigl(1 - p(x, y, y')\bigr)\, h_\delta(y, y')^2\Bigr),
$$

with $a / 0 = 0$.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos,
*A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, in
substance. -/
noncomputable def populationLoss (p : X → Y → Y → ℝ) (μ πref : X → PMF Y) (τ : ℝ) (x : X)
    (δ : PMF Y) : ℝ :=
  ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
    (p x y y' * (logRatioGap πref x δ y y' - 1 / τ) ^ 2 +
      (1 - p x y y') * logRatioGap πref x δ y y' ^ 2)

/-- **The sampled IPO loss.** Let $X$ be a type of prompts, $Y$ a finite type of responses,
$\pi_{\mathrm{ref}}$ and $\pi$ a reference policy and a policy, assigning to each prompt a
probability mass function on $Y$, and $\tau$ a real number. For a dataset of $N$ comparisons
$(x_i, y_{w,i}, y_{l,i})$, at the prompt $x_i$ the response $y_{w,i}$ preferred to $y_{l,i}$, the
sampled loss is the average

$$
\frac{1}{N} \sum_{i=1}^{N} \Bigl(h_{\pi(\cdot \mid x_i)}(y_{w,i}, y_{l,i}) -
\frac{1}{2\tau}\Bigr)^2,
$$

where the log-ratio gap is taken at the prompt $x_i$, with $a / 0 = 0$; it is $0$ for the empty
dataset. Some editions of the source print $\tau$ times this loss, which has the same minimizers
for $\tau > 0$.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos,
*A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, in
substance. -/
noncomputable def sampledLoss {N : ℕ} (πref π : X → PMF Y) (τ : ℝ) (D : Fin N → X × Y × Y) : ℝ :=
  (∑ i, (logRatioGap πref (D i).1 (π (D i).1) (D i).2.1 (D i).2.2 - 1 / (2 * τ)) ^ 2) / N

omit [Fintype Y] in
/-- **Where the four probabilities are positive, the log-ratio gap is a difference of
log-likelihood ratios.** Let $X$ be a type of prompts, $Y$ a type of responses, $\pi_{\mathrm{ref}}$
a reference policy, $x$ a prompt, $\delta$ a probability mass function on $Y$, and $y, y'$
responses with $\delta(y)$, $\delta(y')$, $\pi_{\mathrm{ref}}(y \mid x)$ and
$\pi_{\mathrm{ref}}(y' \mid x)$ positive. Then

$$
h_\delta(y, y') = \log \frac{\delta(y)}{\pi_{\mathrm{ref}}(y \mid x)} -
\log \frac{\delta(y')}{\pi_{\mathrm{ref}}(y' \mid x)},
$$

where each logarithm of a quotient is the difference of the logarithms.

Source: derived here. -/
theorem logRatioGap_eq_sub {πref : X → PMF Y} {x : X} {δ : PMF Y} {y y' : Y}
    (hy : δ y ≠ 0) (hy' : δ y' ≠ 0) (hry : πref x y ≠ 0) (hry' : πref x y' ≠ 0) :
    logRatioGap πref x δ y y' =
      (Real.log (δ y).toReal - Real.log (πref x y).toReal) -
        (Real.log (δ y').toReal - Real.log (πref x y').toReal) := by
  have h1 : (δ y).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hy, PMF.apply_ne_top _ _⟩
  have h2 : (δ y').toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hy', PMF.apply_ne_top _ _⟩
  have h3 : (πref x y).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hry, PMF.apply_ne_top _ _⟩
  have h4 : (πref x y').toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hry', PMF.apply_ne_top _ _⟩
  rw [logRatioGap, Real.log_div (mul_ne_zero h1 h4) (mul_ne_zero h2 h3), Real.log_mul h1 h4,
    Real.log_mul h2 h3]
  ring

omit [Fintype Y] in
-- The gap changes sign when the two responses are exchanged.
private theorem logRatioGap_swap (πref : X → PMF Y) (x : X) (δ : PMF Y) (y y' : Y) :
    logRatioGap πref x δ y' y = -logRatioGap πref x δ y y' := by
  rw [logRatioGap, logRatioGap, ← Real.log_inv, inv_div]

/-- **The log-ratio gap of a tilted policy is the scaled difference of the rewards.** Let $X$ be a
type of prompts, $Y$ a finite type of responses, $r : X \times Y \to \mathbb{R}$ a reward,
$\pi_{\mathrm{ref}}$ a reference policy, $\beta$ a real number and
$\pi_r(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta} / Z_r(x)$ the tilted policy, with
$a / 0 = 0$. For every prompt $x$ and responses $y, y'$ with $\pi_{\mathrm{ref}}(y \mid x) > 0$ and
$\pi_{\mathrm{ref}}(y' \mid x) > 0$,

$$
h_{\pi_r(\cdot \mid x)}(y, y') = \frac{r(x, y) - r(x, y')}{\beta}.
$$

Source: derived here. -/
theorem logRatioGap_optimalPolicy (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) {x : X} {y y' : Y}
    (hy : πref x y ≠ 0) (hy' : πref x y' ≠ 0) :
    logRatioGap πref x (KLRegularizedReward.optimalPolicy r πref β x) y y' =
      (r (x, y) - r (x, y')) / β := by
  have h1 : 0 < (πref x y).toReal := ENNReal.toReal_pos hy (PMF.apply_ne_top _ _)
  have h2 : 0 < (πref x y').toReal := ENNReal.toReal_pos hy' (PMF.apply_ne_top _ _)
  have hZ := KLRegularizedReward.partitionFunction_pos r πref β x
  rw [logRatioGap, KLRegularizedReward.optimalPolicy_toReal,
    KLRegularizedReward.optimalPolicy_toReal]
  have hq : (πref x y).toReal * Real.exp (r (x, y) / β) /
        KLRegularizedReward.partitionFunction r πref β x * (πref x y').toReal /
      ((πref x y').toReal * Real.exp (r (x, y') / β) /
        KLRegularizedReward.partitionFunction r πref β x * (πref x y).toReal) =
      Real.exp ((r (x, y) - r (x, y')) / β) := by
    rw [sub_div, Real.exp_sub]
    field_simp
  rw [hq, Real.log_exp]

/-- **The IPO root-finding loss vanishes at the tilted total-preference policy.** Let $X$ be a
type of prompts, $Y$ a finite type of responses, $p(x, y, y')$ real preference weights, $\mu$ and
$\pi_{\mathrm{ref}}$ a behavior and a reference policy, $\tau$ a real number and $x$ a prompt with
$\pi_{\mathrm{ref}}(y \mid x) > 0$ wherever $\mu(y \mid x) > 0$. Let
$\pi^*(y) \propto \pi_{\mathrm{ref}}(y \mid x)\, e^{p(y \succ \mu)/\tau}$ be the tilted policy of
the total preference $p(y \succ \mu) = \sum_{y'} \mu(y' \mid x)\, p(x, y, y')$ with coefficient
$\tau$, with $a / 0 = 0$; for $\tau > 0$ it maximizes the IPO objective. Then $L(\pi^*) = 0$.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos,
*A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, in
substance. -/
theorem rootFindingLoss_optimalPolicy (p : X → Y → Y → ℝ) (μ πref : X → PMF Y) (τ : ℝ) (x : X)
    (href : ∀ y, μ x y ≠ 0 → πref x y ≠ 0) :
    rootFindingLoss p μ πref τ x
      (KLRegularizedReward.optimalPolicy (totalPreference p μ) πref τ x) = 0 := by
  refine sum_eq_zero fun y _ ↦ sum_eq_zero fun y' _ ↦ ?_
  by_cases hy : μ x y = 0
  · simp [hy]
  by_cases hy' : μ x y' = 0
  · simp [hy']
  rw [logRatioGap_optimalPolicy _ _ _ (href y hy) (href y' hy'), sub_self]
  simp

omit [Fintype Y] in
/-- **The symmetrized empirical population loss is the sampled IPO loss plus a constant.** Let $X$
be a type of prompts, $Y$ a finite type of responses, $\pi_{\mathrm{ref}}$ and $\pi$ a reference
policy and a policy, $\tau$ a real number, and $(x_i, y_{w,i}, y_{l,i})$, $i = 1, \dots, N$ with
$N \ge 1$, a dataset of comparisons, at the prompt $x_i$ the response $y_{w,i}$ preferred to
$y_{l,i}$. Each comparison gives the two preference samples $(y_{w,i}, y_{l,i}, 1)$ and
$(y_{l,i}, y_{w,i}, 0)$; the average over the dataset of the mean of their squared losses
$(h - I/\tau)^2$ is the sampled loss plus $1/(4\tau^2)$:

$$
\frac{1}{N} \sum_{i=1}^N \frac{1}{2}\Bigl[\Bigl(h_i(y_{w,i}, y_{l,i}) - \frac{1}{\tau}\Bigr)^2 +
h_i(y_{l,i}, y_{w,i})^2\Bigr] = \frac{1}{N} \sum_{i=1}^N \Bigl(h_i(y_{w,i}, y_{l,i}) -
\frac{1}{2\tau}\Bigr)^2 + \frac{1}{4\tau^2},
$$

where $h_i$ is the log-ratio gap of $\pi(\cdot \mid x_i)$ at the prompt $x_i$, with $a / 0 = 0$.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos,
*A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, in
substance. -/
theorem symmetrized_eq_sampledLoss_add {N : ℕ} [NeZero N] (πref π : X → PMF Y) (τ : ℝ)
    (D : Fin N → X × Y × Y) :
    (∑ i, ((logRatioGap πref (D i).1 (π (D i).1) (D i).2.1 (D i).2.2 - 1 / τ) ^ 2 +
        logRatioGap πref (D i).1 (π (D i).1) (D i).2.2 (D i).2.1 ^ 2) / 2) / N =
      sampledLoss πref π τ D + 1 / (4 * τ ^ 2) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hterm : ∀ i, ((logRatioGap πref (D i).1 (π (D i).1) (D i).2.1 (D i).2.2 - 1 / τ) ^ 2 +
      logRatioGap πref (D i).1 (π (D i).1) (D i).2.2 (D i).2.1 ^ 2) / 2 =
      (logRatioGap πref (D i).1 (π (D i).1) (D i).2.1 (D i).2.2 - 1 / (2 * τ)) ^ 2 +
        1 / (4 * τ ^ 2) := by
    intro i
    rw [logRatioGap_swap]
    ring
  rw [sum_congr rfl fun i _ ↦ hterm i, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sampledLoss, add_div, mul_div_cancel_left₀ _ hN]

/-- **For complementary real preference weights, the population IPO loss is the root-finding loss
plus a constant.** Let $X$ be a type of prompts, $Y$ a finite type of responses, $x$ a prompt,
$\tau$ a real number, $\mu$ a behavior policy and $\pi_{\mathrm{ref}}$ a reference policy, assigning
to each prompt a probability mass function on $Y$, with $\pi_{\mathrm{ref}}(y \mid x) > 0$ wherever
$\mu(y \mid x) > 0$, and $p(x,y,y')$ real preference weights that are complementary at $x$:
$p(x,y',y) = 1 - p(x,y,y')$ for all $y,y'$. When these weights lie in $[0,1]$, they are
complementary preference probabilities and the population loss has its Bernoulli-expectation
interpretation. Then for every probability mass function $\delta$ on $Y$ with $\delta(y) > 0$
wherever $\mu(y \mid x) > 0$, the algebraic population loss $L_{\mathrm{pop}}(\delta)$ and the
root-finding loss $L(\delta)$ at $x$ satisfy

$$
L_{\mathrm{pop}}(\delta) = L(\delta) + c.
$$

When the weights lie in $[0,1]$, $L_{\mathrm{pop}}$ is the Bernoulli expected squared loss, so the
same identity may be written as
$\mathbb{E}[(h_\delta(y,y')-\tau^{-1}I(y,y'))^2]=L(\delta)+c$.

where the constant

$$
c = \sum_{y, y' \in Y} \mu(y \mid x)\, \mu(y' \mid x) \Bigl(\frac{p(x, y, y')}{\tau^2} -
\Bigl(\frac{p(y \succ \mu) - p(y' \succ \mu)}{\tau}\Bigr)^2\Bigr)
$$

does not depend on $\delta$, with $a / 0 = 0$.

Source's version: the source takes $\tau > 0$ and preference probabilities in $[0, 1]$ and leaves
the constant unnamed; the value of $c$ is derived here.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos,
*A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, in
substance. -/
theorem populationLoss_eq_rootFindingLoss_add (p : X → Y → Y → ℝ) (μ πref : X → PMF Y) (τ : ℝ)
    (x : X) (hp : ∀ y y', p x y' y = 1 - p x y y') (href : ∀ y, μ x y ≠ 0 → πref x y ≠ 0)
    {δ : PMF Y} (hδ : ∀ y, μ x y ≠ 0 → δ y ≠ 0) :
    populationLoss p μ πref τ x δ = rootFindingLoss p μ πref τ x δ +
      ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
        (p x y y' / τ ^ 2 -
          ((totalPreference p μ (x, y) - totalPreference p μ (x, y')) / τ) ^ 2) := by
  set w : Y → ℝ := fun y ↦ (μ x y).toReal with hw_def
  set P : Y → ℝ := fun y ↦ totalPreference p μ (x, y) with hP_def
  set a : Y → ℝ := fun y ↦ Real.log (δ y).toReal - Real.log (πref x y).toReal with ha_def
  have hw1 : ∑ y, w y = 1 := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one (μ x)
  have hP : ∀ y, P y = ∑ y', w y' * p x y y' := fun y ↦ rfl
  -- `∑_y w_y P_y = 1/2`, by complementarity.
  have hwP : ∑ y, w y * P y = 1 / 2 := by
    have hS : ∑ y, w y * P y = ∑ y, ∑ y', w y * w y' * p x y y' := by
      refine sum_congr rfl fun y _ ↦ ?_
      rw [hP, mul_sum]
      exact sum_congr rfl fun y' _ ↦ by ring
    have hS' : ∑ y, ∑ y', w y * w y' * p x y y' =
        1 - ∑ y, ∑ y', w y * w y' * p x y y' := by
      calc ∑ y, ∑ y', w y * w y' * p x y y' = ∑ y', ∑ y, w y * w y' * (1 - p x y' y) := by
            rw [sum_comm]
            refine sum_congr rfl fun y' _ ↦ sum_congr rfl fun y _ ↦ ?_
            rw [hp y' y]
        _ = ∑ y', ∑ y, w y' * w y - ∑ y', ∑ y, w y' * w y * p x y' y := by
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun y' _ ↦ ?_
            rw [← sum_sub_distrib]
            exact sum_congr rfl fun y _ ↦ by ring
        _ = 1 - ∑ y, ∑ y', w y * w y' * p x y y' := by
            congr 1
            simp_rw [← mul_sum, ← sum_mul, hw1, one_mul]
    rw [hS]
    linarith
  -- The two partial sums of `D(y, y') = P_y - P_{y'} - p(x, y, y')`.
  have hS1 : ∀ y, ∑ y', w y' * (P y - P y' - p x y y') = -(1 / 2) := by
    intro y
    have : ∑ y', w y' * (P y - P y' - p x y y') =
        P y * ∑ y', w y' - ∑ y', w y' * P y' - ∑ y', w y' * p x y y' := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun y' _ ↦ by ring
    rw [this, hw1, hwP, ← hP]
    ring
  have hS2 : ∀ y', ∑ y, w y * (P y - P y' - p x y y') = -(1 / 2) := by
    intro y'
    have hcomp : ∑ y, w y * p x y y' = 1 - P y' := by
      rw [hP, ← hw1, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ ↦ by rw [hp y' y]; ring
    have : ∑ y, w y * (P y - P y' - p x y y') =
        ∑ y, w y * P y - P y' * ∑ y, w y - ∑ y, w y * p x y y' := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [this, hw1, hwP, hcomp]
    ring
  -- The weighted sum of `(a_y - a_{y'}) D(y, y')` vanishes.
  have hzero : ∑ y, ∑ y', w y * w y' * (a y - a y') * (P y - P y' - p x y y') = 0 := by
    have h1 : ∑ y, ∑ y', w y * w y' * (a y - a y') * (P y - P y' - p x y y') =
        ∑ y, w y * a y * ∑ y', w y' * (P y - P y' - p x y y') -
          ∑ y', w y' * a y' * ∑ y, w y * (P y - P y' - p x y y') := by
      calc ∑ y, ∑ y', w y * w y' * (a y - a y') * (P y - P y' - p x y y')
          = ∑ y, ∑ y', (w y * a y * (w y' * (P y - P y' - p x y y')) -
              w y' * a y' * (w y * (P y - P y' - p x y y'))) :=
            sum_congr rfl fun y _ ↦ sum_congr rfl fun y' _ ↦ by ring
        _ = ∑ y, ∑ y', w y * a y * (w y' * (P y - P y' - p x y y')) -
              ∑ y, ∑ y', w y' * a y' * (w y * (P y - P y' - p x y y')) := by
            simp_rw [sum_sub_distrib]
        _ = _ := by
            rw [sum_comm (f := fun y y' ↦ w y' * a y' * (w y * (P y - P y' - p x y y')))]
            simp_rw [mul_sum]
    rw [h1]
    simp_rw [hS1, hS2]
    ring
  -- Term by term, the difference is `2 τ⁻¹ w_y w_{y'} h (P_y - P_{y'} - p(x, y, y'))`.
  have hterm : ∀ y y', w y * w y' * (p x y y' * (logRatioGap πref x δ y y' - 1 / τ) ^ 2 +
        (1 - p x y y') * logRatioGap πref x δ y y' ^ 2) =
      w y * w y' * (logRatioGap πref x δ y y' - (P y - P y') / τ) ^ 2 +
        w y * w y' * (p x y y' / τ ^ 2 - ((P y - P y') / τ) ^ 2) +
          2 * τ⁻¹ * (w y * w y' * (a y - a y') * (P y - P y' - p x y y')) := by
    intro y y'
    have hgap : w y * w y' * logRatioGap πref x δ y y' = w y * w y' * (a y - a y') := by
      by_cases hy : μ x y = 0
      · simp [hw_def, hy]
      by_cases hy' : μ x y' = 0
      · simp [hw_def, hy']
      rw [logRatioGap_eq_sub (hδ y hy) (hδ y' hy') (href y hy) (href y' hy')]
    have e1 : w y * w y' * (p x y y' * (logRatioGap πref x δ y y' - 1 / τ) ^ 2 +
          (1 - p x y y') * logRatioGap πref x δ y y' ^ 2) -
        (w y * w y' * (logRatioGap πref x δ y y' - (P y - P y') / τ) ^ 2 +
          w y * w y' * (p x y y' / τ ^ 2 - ((P y - P y') / τ) ^ 2)) =
        2 * τ⁻¹ * ((w y * w y' * logRatioGap πref x δ y y') * (P y - P y' - p x y y')) := by
      simp only [div_eq_mul_inv]
      ring
    rw [hgap] at e1
    linarith
  rw [populationLoss, rootFindingLoss]
  calc ∑ y, ∑ y', w y * w y' * (p x y y' * (logRatioGap πref x δ y y' - 1 / τ) ^ 2 +
        (1 - p x y y') * logRatioGap πref x δ y y' ^ 2)
      = ∑ y, ∑ y', (w y * w y' * (logRatioGap πref x δ y y' - (P y - P y') / τ) ^ 2 +
          w y * w y' * (p x y y' / τ ^ 2 - ((P y - P y') / τ) ^ 2)) +
          2 * τ⁻¹ * ∑ y, ∑ y', w y * w y' * (a y - a y') * (P y - P y' - p x y y') := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun y' _ ↦ hterm y y'
    _ = _ := by
        rw [hzero, mul_zero, add_zero]
        simp_rw [sum_add_distrib]
        rfl

end Cslib.MachineLearning.IdentityPreferenceOptimization
