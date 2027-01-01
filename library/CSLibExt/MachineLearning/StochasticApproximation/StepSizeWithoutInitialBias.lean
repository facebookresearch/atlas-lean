/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance

/-!
# A constant step size without the bias of its first value

An estimate that follows a quantity is updated with each new observation $R_t$ by
$Q_t = Q_{t-1} + \alpha(R_t - Q_{t-1})$. For $0 < \alpha < 1$ this is an exponential weighted
average; for other real $\alpha$ the formulas describe a linear recurrence and may have signed
weights. The estimate keeps its first value $Q_0$ with the weight $(1-\alpha)^t$. Subtracting
$(1-\alpha)^t Q_0$ and dividing by the total weight $1 - (1-\alpha)^t$ of the observations removes
this initial contribution. When $Q_0 = 0$ only the division is needed, as in the first-moment
correction of the Adam optimizer. What does the corrected estimate do, and when is it better? The
observations are $R_1, R_2, \dots$, and the corrected estimate is
$\hat Q_t = (Q_t - (1-\alpha)^t Q_0)/(1 - (1-\alpha)^t)$ for $t \ge 1$.

* `expAvg`: the exponential average $Q_t$.
* `corrected`: the corrected estimate $\hat Q_t$.
* `correctedStep`: the corrected step $\beta_t = \alpha/(1 - (1-\alpha)^t)$.
* `start_and_weights`: $Q_t = (1-\alpha)^t Q_0 + \sum_{i<t} \alpha (1-\alpha)^i R_{t-i}$, and the
  weights of the observations sum to $1 - (1-\alpha)^t$.
* `corrected_estimate`: for $\alpha \ne 0, 2$ and $t \ge 1$, $\hat Q_t$ combines the observations
  with weights proportional to $(1-\alpha)^i$ and of sum $1$ (a weighted average for
  $0 < \alpha < 1$) and does not depend on $Q_0$; with the convention $\hat Q_0 = \beta_0 = 0$ it
  follows, from $t = 0$ on, the same recursion with the steps $\beta_t = 1/\sum_{j<t} (1-\alpha)^j$,
  $\beta_1 = 1$.
* `corrected_steps`: for $0 < \alpha < 2$, $\beta_t \ge 1/t$ (strictly for $t \ge 2$) and
  $\beta_t \to \alpha$; for $0 < \alpha < 1$ the steps decrease strictly and stay above $\alpha$.
* `steps_for_small_alpha`: for $t \ge 1$, $\beta_t \to 1/t$ as $\alpha \to 0$.
* `errors`: on a probability space, for square-integrable observations with the common mean $\mu$,
  the common variance $\sigma^2$ and pairwise zero covariances, a fixed real $Q_0$,
  $\alpha \ne 0, 2$ and $t \ge 1$, $\hat Q_t$ is unbiased with variance
  $V = \sigma^2 \alpha (1 + (1-\alpha)^t)/((2 - \alpha)(1 - (1-\alpha)^t))$, $Q_t$ has mean squared
  error $(1-\alpha)^{2t}(Q_0 - \mu)^2 + (1 - (1-\alpha)^t)^2 V$, and for $0 < \alpha < 1$ the
  correction lowers the mean squared error exactly when
  $(2 - (1-\alpha)^t)V < (1-\alpha)^t(Q_0 - \mu)^2$.

**Reading.** With the corrected steps no first value has to be chosen: $\hat Q_1 = R_1$. For
$0 < \alpha < 1$ the corrected steps start at $1$, approach $1/t$ at each fixed $t$ as $\alpha$
decreases to $0$, and decrease to $\alpha$ as $t \to \infty$; the lower bound $\beta_t \ge 1/t$ and
the limit $\alpha$ also hold for $1 \le \alpha < 2$, without the decrease. For $\alpha = 1/2$ the
steps are $1, 2/3, 4/7$, against $1, 1/2, 1/3$ for the plain average. The correction pays when the
first value may be far from the mean: for $0 < \alpha < 1$ it lowers the mean squared error exactly
when $(1-\alpha)^t(Q_0 - \mu)^2 > (2 - (1-\alpha)^t)V$, where $V$ is the variance of the corrected
estimate. When $Q_0 = \mu$ and $0 < \alpha < 1$, the uncorrected estimate has no larger mean squared
error: its error is strictly smaller when $\sigma^2 > 0$, and both errors are $0$ when
$\sigma^2 = 0$. For a fixed sequence of observations the first value has no effect on the corrected
estimate, so an optimistic first value, which can make an uncorrected learner explore, does nothing
there. Not claimed: means that change over time, the effect inside Q-learning, the second-moment
estimate of the Adam optimizer, observations that depend on the estimate.

## References

* G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury (2002), Section 7.3 (not
  read; unverified).
* J. D. Hamilton, *Time Series Analysis*, Princeton University Press, 1994, Section 3.4 (not read;
  unverified).
* P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer, 1991,
  Section 3.1 (not read; unverified).
* Sutton and Barto, *Reinforcement Learning: An Introduction*, second edition, §14.2.2 (eqs.
  (14.2)--(14.3)) (not read; unverified).
* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press
  (2018), Exercise 2.7 (not read; unverified), for the corrected step and the absence of an initial
  bias.
* D. P. Kingma and J. Ba, *Adam: A Method for Stochastic Optimization*, International Conference on
  Learning Representations (2015), Section 3 (not read; unverified), for the correction in the Adam
  optimizer.
-/

@[expose] public section

namespace Cslib.MachineLearning.StochasticApproximation.StepSizeWithoutInitialBias

open Finset Filter Topology MeasureTheory ProbabilityTheory

/-- **The exponential average with step $\alpha$ and first value $Q_0$ is $Q_0$ at time $0$ and
$Q_t = Q_{t-1} + \alpha(R_t - Q_{t-1})$ for $t \ge 1$.** Here $\alpha$ and $Q_0$ are real numbers
and $R_1, R_2, \dots$ are the observations; the value $R_0$ is not used. For $0 < \alpha < 1$ it is
an exponential weighted average; for other real $\alpha$ it is a linear recurrence whose weights may
be negative.

Source: introduced here. -/
noncomputable def expAvg (α Q₀ : ℝ) (R : ℕ → ℝ) : ℕ → ℝ
  | 0 => Q₀
  | t + 1 => expAvg α Q₀ R t + α * (R (t + 1) - expAvg α Q₀ R t)

/-- **The corrected estimate removes the weight of the first value from the exponential average and
divides by the total weight of the observations.** For real numbers $\alpha$ and $Q_0$, observations
$R_1, R_2, \dots$ and $t \ge 0$, it is

$$\hat Q_t = \frac{Q_t - (1-\alpha)^t Q_0}{1 - (1-\alpha)^t},$$

with the convention $x/0 = 0$; so $\hat Q_0 = 0$. The denominator is nonzero for every $t \ge 1$
when $\alpha \ne 0$ and $\alpha \ne 2$. Powers are natural powers, with $0^0 = 1$: for $\alpha = 1$
one has $Q_t = \hat Q_t = R_t$ for $t \ge 1$.

Source: introduced here. -/
noncomputable def corrected (α Q₀ : ℝ) (R : ℕ → ℝ) (t : ℕ) : ℝ :=
  (expAvg α Q₀ R t - (1 - α) ^ t * Q₀) / (1 - (1 - α) ^ t)

/-- **The corrected step at time $t$ is $\alpha/(1 - (1-\alpha)^t)$.** For a real number $\alpha$
and $t \ge 0$ it is $\beta_t = \alpha/(1 - (1-\alpha)^t)$, with the convention $x/0 = 0$; so
$\beta_0 = 0$.

Source: introduced here. -/
noncomputable def correctedStep (α : ℝ) (t : ℕ) : ℝ := α / (1 - (1 - α) ^ t)

-- The geometric sum: `1 - (1 - α)^t = α (1 + (1 - α) + ⋯ + (1 - α)^(t - 1))`.
private theorem one_sub_pow_eq (α : ℝ) (t : ℕ) :
    1 - (1 - α) ^ t = α * ∑ j ∈ range t, (1 - α) ^ j := by
  have h := geom_sum_mul_neg (1 - α) t
  rw [sub_sub_cancel] at h
  linarith

-- For `α ≠ 0` and `α ≠ 2`, no power `(1 - α)^t` with `t ≥ 1` is `1`.
private theorem one_sub_pow_ne_zero {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) {t : ℕ} (ht : 1 ≤ t) :
    1 - (1 - α) ^ t ≠ 0 := by
  intro h
  have h1 : |1 - α| ^ t = 1 := by rw [← abs_pow, show (1 - α) ^ t = 1 by linarith, abs_one]
  have h2 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by omega)).1 h1
  rcases abs_eq (zero_le_one' ℝ) |>.1 h2 with h3 | h3
  · exact hα0 (by linarith)
  · exact hα2 (by linarith)

-- The corrected step is the inverse of the geometric sum, for `α ≠ 0`.
private theorem step_eq_inv_sum {α : ℝ} (hα0 : α ≠ 0) (t : ℕ) :
    correctedStep α t = 1 / ∑ j ∈ range t, (1 - α) ^ j := by
  rw [correctedStep, one_sub_pow_eq, div_mul_cancel_left₀ hα0, one_div]

/-- **For all real numbers $\alpha$ and $Q_0$, all observations and every $t \ge 0$, the exponential
average is $(1-\alpha)^t Q_0 + \sum_{i<t} \alpha(1-\alpha)^i R_{t-i}$, and the weights of the
observations sum to $1 - (1-\alpha)^t$.**

1. $Q_t = (1-\alpha)^t Q_0 + \sum_{i < t} \alpha (1-\alpha)^i R_{t-i}$.
2. $\sum_{i < t} \alpha (1-\alpha)^i = 1 - (1-\alpha)^t$.

So the first value keeps the weight $(1-\alpha)^t$, which for $0 < \alpha < 1$ decreases only
geometrically.

Source: derived here, except that, for constant observations $R_t = \lambda$, item 1 is the closed
form of the one-component specialization of the Rescorla--Wagner update in Sutton and Barto,
*Reinforcement Learning: An Introduction*, second edition, §14.2.2 (eqs. (14.2)--(14.3)) (not read;
unverified). -/
theorem start_and_weights (α Q₀ : ℝ) (R : ℕ → ℝ) (t : ℕ) :
    expAvg α Q₀ R t = (1 - α) ^ t * Q₀ + ∑ i ∈ range t, α * (1 - α) ^ i * R (t - i) ∧
    ∑ i ∈ range t, α * (1 - α) ^ i = 1 - (1 - α) ^ t := by
  refine ⟨?_, by rw [← mul_sum, one_sub_pow_eq]⟩
  induction t with
  | zero => simp [expAvg]
  | succ t ih =>
    rw [expAvg, ih, Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero, mul_one]
    have h : ∑ i ∈ range t, α * (1 - α) ^ (i + 1) * R (t - i) =
        (1 - α) * ∑ i ∈ range t, α * (1 - α) ^ i * R (t - i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [h]
    ring

/-- **For $\alpha \ne 0$, $\alpha \ne 2$ and $t \ge 1$, the corrected estimate is the combination of
the observations with weights proportional to $(1-\alpha)^i$ on $R_{t-i}$ and of sum $1$, and does
not depend on the first value; with the convention $\hat Q_0 = 0$ it follows, from $t = 0$ on, the
recursion of the exponential average with the steps $\beta_t = 1/\sum_{j<t}(1-\alpha)^j$, starting
with $\beta_1 = 1$.** Let $\alpha \ne 0$, $\alpha \ne 2$, $Q_0$ real and $R_1, R_2, \dots$
observations.

1. For $t \ge 1$, $\sum_{i < t} \alpha (1-\alpha)^i/(1 - (1-\alpha)^t) = 1$.
2. For every $t \ge 0$,
   $\hat Q_t = \sum_{i < t} \frac{\alpha (1-\alpha)^i}{1 - (1-\alpha)^t} R_{t-i}$.
3. $\hat Q_t$ is the same for every first value $Q_0$.
4. For every $t \ge 0$, $\beta_t = 1/\sum_{j < t} (1-\alpha)^j$.
5. $\beta_1 = 1$.
6. For every $t \ge 0$, $\hat Q_{t+1} = \hat Q_t + \beta_{t+1}(R_{t+1} - \hat Q_t)$; in particular
   $\hat Q_1 = R_1$.

For $0 < \alpha < 1$ and $t \ge 1$ the weights are positive and $\hat Q_t$ is a weighted average of
$R_1, \dots, R_t$; for other $\alpha \ne 0, 2$ and $t \ge 1$ it is a combination with weights of sum
$1$, some of which may be negative.

Source: derived here. Background: R. S. Sutton and A. G. Barto, *Reinforcement Learning: An
Introduction*, 2nd ed., MIT Press (2018), Exercise 2.7 (not read; unverified). -/
theorem corrected_estimate {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) (Q₀ : ℝ) (R : ℕ → ℝ) :
    (∀ t, 1 ≤ t → ∑ i ∈ range t, α * (1 - α) ^ i / (1 - (1 - α) ^ t) = 1) ∧
    (∀ t, corrected α Q₀ R t =
      ∑ i ∈ range t, α * (1 - α) ^ i / (1 - (1 - α) ^ t) * R (t - i)) ∧
    (∀ Q₀' t, corrected α Q₀' R t = corrected α Q₀ R t) ∧
    (∀ t, correctedStep α t = 1 / ∑ j ∈ range t, (1 - α) ^ j) ∧
    correctedStep α 1 = 1 ∧
    (∀ t, corrected α Q₀ R (t + 1) =
      corrected α Q₀ R t + correctedStep α (t + 1) * (R (t + 1) - corrected α Q₀ R t)) := by
  have hform : ∀ Q₀ t, corrected α Q₀ R t =
      ∑ i ∈ range t, α * (1 - α) ^ i / (1 - (1 - α) ^ t) * R (t - i) := by
    intro Q₀ t
    rw [corrected, (start_and_weights α Q₀ R t).1, add_sub_cancel_left, sum_div]
    exact sum_congr rfl fun i _ => by ring
  have hS : ∀ t, expAvg α Q₀ R t - (1 - α) ^ t * Q₀ =
      (1 - (1 - α) ^ t) * corrected α Q₀ R t := by
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [expAvg, corrected]
    · rw [corrected, mul_div_cancel₀ _ (one_sub_pow_ne_zero hα0 hα2 ht)]
  refine ⟨fun t ht => ?_, hform Q₀, fun Q₀' t => ?_, step_eq_inv_sum hα0, ?_, fun t => ?_⟩
  · rw [← sum_div, (start_and_weights α Q₀ R t).2, div_self (one_sub_pow_ne_zero hα0 hα2 ht)]
  · rw [hform Q₀', hform Q₀]
  · rw [correctedStep, pow_one, sub_sub_cancel, div_self hα0]
  · have hD := one_sub_pow_ne_zero hα0 hα2 (show 1 ≤ t + 1 by omega)
    have hrec : expAvg α Q₀ R (t + 1) - (1 - α) ^ (t + 1) * Q₀ =
        (1 - α) * (expAvg α Q₀ R t - (1 - α) ^ t * Q₀) + α * R (t + 1) := by
      simp only [expAvg]
      ring
    have h1 := hS (t + 1)
    rw [hrec, hS t] at h1
    rw [correctedStep, eq_comm, ← sub_eq_zero]
    have h2 : corrected α Q₀ R (t + 1) = ((1 - α) * ((1 - (1 - α) ^ t) * corrected α Q₀ R t) +
        α * R (t + 1)) / (1 - (1 - α) ^ (t + 1)) := by
      rw [h1, mul_div_cancel_left₀ _ hD]
    rw [h2]
    field_simp
    ring

/-- **For $0 < \alpha < 2$, the corrected steps satisfy $\beta_t \ge 1/t$ for $t \ge 1$, strictly
for $t \ge 2$, and tend to $\alpha$; for $0 < \alpha < 1$ they also decrease strictly and stay above
$\alpha$.** Let $0 < \alpha < 2$.

1. $\beta_t \ge 1/t$ for every $t \ge 1$.
2. $\beta_t > 1/t$ for every $t \ge 2$.
3. $\beta_t \to \alpha$ as $t \to \infty$.
4. If $\alpha < 1$, then $\beta_t > \alpha$ for every $t \ge 1$.
5. If $\alpha < 1$, then $\beta_{t+1} < \beta_t$ for every $t \ge 1$.

The step $1/t$ is the step of the plain average of $R_1, \dots, R_t$.

Source: derived here. -/
theorem corrected_steps {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (∀ t : ℕ, 1 ≤ t → 1 / (t : ℝ) ≤ correctedStep α t) ∧
    (∀ t : ℕ, 2 ≤ t → 1 / (t : ℝ) < correctedStep α t) ∧
    Tendsto (correctedStep α) atTop (𝓝 α) ∧
    (α < 1 → ∀ t : ℕ, 1 ≤ t → α < correctedStep α t) ∧
    (α < 1 → ∀ t : ℕ, 1 ≤ t → correctedStep α (t + 1) < correctedStep α t) := by
  have hx : |1 - α| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hle : ∀ j : ℕ, (1 - α) ^ j ≤ 1 := fun j =>
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx.le)
  have hSpos : ∀ t : ℕ, 1 ≤ t → 0 < ∑ j ∈ range t, (1 - α) ^ j := by
    intro t ht
    have h := one_sub_pow_eq α t
    have hlt : (1 - α) ^ t < 1 :=
      (le_abs_self _).trans_lt (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hx (by omega))
    by_contra hneg
    have : α * ∑ j ∈ range t, (1 - α) ^ j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα0.le (not_lt.1 hneg)
    linarith
  have hSle : ∀ t : ℕ, ∑ j ∈ range t, (1 - α) ^ j ≤ t := by
    intro t
    calc ∑ j ∈ range t, (1 - α) ^ j ≤ ∑ _j ∈ range t, (1 : ℝ) := sum_le_sum fun j _ => hle j
      _ = t := by simp
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, fun h1 t ht => ?_, fun h1 t ht => ?_⟩
  · rw [step_eq_inv_sum hα0.ne']
    exact one_div_le_one_div_of_le (hSpos t ht) (hSle t)
  · rw [step_eq_inv_sum hα0.ne']
    refine one_div_lt_one_div_of_lt (hSpos t (by omega)) ?_
    calc ∑ j ∈ range t, (1 - α) ^ j < ∑ _j ∈ range t, (1 : ℝ) :=
          sum_lt_sum (fun j _ => hle j) ⟨1, mem_range.2 (by omega), by rw [pow_one]; linarith⟩
      _ = t := by simp
  · have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    have h3 := (tendsto_const_nhds (x := α)).div h2 (by norm_num)
    simp only [sub_zero, div_one] at h3
    exact h3
  · have hx0 : 0 < 1 - α := by linarith
    have hp : 0 < (1 - α) ^ t := pow_pos hx0 t
    have hp1 : (1 - α) ^ t < 1 := pow_lt_one₀ hx0.le (by linarith) (by omega)
    rw [correctedStep, lt_div_iff₀ (by linarith)]
    nlinarith
  · have hx0 : 0 < 1 - α := by linarith
    have hp1 : (1 - α) ^ t < 1 := pow_lt_one₀ hx0.le (by linarith) (by omega)
    have hlt : (1 - α) ^ (t + 1) < (1 - α) ^ t :=
      pow_lt_pow_right_of_lt_one₀ hx0 (by linarith) (Nat.lt_succ_self t)
    exact div_lt_div_of_pos_left hα0 (by linarith) (by linarith)

/-- **For every $t \ge 1$, the corrected step $\beta_t$ tends to $1/t$ as $\alpha$ tends to $0$ with
$\alpha \ne 0$.** So for a small step $\alpha$ the first corrected steps are close to those of the
plain average.

Source: derived here. -/
theorem steps_for_small_alpha {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun α => correctedStep α t) (𝓝[≠] 0) (𝓝 (1 / (t : ℝ))) := by
  have hcont : Continuous (fun α : ℝ => ∑ j ∈ range t, (1 - α) ^ j) := by fun_prop
  have h0 : (∑ j ∈ range t, ((1 : ℝ) - 0) ^ j) = t := by simp
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  have hlim : Tendsto (fun α : ℝ => 1 / ∑ j ∈ range t, (1 - α) ^ j) (𝓝 0) (𝓝 (1 / (t : ℝ))) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).div (hcont.tendsto 0) (by rw [h0]; exact ht0)
    rwa [h0] at this
  refine (tendsto_nhdsWithin_of_tendsto_nhds hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact (step_eq_inv_sum hα t).symm

-- The squares of the corrected weights sum to `α(1 + (1 - α)^t)/((2 - α)(1 - (1 - α)^t))`.
private theorem sum_sq_weights {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ range t, (α * (1 - α) ^ i / (1 - (1 - α) ^ t)) ^ 2 =
      α * (1 + (1 - α) ^ t) / ((2 - α) * (1 - (1 - α) ^ t)) := by
  have hD := one_sub_pow_ne_zero hα0 hα2 ht
  have hx2 : (1 - α) ^ 2 - 1 ≠ 0 := by
    have : (1 - α) ^ 2 - 1 = α * (α - 2) := by ring
    rw [this]
    exact mul_ne_zero hα0 (sub_ne_zero.2 hα2)
  have h2a : (2 : ℝ) - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα2)
  have hg := geom_sum_mul ((1 - α) ^ 2) t
  have hsum : ∑ i ∈ range t, ((1 - α) ^ 2) ^ i = (((1 - α) ^ t) ^ 2 - 1) / ((1 - α) ^ 2 - 1) := by
    rw [eq_div_iff hx2, hg, ← pow_mul, ← pow_mul, mul_comm]
  have hsq : ∑ i ∈ range t, (α * (1 - α) ^ i / (1 - (1 - α) ^ t)) ^ 2 =
      α ^ 2 / (1 - (1 - α) ^ t) ^ 2 * ∑ i ∈ range t, ((1 - α) ^ 2) ^ i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [div_pow, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
    ring
  rw [hsq, hsum]
  field_simp
  ring

/-- **For $\alpha \ne 0$, $\alpha \ne 2$, $t \ge 1$ and pairwise uncorrelated square-integrable
observations $R_1, \dots, R_t$ with mean $\mu$ and variance $\sigma^2$, the corrected estimate has
mean $\mu$ and variance $V = \sigma^2 \alpha(1 + (1-\alpha)^t)/((2-\alpha)(1-(1-\alpha)^t))$, the
exponential average has mean squared error $(1-\alpha)^{2t}(Q_0-\mu)^2 + (1-(1-\alpha)^t)^2 V$, and,
for $0 < \alpha < 1$, the corrected estimate has the smaller mean squared error exactly when
$(2-(1-\alpha)^t)V < (1-\alpha)^t(Q_0-\mu)^2$.** Let $R_1, \dots, R_t$ be square-integrable real
random variables on a probability space, each with mean $\mu$ and variance $\sigma^2$, with
$\operatorname{Cov}(R_i, R_j) = 0$ for $i \ne j$; independent observations satisfy this. The first
value $Q_0$ is a fixed real number. Write $Q_t$ and $\hat Q_t$ for the exponential average and the
corrected estimate of these observations, and

$$V = \frac{\sigma^2 \alpha (1 + (1-\alpha)^t)}{(2 - \alpha)(1 - (1-\alpha)^t)}.$$

1. $\mathbb{E}[\hat Q_t] = \mu$.
2. $\operatorname{Var}(\hat Q_t) = V$.
3. $\mathbb{E}[(\hat Q_t - \mu)^2] = V$.
4. $\mathbb{E}[(Q_t - \mu)^2] = (1-\alpha)^{2t}(Q_0 - \mu)^2 + (1 - (1-\alpha)^t)^2 V$.
5. If $(1-\alpha)^t > 0$ (for instance if $\alpha < 1$), then
   $\mathbb{E}[(\hat Q_t - \mu)^2] < \mathbb{E}[(Q_t - \mu)^2]$ if and only if
   $(2 - (1-\alpha)^t) V < (1-\alpha)^t (Q_0 - \mu)^2$.

Source: derived here, except that item 3 is a case of: Casella–Berger, the display following
Definition 7.3.2 (not read; unverified); that item 4, with the variance $(1 - (1-\alpha)^t)^2 V$ of
$Q_t$, is a case of: Casella–Berger, equation (7.3.1) (not read; unverified); and that, for
independent observations, item 2 is, after division by $(1 - (1-\alpha)^t)^2$, a case of the
variance of a finite moving average of independent innovations as in: J. D. Hamilton, *Time Series
Analysis*, Princeton University Press, 1994, Section 3.4 (not read; unverified); P. J. Brockwell and
R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer, 1991, Section 3.1 (not read;
unverified). -/
theorem errors {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) {t : ℕ} (ht : 1 ≤ t) (Q₀ : ℝ) {R : ℕ → Ω → ℝ}
    {μ σ2 : ℝ} (hR : ∀ i, 1 ≤ i → MemLp (R i) 2 P)
    (hcov : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → cov[R i, R j; P] = 0)
    (hm : ∀ i, 1 ≤ i → P[R i] = μ) (hv : ∀ i, 1 ≤ i → variance (R i) P = σ2) :
    let Q := fun ω => expAvg α Q₀ (fun i => R i ω) t
    let C := fun ω => corrected α Q₀ (fun i => R i ω) t
    let V := σ2 * α * (1 + (1 - α) ^ t) / ((2 - α) * (1 - (1 - α) ^ t))
    P[C] = μ ∧ variance C P = V ∧ ∫ ω, (C ω - μ) ^ 2 ∂P = V ∧
    ∫ ω, (Q ω - μ) ^ 2 ∂P = (1 - α) ^ (2 * t) * (Q₀ - μ) ^ 2 + (1 - (1 - α) ^ t) ^ 2 * V ∧
    (0 < (1 - α) ^ t → (∫ ω, (C ω - μ) ^ 2 ∂P < ∫ ω, (Q ω - μ) ^ 2 ∂P ↔
      (2 - (1 - α) ^ t) * V < (1 - α) ^ t * (Q₀ - μ) ^ 2)) := by
  intro Q C V
  have hD := one_sub_pow_ne_zero hα0 hα2 ht
  have hw1 := (corrected_estimate hα0 hα2 Q₀ (fun _ => 0)).1
  set w : ℕ → ℝ := fun i => α * (1 - α) ^ i / (1 - (1 - α) ^ t) with hw
  have hidx : ∀ i ∈ range t, 1 ≤ t - i := fun i hi => by
    have := mem_range.1 hi
    omega
  have hC : C = fun ω => ∑ i ∈ range t, w i * R (t - i) ω := by
    funext ω
    exact (corrected_estimate hα0 hα2 Q₀ (fun i => R i ω)).2.1 t
  have hQ : Q = fun ω => (1 - α) ^ t * Q₀ + (1 - (1 - α) ^ t) * C ω := by
    funext ω
    simp only [Q, C, corrected]
    rw [mul_div_cancel₀ _ hD]
    ring
  have hterm : ∀ i ∈ range t, MemLp (fun ω => w i * R (t - i) ω) 2 P :=
    fun i hi => (hR _ (hidx i hi)).const_mul _
  have hCL : MemLp C 2 P := by
    rw [hC]
    exact memLp_finsetSum _ hterm
  have hw1' : ∑ i ∈ range t, w i = 1 := hw1 t ht
  have hmean : P[C] = μ := by
    rw [hC, integral_finsetSum _ fun i hi => (hterm i hi).integrable one_le_two]
    rw [sum_congr rfl fun i hi => by rw [integral_const_mul, hm _ (hidx i hi)], ← sum_mul, hw1',
      one_mul]
  have hvar : variance C P = V := by
    rw [hC, variance_fun_sum' hterm]
    have hdiag : ∀ i ∈ range t, ∑ j ∈ range t, cov[fun ω => w i * R (t - i) ω,
        fun ω => w j * R (t - j) ω; P] = w i ^ 2 * σ2 := by
      intro i hi
      rw [sum_eq_single i]
      · rw [covariance_const_mul_left, covariance_const_mul_right,
          covariance_self (hR _ (hidx i hi)).aemeasurable, hv _ (hidx i hi)]
        ring
      · intro j hj hji
        rw [covariance_const_mul_left, covariance_const_mul_right,
          hcov _ _ (hidx i hi) (hidx j hj)
            (by have := mem_range.1 hi; have := mem_range.1 hj; omega)]
        ring
      · intro hi'
        exact absurd hi hi'
    rw [sum_congr rfl hdiag, ← sum_mul, sum_sq_weights hα0 hα2 ht]
    simp only [V]
    ring
  have hsq : ∫ ω, (C ω - μ) ^ 2 ∂P = V := by
    rw [← hvar, variance_eq_integral hCL.aemeasurable, hmean]
  have hCμ : Integrable (fun ω => C ω - μ) P := (hCL.integrable one_le_two).sub (integrable_const μ)
  have hCμ2 : Integrable (fun ω => (C ω - μ) ^ 2) P := (hCL.sub (memLp_const μ)).integrable_sq
  have hint0 : ∫ ω, (C ω - μ) ∂P = 0 := by
    rw [integral_sub (hCL.integrable one_le_two) (integrable_const μ), hmean, integral_const]
    simp
  have hQsq : ∫ ω, (Q ω - μ) ^ 2 ∂P =
      (1 - α) ^ (2 * t) * (Q₀ - μ) ^ 2 + (1 - (1 - α) ^ t) ^ 2 * V := by
    set a := (1 - α) ^ t with ha
    set D := 1 - (1 - α) ^ t with hDdef
    have hexp : (fun ω => (Q ω - μ) ^ 2) = fun ω => (a * (Q₀ - μ)) ^ 2 +
        2 * (a * (Q₀ - μ) * D) * (C ω - μ) + D ^ 2 * (C ω - μ) ^ 2 := by
      funext ω
      rw [hQ]
      ring
    have i1 : Integrable (fun ω => (a * (Q₀ - μ)) ^ 2 + 2 * (a * (Q₀ - μ) * D) * (C ω - μ)) P :=
      (integrable_const _).add (hCμ.const_mul _)
    rw [hexp, integral_add i1 (hCμ2.const_mul _),
      integral_add (integrable_const _) (hCμ.const_mul _), integral_const, integral_const_mul,
      integral_const_mul, hint0, hsq]
    simp only [probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
    rw [mul_comm 2 t, pow_mul, ← ha]
    ring
  refine ⟨hmean, hvar, hsq, hQsq, fun ha => ?_⟩
  rw [hsq, hQsq]
  set a := (1 - α) ^ t with hadef
  have hkey : (1 - α) ^ (2 * t) * (Q₀ - μ) ^ 2 + (1 - a) ^ 2 * V - V =
      a * (a * (Q₀ - μ) ^ 2 - (2 - a) * V) := by
    rw [mul_comm 2 t, pow_mul, ← hadef]
    ring
  constructor
  · intro h
    have : 0 < a * (a * (Q₀ - μ) ^ 2 - (2 - a) * V) := by linarith
    have := (pos_iff_pos_of_mul_pos this).1 ha
    linarith
  · intro h
    have : 0 < a * (a * (Q₀ - μ) ^ 2 - (2 - a) * V) := mul_pos ha (by linarith)
    linarith

end Cslib.MachineLearning.StochasticApproximation.StepSizeWithoutInitialBias
