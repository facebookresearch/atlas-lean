/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Step sizes of Adam on one coordinate

A policy is trained with the Adam optimizer. Some coordinates of the gradient carry a signal, others
only noise, others are zero for a long time and then not. How far does each coordinate move in one
step?

On one coordinate, with gradients $g_1, g_2, \dots$, $0 \le \beta_1 < 1$, $0 \le \beta_2 < 1$,
$m_0 = v_0 = 0$, $m_t = \beta_1 m_{t-1} + (1 - \beta_1) g_t$ and
$v_t = \beta_2 v_{t-1} + (1 - \beta_2) g_t^2$, Adam corrects the averages to
$\hat m_t = m_t/(1 - \beta_1^t)$ and $\hat v_t = v_t/(1 - \beta_2^t)$ and moves the coordinate by
$-\alpha d_t$, with $d_t = \hat m_t/(\sqrt{\hat v_t} + \varepsilon)$, $\varepsilon \ge 0$ and
$x/0 = 0$.

* `firstMoment`, `secondMoment`, `direction`: $m_t$, $v_t$ and $d_t$.
* `largestDirection`: the quantity $L_t = \sqrt{\sum_{k < t} w_k^2/u_k}$, where $w_k$ is the weight
  of $g_{t-k}$ in $\hat m_t$ and $u_k$ is the weight of $g_{t-k}^2$ in $\hat v_t$; for
  $0 \le \beta_1 < 1$, $0 < \beta_2 < 1$, $\varepsilon = 0$ and $t \ge 1$ it is the largest possible
  value of $|d_t|$.
* `firstMoment_eq_sum`, `secondMoment_eq_sum`: $m_t = (1 - \beta_1) \sum_{k < t} \beta_1^k g_{t-k}$,
  and the same for $v_t$ with the squares.
* `direction_mul`: if the gradients and $\varepsilon$ are multiplied by the same $c > 0$, no
  direction changes.
* `direction_one`: the first direction is $d_1 = g_1/(|g_1| + \varepsilon)$, the sign of $g_1$ when
  $\varepsilon = 0$.
* `direction_of_abs_eq`: for gradients of constant size $\sigma > 0$, $\varepsilon = 0$ and $t \ge
  1$, $\hat v_t = \sigma^2$, $d_t = \hat m_t/\sigma$ and $|d_t| \le 1$.
* `integral_variance_direction`, `tendsto_noise_variance`: for $\varepsilon = 0$, $t \ge 1$ and
  random gradients of size $\sigma > 0$, mean $\sigma\rho$ and pairwise uncorrelated, $d_t$ has mean
  $\rho$ and variance $(1 - \rho^2)(1 - \beta_1)(1 + \beta_1^t)/((1 + \beta_1)(1 - \beta_1^t))$,
  which tends to $(1 - \rho^2)(1 - \beta_1)/(1 + \beta_1)$.
* `direction_after_silence`, `tendsto_silence_factor`: for $\varepsilon = 0$, after $t - 1$ zero
  gradients, $d_t$ is the sign of $g_t$ times
  $c_t = ((1 - \beta_1)/(1 - \beta_1^t)) \sqrt{(1 - \beta_2^t)/(1 - \beta_2)}$, and $c_t$ tends to
  $(1 - \beta_1)/\sqrt{1 - \beta_2}$.
* `abs_direction_le`, `tendsto_largestDirection`: for $0 \le \beta_1 < 1$, $0 < \beta_2 < 1$,
  $\varepsilon = 0$ and $t \ge 1$, $|d_t| \le L_t$, with equality for
  $g_{t-k} = (\beta_1/\beta_2)^k$, $0 \le k < t$; for $\beta_1^2 < \beta_2$, $L_t$ tends to
  $(1 - \beta_1)/\sqrt{(1 - \beta_2)(1 - \beta_1^2/\beta_2)}$.

**Reading.** Fix a constant step size $\alpha > 0$. When $\varepsilon = 0$, Adam divides a
bias-corrected exponentially weighted mean of the gradients by the square root of a bias-corrected
exponentially weighted second moment; the two weight sequences need not coincide, and a common
positive scale of the gradients cancels (or of the rewards, when the gradient is proportional to
them). With $\varepsilon = 0$, for pairwise uncorrelated random signs of mean zero and constant
magnitude $\sigma > 0$, the step has mean zero and its root mean square tends to $\alpha \sqrt{(1 -
\beta_1)/(1 + \beta_1)}$, independently of the positive value of $\sigma$. For $\beta_1 = 9/10$ this
is $\alpha/\sqrt{19}$, so the step does not tend to zero in root mean square while this
constant-size noise persists. If $g_1 = \dots = g_{t-1} = 0$ and $g_t \ne 0$, its step magnitude
with $\varepsilon = 0$ is $\alpha c_t$, however small $|g_t| > 0$ is; for the usual constants
$\beta_1 = 9/10$ and $\beta_2 = 999/1000$ this tends to $\alpha\sqrt{10}$. With $\varepsilon = 0$
and $\beta_2 > 0$, every step magnitude is at most $\alpha L_t$; for the usual constants the bound
tends to $\alpha\sqrt{370/7}$. Not claimed: convergence, the effect of $\varepsilon > 0$ beyond the
scale theorem, weight decay, noise whose size changes, several coordinates.

## References

* D. P. Kingma and J. Ba, *Adam: A Method for Stochastic Optimization*, ICLR 2015,
  arXiv:1412.6980v9: Algorithm 1, p. 2; Section 2.1, p. 3; Section 3, equation (1), p. 3 (not read;
  unverified).
* S. J. Reddi, S. Kale and S. Kumar, *On the Convergence of Adam and Beyond*, ICLR 2018,
  arXiv:1904.09237v1: Appendix C, proof of Theorem 3, p. 15 (not read; unverified).
* J. D. Hamilton, *Time Series Analysis*, Princeton University Press, 1994, Section 3.3, equation
  [3.3.10], p. 50 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace Cslib.MachineLearning.AdamStepSizes

/-- **First-moment recurrence for the gradients.** For a real $\beta_1$ and gradients $g_1, g_2,
\dots$ (the value $g_0$ is not used), $m_0 = 0$ and $m_{t+1} = \beta_1 m_t + (1 - \beta_1) g_{t+1}$.

Source: the first moment estimate $m_t$ of Algorithm 1, p. 2, of D. P. Kingma and J. Ba, *Adam: A
Method for Stochastic Optimization*, ICLR 2015, arXiv:1412.6980v9 (not read; unverified). -/
noncomputable def firstMoment (β₁ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β₁ * firstMoment β₁ g t + (1 - β₁) * g (t + 1)

/-- **Second-moment recurrence for the gradients.** For a real $\beta_2$ and gradients $g_1, g_2,
\dots$ (the value $g_0$ is not used), $v_0 = 0$ and $v_{t+1} = \beta_2 v_t + (1 - \beta_2)
g_{t+1}^2$.

Source: the second moment estimate $v_t$ of Algorithm 1, p. 2, of D. P. Kingma and J. Ba, *Adam: A
Method for Stochastic Optimization*, ICLR 2015, arXiv:1412.6980v9 (not read; unverified). -/
noncomputable def secondMoment (β₂ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β₂ * secondMoment β₂ g t + (1 - β₂) * g (t + 1) ^ 2

/-- **Direction of the step.** For reals $\beta_1$, $\beta_2$, $\varepsilon$, gradients $g$ and a
time $t$, $d_t = \hat m_t/(\sqrt{\hat v_t} + \varepsilon)$ with $\hat m_t = m_t/(1 - \beta_1^t)$ and
$\hat v_t = v_t/(1 - \beta_2^t)$, each quotient read as $0$ when its denominator is $0$ and $\sqrt
x$ read as $0$ for $x < 0$; the step of Adam with the step size $\alpha$ is $-\alpha d_t$.

Source: the update of Algorithm 1, p. 2, of D. P. Kingma and J. Ba, *Adam: A Method for Stochastic
Optimization*, ICLR 2015, arXiv:1412.6980v9, with both bias corrections and $\varepsilon$ outside
the square root (not read; unverified). -/
noncomputable def direction (β₁ β₂ ε : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  firstMoment β₁ g t / (1 - β₁ ^ t) / (Real.sqrt (secondMoment β₂ g t / (1 - β₂ ^ t)) + ε)

/-- **Largest direction.** For reals $\beta_1$, $\beta_2$ and a time $t$, the number

$$\sqrt{\sum_{k < t} \frac{w_k^2}{u_k}}, \qquad w_k = \frac{(1 - \beta_1)\beta_1^k}{1 - \beta_1^t},
  \quad u_k = \frac{(1 - \beta_2)\beta_2^k}{1 - \beta_2^t},$$

with $x/0 = 0$ and $\sqrt x = 0$ for $x < 0$, where $w_k$ is the weight of $g_{t-k}$ in $\hat m_t$
and $u_k$ is the weight of $g_{t-k}^2$ in $\hat v_t$. For $0 \le \beta_1 < 1$, $0 < \beta_2 < 1$,
$\varepsilon = 0$ and $t \ge 1$ it is the largest possible value of $|d_t|$.

Source: introduced here. -/
noncomputable def largestDirection (β₁ β₂ : ℝ) (t : ℕ) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.range t,
    ((1 - β₁) * β₁ ^ k / (1 - β₁ ^ t)) ^ 2 / ((1 - β₂) * β₂ ^ k / (1 - β₂ ^ t)))

/-- **For every real $\beta_1$, the first-moment recurrence gives $m_t = (1 - \beta_1) \sum_{k < t}
\beta_1^k g_{t-k}$.** For every real $\beta_1$, gradients $g$ and time $t$, $m_t = (1 - \beta_1)
\sum_{k < t} \beta_1^k g_{t-k}$.

Source: the expansion of the second moment in Section 3, equation (1), p. 3, of D. P. Kingma and J.
Ba, *Adam: A Method for Stochastic Optimization*, ICLR 2015, arXiv:1412.6980v9, which says that the
first moment is completely analogous (not read; unverified). Derived here: the identity for every
real $\beta_1$, indexed by lag, with its proof. -/
theorem firstMoment_eq_sum (β₁ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    firstMoment β₁ g t = (1 - β₁) * ∑ k ∈ Finset.range t, β₁ ^ k * g (t - k) := by
  induction t with
  | zero => simp [firstMoment]
  | succ t ih =>
    rw [firstMoment, ih, Finset.sum_range_succ']
    simp only [pow_succ, Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- **For every real $\beta_2$, the second-moment recurrence gives $v_t = (1 - \beta_2) \sum_{k < t}
\beta_2^k g_{t-k}^2$.** For every real $\beta_2$, gradients $g$ and time $t$, $v_t = (1 - \beta_2)
\sum_{k < t} \beta_2^k g_{t-k}^2$.

Source: Section 3, equation (1), p. 3, of D. P. Kingma and J. Ba, *Adam: A Method for Stochastic
Optimization*, ICLR 2015, arXiv:1412.6980v9 (not read; unverified), which states $v_t = (1 -
\beta_2) \sum_{i \le t} \beta_2^{t-i} g_i^2$. Derived here: the identity for every real $\beta_2$,
indexed by lag, with its proof. -/
theorem secondMoment_eq_sum (β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    secondMoment β₂ g t = (1 - β₂) * ∑ k ∈ Finset.range t, β₂ ^ k * g (t - k) ^ 2 := by
  induction t with
  | zero => simp [secondMoment]
  | succ t ih =>
    rw [secondMoment, ih, Finset.sum_range_succ']
    simp only [pow_succ, Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- **If the gradients and $\varepsilon$ are multiplied by the same $c > 0$, no direction $d_t$
changes.** For reals $\beta_1$, $\beta_2$, $\varepsilon$, gradients $g$, a real $c > 0$ and every
time $t$, the direction computed from the gradients $c g_i$ with the constant $c\varepsilon$ equals
the direction computed from $g$ with $\varepsilon$. In particular, for $\varepsilon = 0$ a constant
factor $c > 0$ on the gradients changes no step.

Source: for $\varepsilon = 0$, the invariance of the step under a rescaling of the gradients is
stated and shown in Section 2.1, p. 3, of D. P. Kingma and J. Ba, *Adam: A Method for Stochastic
Optimization*, ICLR 2015, arXiv:1412.6980v9 (not read; unverified). Derived here: this form, with
$\varepsilon$ rescaled too, with its proof. -/
theorem direction_mul (β₁ β₂ ε : ℝ) (g : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (t : ℕ) :
    direction β₁ β₂ (c * ε) (fun i ↦ c * g i) t = direction β₁ β₂ ε g t := by
  have hm : firstMoment β₁ (fun i ↦ c * g i) t = c * firstMoment β₁ g t := by
    rw [firstMoment_eq_sum, firstMoment_eq_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hv : secondMoment β₂ (fun i ↦ c * g i) t = c ^ 2 * secondMoment β₂ g t := by
    rw [secondMoment_eq_sum, secondMoment_eq_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  unfold direction
  rw [hm, hv, show c ^ 2 * secondMoment β₂ g t / (1 - β₂ ^ t) =
      c ^ 2 * (secondMoment β₂ g t / (1 - β₂ ^ t)) from mul_div_assoc _ _ _,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, ← mul_add, mul_div_assoc,
    mul_div_mul_left _ _ hc.ne']

/-- **For $\beta_1 \ne 1$ and $\beta_2 \ne 1$ the first direction is
$d_1 = g_1/(|g_1| + \varepsilon)$, and for $\varepsilon = 0$ and $g_1 \ne 0$ it has absolute value
$1$.** For reals $\beta_1 \ne 1$, $\beta_2 \ne 1$ and $\varepsilon$, and gradients $g$:

1. $d_1 = g_1/(|g_1| + \varepsilon)$;
2. if $g_1 \ne 0$, the direction with $\varepsilon = 0$ satisfies $|d_1| = 1$: it is the sign of
   $g_1$, whatever its size.

Source: derived here. -/
theorem direction_one {β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 1) (hβ₂ : β₂ ≠ 1) (ε : ℝ) (g : ℕ → ℝ) :
    direction β₁ β₂ ε g 1 = g 1 / (|g 1| + ε) ∧ (g 1 ≠ 0 → |direction β₁ β₂ 0 g 1| = 1) := by
  have h1 : (1 : ℝ) - β₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hβ₁)
  have h2 : (1 : ℝ) - β₂ ≠ 0 := sub_ne_zero.2 (Ne.symm hβ₂)
  have hm : firstMoment β₁ g 1 / (1 - β₁ ^ 1) = g 1 := by
    simp only [firstMoment, mul_zero, zero_add, pow_one]
    field_simp
  have hv : secondMoment β₂ g 1 / (1 - β₂ ^ 1) = g 1 ^ 2 := by
    simp only [secondMoment, mul_zero, zero_add, pow_one]
    field_simp
  have hd : ∀ ε', direction β₁ β₂ ε' g 1 = g 1 / (|g 1| + ε') := by
    intro ε'
    rw [direction, hm, hv, Real.sqrt_sq_eq_abs]
  refine ⟨hd ε, fun hg ↦ ?_⟩
  rw [hd 0, add_zero, abs_div, abs_abs, div_self (abs_ne_zero.2 hg)]

/-- **For $0 \le \beta_1 < 1$, $0 \le \beta_2 < 1$, gradients of constant size $|g_i| = \sigma > 0$,
$\varepsilon = 0$ and $t \ge 1$, $\hat v_t = \sigma^2$, $d_t = \hat m_t/\sigma$ and $|d_t| \le 1$.**
For $0 \le \beta_1 < 1$, $0 \le \beta_2 < 1$ and gradients $g_1, g_2, \dots$ let $m_t$ and $v_t$ be
the averages of the gradients and of their squares, $\hat m_t = m_t/(1 - \beta_1^t)$,
$\hat v_t = v_t/(1 - \beta_2^t)$, and $d_t = \hat m_t/(\sqrt{\hat v_t} + \varepsilon)$, so that the
step is $-\alpha d_t$. Assume $|g_i| = \sigma$ for every $i \ge 1$, with $\sigma > 0$, and
$t \ge 1$. Then:

1. $\hat v_t = \sigma^2$;
2. with $\varepsilon = 0$, $d_t = \hat m_t/\sigma$;
3. with $\varepsilon = 0$, $|d_t| \le 1$.

Source: derived here. -/
theorem direction_of_abs_eq {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂)
    (hβ₂1 : β₂ < 1) {σ : ℝ} (hσ : 0 < σ) {g : ℕ → ℝ} (hg : ∀ i, 1 ≤ i → |g i| = σ) {t : ℕ}
    (ht : 1 ≤ t) :
    secondMoment β₂ g t / (1 - β₂ ^ t) = σ ^ 2 ∧
      direction β₁ β₂ 0 g t = firstMoment β₁ g t / (1 - β₁ ^ t) / σ ∧
      |direction β₁ β₂ 0 g t| ≤ 1 := by
  have ht0 : t ≠ 0 := by omega
  have hb2 : β₂ ^ t < 1 := pow_lt_one₀ hβ₂0 hβ₂1 ht0
  have hb1 : β₁ ^ t < 1 := pow_lt_one₀ hβ₁0 hβ₁1 ht0
  have hsq : ∀ k ∈ Finset.range t, g (t - k) ^ 2 = σ ^ 2 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← sq_abs, hg (t - k) (by omega)]
  have hv : secondMoment β₂ g t / (1 - β₂ ^ t) = σ ^ 2 := by
    rw [secondMoment_eq_sum, Finset.sum_congr rfl fun k hk ↦ by rw [hsq k hk], ← Finset.sum_mul,
      geom_sum_eq hβ₂1.ne]
    field_simp
    have : (β₂ - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hd : direction β₁ β₂ 0 g t = firstMoment β₁ g t / (1 - β₁ ^ t) / σ := by
    rw [direction, hv, Real.sqrt_sq hσ.le, add_zero]
  refine ⟨hv, hd, ?_⟩
  -- The bias-corrected first moment is an average of values in `[-σ, σ]`.
  have hm : |firstMoment β₁ g t| ≤ σ * (1 - β₁ ^ t) := by
    rw [firstMoment_eq_sum, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - β₁)]
    have hsum : |∑ k ∈ Finset.range t, β₁ ^ k * g (t - k)| ≤
        ∑ k ∈ Finset.range t, β₁ ^ k * σ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [Finset.mem_range] at hk
      rw [abs_mul, abs_of_nonneg (pow_nonneg hβ₁0 k), hg (t - k) (by omega)]
    have hgeom : (1 - β₁) * ∑ k ∈ Finset.range t, β₁ ^ k * σ = σ * (1 - β₁ ^ t) := by
      rw [← Finset.sum_mul, geom_sum_eq hβ₁1.ne]
      have : (β₁ - 1) ≠ 0 := by linarith
      field_simp
      ring
    calc (1 - β₁) * |∑ k ∈ Finset.range t, β₁ ^ k * g (t - k)|
        ≤ (1 - β₁) * ∑ k ∈ Finset.range t, β₁ ^ k * σ :=
          mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = σ * (1 - β₁ ^ t) := hgeom
  rw [hd, abs_div, abs_div, abs_of_pos hσ, abs_of_pos (by linarith : (0 : ℝ) < 1 - β₁ ^ t),
    div_div, div_le_one (mul_pos (by linarith) hσ)]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **For $0 \le \beta_1 < 1$, $0 \le \beta_2 < 1$, $\varepsilon = 0$, $t \ge 1$ and random
gradients of size $\sigma > 0$, mean $\sigma\rho$ and pairwise uncorrelated, the direction $d_t$ has
mean $\rho$ and variance
$(1 - \rho^2)(1 - \beta_1)(1 + \beta_1^t)/((1 + \beta_1)(1 - \beta_1^t))$.** Let $(\Omega, P)$ be a
probability space, $0 \le \beta_1 < 1$, $0 \le \beta_2 < 1$, $\sigma > 0$, $\rho$ real, and
$G_1, G_2, \dots$ measurable real random variables with $|G_i| = \sigma$ everywhere,
$\mathbb E G_i = \sigma\rho$ and $\operatorname{Cov}(G_i, G_j) = 0$ for $i \ne j$, so that $\rho$ is
the ratio of the mean gradient to its size; let $d_t$ be the direction with $\varepsilon = 0$
computed from $G_1, G_2, \dots$, and $t \ge 1$. Then:

1. $\mathbb E d_t = \rho$;
2. $\operatorname{Var} d_t = (1 - \rho^2)(1 - \beta_1)(1 + \beta_1^t)/q_t$, with
   $q_t = (1 + \beta_1)(1 - \beta_1^t)$.

Source: item 2 is, with the weights $(1 - \beta_1)\beta_1^k/((1 - \beta_1^t)\sigma)$, the variance
of a weighted sum of pairwise uncorrelated variables of the common variance $\sigma^2(1 - \rho^2)$,
as for a moving average of uncorrelated noise: J. D. Hamilton, *Time Series Analysis*, Princeton
University Press, 1994, Section 3.3, equation [3.3.10], p. 50 (not read; unverified). Derived here:
item 1, and the evaluation of this variance for the weights of Adam, with their proofs. -/
theorem integral_variance_direction [IsProbabilityMeasure μ] {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁)
    (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) {σ ρ : ℝ} (hσ : 0 < σ) {G : ℕ → Ω → ℝ}
    (hGm : ∀ i, Measurable (G i)) (hG : ∀ i ω, 1 ≤ i → |G i ω| = σ)
    (hmean : ∀ i, 1 ≤ i → μ[G i] = σ * ρ)
    (hcov : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → cov[G i, G j; μ] = 0) {t : ℕ} (ht : 1 ≤ t) :
    μ[fun ω ↦ direction β₁ β₂ 0 (fun i ↦ G i ω) t] = ρ ∧
      Var[fun ω ↦ direction β₁ β₂ 0 (fun i ↦ G i ω) t; μ] =
        (1 - ρ ^ 2) * ((1 - β₁) * (1 + β₁ ^ t)) / ((1 + β₁) * (1 - β₁ ^ t)) := by
  have ht0 : t ≠ 0 := by omega
  have hb1 : β₁ ^ t < 1 := pow_lt_one₀ hβ₁0 hβ₁1 ht0
  set D := 1 - β₁ ^ t with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  set a : ℕ → ℝ := fun k ↦ (1 - β₁) * β₁ ^ k / (D * σ) with ha
  -- The direction is a weighted sum of the gradients.
  have hd : (fun ω ↦ direction β₁ β₂ 0 (fun i ↦ G i ω) t) =
      fun ω ↦ ∑ k ∈ Finset.range t, a k * G (t - k) ω := by
    funext ω
    rw [(direction_of_abs_eq hβ₁0 hβ₁1 hβ₂0 hβ₂1 hσ (fun i hi ↦ hG i ω hi) ht).2.1,
      firstMoment_eq_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ha, hD]
    field_simp
  have hmem : ∀ i, 1 ≤ i → MemLp (G i) 2 μ := fun i hi ↦
    MemLp.of_bound (hGm i).aestronglyMeasurable σ (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, hG i ω hi])
  have hidx : ∀ k ∈ Finset.range t, 1 ≤ t - k := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    omega
  have hgeom1 : (1 - β₁) * ∑ k ∈ Finset.range t, β₁ ^ k = D := by
    rw [geom_sum_eq hβ₁1.ne, hD]
    have : β₁ - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hd]
  constructor
  · -- The mean.
    rw [integral_finsetSum _ fun k hk ↦ ((hmem _ (hidx k hk)).integrable one_le_two).const_mul _]
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [integral_const_mul, hmean _ (hidx k hk)]]
    have : ∑ k ∈ Finset.range t, a k * (σ * ρ) =
        ρ / D * ((1 - β₁) * ∑ k ∈ Finset.range t, β₁ ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [ha]
      field_simp
    rw [this, hgeom1]
    field_simp
  · -- The variance.
    have hX : ∀ k ∈ Finset.range t, MemLp (fun ω ↦ a k * G (t - k) ω) 2 μ := fun k hk ↦
      (hmem _ (hidx k hk)).const_mul _
    rw [variance_fun_sum' hX]
    have hvarG : ∀ i, 1 ≤ i → Var[G i; μ] = σ ^ 2 - (σ * ρ) ^ 2 := by
      intro i hi
      rw [variance_eq_sub (hmem i hi), hmean i hi]
      congr 1
      have : (G i ^ 2) = fun _ ↦ σ ^ 2 := by
        funext ω
        simp only [Pi.pow_apply]
        rw [← sq_abs, hG i ω hi]
      rw [this, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hcovjk : ∀ j ∈ Finset.range t, ∀ k ∈ Finset.range t,
        cov[fun ω ↦ a j * G (t - j) ω, fun ω ↦ a k * G (t - k) ω; μ] =
          if j = k then a k ^ 2 * (σ ^ 2 - (σ * ρ) ^ 2) else 0 := by
      intro j hj k hk
      rw [covariance_const_mul_left, covariance_const_mul_right]
      split_ifs with hjk
      · subst hjk
        rw [covariance_self (hmem _ (hidx j hj)).aemeasurable, hvarG _ (hidx j hj)]
        ring
      · have hne : t - j ≠ t - k := by
          rw [Finset.mem_range] at hj hk
          omega
        rw [hcov _ _ (hidx j hj) (hidx k hk) hne]
        ring
    rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ hcovjk j hj k hk]
    simp only [Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left_of_eq_true _ _ (eq_true
      (Finset.mem_range.1 hj))]]
    -- The sum of the squared weights.
    have hsq : ∑ k ∈ Finset.range t, a k ^ 2 * (σ ^ 2 - (σ * ρ) ^ 2) =
        (1 - ρ ^ 2) * (1 - β₁) ^ 2 / D ^ 2 * ∑ k ∈ Finset.range t, (β₁ ^ 2) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [ha]
      rw [← pow_mul, mul_comm 2 k, pow_mul]
      field_simp
    have hb2 : β₁ ^ 2 ≠ 1 := by nlinarith
    rw [hsq, geom_sum_eq hb2, hD]
    have h1 : (1 : ℝ) + β₁ ≠ 0 := by linarith
    have h2 : (β₁ ^ 2 - 1) ≠ 0 := sub_ne_zero.2 hb2
    have h3 : (1 : ℝ) - β₁ ^ t ≠ 0 := hDpos.ne'
    field_simp
    ring

/-- **For $0 \le \beta_1 < 1$ and every real $\rho$, the expression $(1 - \rho^2)(1 - \beta_1)(1 +
\beta_1^t)/((1 + \beta_1)(1 - \beta_1^t))$ tends to $(1 - \rho^2)(1 - \beta_1)/(1 + \beta_1)$ as $t
\to \infty$.** For random gradients of size $\sigma > 0$, mean $\sigma\rho$ and pairwise
uncorrelated, with $\varepsilon = 0$ and $0 \le \beta_2 < 1$, this expression is the variance of the
direction for $t \ge 1$. For $\rho = 0$ and $\beta_1 = 9/10$ the limit is $1/19$.

Source: derived here. -/
theorem tendsto_noise_variance {β₁ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (ρ : ℝ) :
    Tendsto (fun t : ℕ ↦ (1 - ρ ^ 2) * ((1 - β₁) * (1 + β₁ ^ t)) / ((1 + β₁) * (1 - β₁ ^ t)))
      atTop (𝓝 ((1 - ρ ^ 2) * (1 - β₁) / (1 + β₁))) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hβ₁0 hβ₁1
  have hnum : Tendsto (fun t : ℕ ↦ (1 - ρ ^ 2) * ((1 - β₁) * (1 + β₁ ^ t))) atTop
      (𝓝 ((1 - ρ ^ 2) * ((1 - β₁) * (1 + 0)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.add h1))
  have hden : Tendsto (fun t : ℕ ↦ (1 + β₁) * (1 - β₁ ^ t)) atTop (𝓝 ((1 + β₁) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
  convert hnum.div hden (by simp; linarith) using 2
  ring

/-- **For $0 \le \beta_1 < 1$, $0 \le \beta_2 < 1$, $\varepsilon = 0$, $t \ge 1$ and
$g_1 = \dots = g_{t-1} = 0$, the direction is
$d_t = (g_t/|g_t|) \cdot ((1 - \beta_1)/(1 - \beta_1^t)) \sqrt{(1 - \beta_2^t)/(1 - \beta_2)}$.**
For $0 \le \beta_1 < 1$, $0 \le \beta_2 < 1$ and gradients $g_1, g_2, \dots$ let $m_t$ and $v_t$ be
the averages of the gradients and of their squares, $\hat m_t = m_t/(1 - \beta_1^t)$,
$\hat v_t = v_t/(1 - \beta_2^t)$, and $d_t = \hat m_t/(\sqrt{\hat v_t} + \varepsilon)$, so that the
step is $-\alpha d_t$. Assume $t \ge 1$ and $g_i = 0$ for $1 \le i < t$. Then, with
$\varepsilon = 0$,

$$d_t = \frac{g_t}{|g_t|} \cdot \frac{1 - \beta_1}{1 - \beta_1^t}
  \sqrt{\frac{1 - \beta_2^t}{1 - \beta_2}},$$

which is $0$ when $g_t = 0$.

Source: the case of a gradient that is zero at all earlier steps, with the value $(1 -
\beta_1)/\sqrt{1 - \beta_2}$, is named in Section 2.1, p. 3, of D. P. Kingma and J. Ba, *Adam: A
Method for Stochastic Optimization*, ICLR 2015, arXiv:1412.6980v9 (not read; unverified). Derived
here: the exact direction for every $t \ge 1$, including $g_t = 0$, with its proof. -/
theorem direction_after_silence {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂)
    (hβ₂1 : β₂ < 1) {g : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) (hzero : ∀ i, 1 ≤ i → i < t → g i = 0) :
    direction β₁ β₂ 0 g t =
      g t / |g t| * ((1 - β₁) / (1 - β₁ ^ t) * Real.sqrt ((1 - β₂ ^ t) / (1 - β₂))) := by
  have ht0 : t ≠ 0 := by omega
  have hb2 : β₂ ^ t < 1 := pow_lt_one₀ hβ₂0 hβ₂1 ht0
  have hb1 : β₁ ^ t < 1 := pow_lt_one₀ hβ₁0 hβ₁1 ht0
  -- Only the last gradient is nonzero.
  have hz : ∀ k ∈ Finset.range t, k ≠ 0 → g (t - k) = 0 := by
    intro k hk hk0
    rw [Finset.mem_range] at hk
    exact hzero (t - k) (by omega) (by omega)
  have h0 : (0 : ℕ) ∈ Finset.range t := Finset.mem_range.2 (by omega)
  have hm : firstMoment β₁ g t = (1 - β₁) * g t := by
    rw [firstMoment_eq_sum, Finset.sum_eq_single_of_mem 0 h0 fun k hk hk0 ↦ by rw [hz k hk hk0,
      mul_zero]]
    simp
  have hv : secondMoment β₂ g t = (1 - β₂) * g t ^ 2 := by
    have hzk : ∀ k ∈ Finset.range t, k ≠ 0 → β₂ ^ k * g (t - k) ^ 2 = 0 := fun k hk hk0 ↦ by
      rw [hz k hk hk0]
      ring
    rw [secondMoment_eq_sum, Finset.sum_eq_single_of_mem 0 h0 hzk]
    simp
  have hA : 0 < (1 - β₂) / (1 - β₂ ^ t) := div_pos (by linarith) (by linarith)
  unfold direction
  rw [hm, hv, add_zero]
  by_cases hg : g t = 0
  · simp [hg]
  have hsq : Real.sqrt ((1 - β₂) * g t ^ 2 / (1 - β₂ ^ t)) =
      |g t| * Real.sqrt ((1 - β₂) / (1 - β₂ ^ t)) := by
    rw [show (1 - β₂) * g t ^ 2 / (1 - β₂ ^ t) = g t ^ 2 * ((1 - β₂) / (1 - β₂ ^ t)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hinv : Real.sqrt ((1 - β₂ ^ t) / (1 - β₂)) = (Real.sqrt ((1 - β₂) / (1 - β₂ ^ t)))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rw [hsq, hinv]
  have hs : 0 < Real.sqrt ((1 - β₂) / (1 - β₂ ^ t)) := Real.sqrt_pos.2 hA
  have hgabs : 0 < |g t| := abs_pos.2 hg
  field_simp

/-- **For $0 \le \beta_1 < 1$ and $0 \le \beta_2 < 1$, the factor
$((1 - \beta_1)/(1 - \beta_1^t)) \sqrt{(1 - \beta_2^t)/(1 - \beta_2)}$ of the first direction after
a silence tends to $(1 - \beta_1)/\sqrt{1 - \beta_2}$ as $t \to \infty$.** For $0 \le \beta_1 < 1$
and $0 \le \beta_2 < 1$, the factor
$c_t = ((1 - \beta_1)/(1 - \beta_1^t)) \sqrt{(1 - \beta_2^t)/(1 - \beta_2)}$ tends to
$(1 - \beta_1)/\sqrt{1 - \beta_2}$ as $t \to \infty$. For $\beta_1 = 9/10$ and $\beta_2 = 999/1000$
the limit is $\sqrt{10}$.

Source: the limit $(1 - \beta_1)/\sqrt{1 - \beta_2}$ is the value of the step after zero gradients
given in Section 2.1, p. 3, of D. P. Kingma and J. Ba, *Adam: A Method for Stochastic Optimization*,
ICLR 2015, arXiv:1412.6980v9 (not read; unverified). Derived here: the convergence of $c_t$ to it,
with its proof. -/
theorem tendsto_silence_factor {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂)
    (hβ₂1 : β₂ < 1) :
    Tendsto (fun t : ℕ ↦ (1 - β₁) / (1 - β₁ ^ t) * Real.sqrt ((1 - β₂ ^ t) / (1 - β₂))) atTop
      (𝓝 ((1 - β₁) / Real.sqrt (1 - β₂))) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hβ₁0 hβ₁1
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hβ₂0 hβ₂1
  have hA : Tendsto (fun t : ℕ ↦ (1 - β₁) / (1 - β₁ ^ t)) atTop (𝓝 ((1 - β₁) / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub h1) (by norm_num)
  have hB : Tendsto (fun t : ℕ ↦ Real.sqrt ((1 - β₂ ^ t) / (1 - β₂))) atTop
      (𝓝 (Real.sqrt ((1 - 0) / (1 - β₂)))) :=
    ((tendsto_const_nhds.sub h2).div_const _).sqrt
  convert hA.mul hB using 2
  simp only [sub_zero, div_one, one_div, Real.sqrt_inv]
  rw [div_eq_mul_inv]

/-- **For $0 \le \beta_1 < 1$, $0 < \beta_2 < 1$, $\varepsilon = 0$ and $t \ge 1$, every direction
satisfies $|d_t| \le L_t = \sqrt{\sum_{k < t} w_k^2/u_k}$, where $w_k$ is the weight of $g_{t-k}$ in
$\hat m_t$ and $u_k$ is the weight of $g_{t-k}^2$ in $\hat v_t$, with equality for the gradients
$g_i = (\beta_1/\beta_2)^{t-i}$.** For $0 \le \beta_1 < 1$, $0 \le \beta_2 < 1$ and gradients
$g_1, g_2, \dots$ let $m_t$ and $v_t$ be the averages of the gradients and of their squares,
$\hat m_t = m_t/(1 - \beta_1^t)$, $\hat v_t = v_t/(1 - \beta_2^t)$, and
$d_t = \hat m_t/(\sqrt{\hat v_t} + \varepsilon)$, so that the step is $-\alpha d_t$. Assume
$\beta_2 > 0$ and $t \ge 1$. Then, with $\varepsilon = 0$:

1. $|d_t| \le L_t$ for all gradients;
2. equality is attained by $g_{t-k} = (\beta_1/\beta_2)^k$ for $0 \le k < t$, that is
   $g_i = (\beta_1/\beta_2)^{t-i}$; going one step farther into the past multiplies the gradient by
   $\beta_1/\beta_2$.

Source: without the bias corrections, item 1 is, up to their constants, the bound $|m_t| \le (1 -
\beta_1)\sqrt{\sum_k \beta_2^k g_{t-k}^2}\sqrt{\sum_k (\beta_1^2/\beta_2)^k}$ proved by the
Cauchy–Schwarz inequality in the proof of Theorem 3, Appendix C, p. 15, of S. J. Reddi, S. Kale and
S. Kumar, *On the Convergence of Adam and Beyond*, ICLR 2018, arXiv:1904.09237v1 (not read;
unverified). Derived here: item 1 with the bias corrections and the equality of item 2, with their
proofs. -/
theorem abs_direction_le {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂)
    (hβ₂1 : β₂ < 1) (g : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    |direction β₁ β₂ 0 g t| ≤ largestDirection β₁ β₂ t ∧
      direction β₁ β₂ 0 (fun i ↦ (β₁ / β₂) ^ (t - i)) t = largestDirection β₁ β₂ t := by
  have ht0 : t ≠ 0 := by omega
  have hb1 : β₁ ^ t < 1 := pow_lt_one₀ hβ₁0 hβ₁1 ht0
  have hb2 : β₂ ^ t < 1 := pow_lt_one₀ hβ₂0.le hβ₂1 ht0
  set D₁ := 1 - β₁ ^ t with hD₁
  set D₂ := 1 - β₂ ^ t with hD₂
  have hD₁pos : 0 < D₁ := by rw [hD₁]; linarith
  have hD₂pos : 0 < D₂ := by rw [hD₂]; linarith
  set w : ℕ → ℝ := fun k ↦ (1 - β₁) * β₁ ^ k / D₁ with hw
  set u : ℕ → ℝ := fun k ↦ (1 - β₂) * β₂ ^ k / D₂ with hu
  have hupos : ∀ k, 0 < u k := fun k ↦
    div_pos (mul_pos (by linarith) (pow_pos hβ₂0 k)) hD₂pos
  set S := ∑ k ∈ Finset.range t, w k ^ 2 / u k with hS
  have hlarge : largestDirection β₁ β₂ t = Real.sqrt S := rfl
  -- The bias-corrected moments as weighted sums.
  have hmhat : ∀ x : ℕ → ℝ,
      firstMoment β₁ x t / D₁ = ∑ k ∈ Finset.range t, w k * x (t - k) := by
    intro x
    rw [firstMoment_eq_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hw]
    field_simp
  have hvhat : ∀ x : ℕ → ℝ,
      secondMoment β₂ x t / D₂ = ∑ k ∈ Finset.range t, u k * x (t - k) ^ 2 := by
    intro x
    rw [secondMoment_eq_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hu]
    field_simp
  have hdir : ∀ x : ℕ → ℝ, direction β₁ β₂ 0 x t =
      (∑ k ∈ Finset.range t, w k * x (t - k)) /
        Real.sqrt (∑ k ∈ Finset.range t, u k * x (t - k) ^ 2) := by
    intro x
    rw [direction, ← hD₁, ← hD₂, hmhat, hvhat, add_zero]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hupos k).le
  constructor
  · -- Cauchy–Schwarz.
    rw [hdir, hlarge]
    set V := ∑ k ∈ Finset.range t, u k * g (t - k) ^ 2 with hV
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hupos k).le (sq_nonneg _)
    have hcs : (∑ k ∈ Finset.range t, w k * g (t - k)) ^ 2 ≤ S * V := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
        (fun k ↦ w k / Real.sqrt (u k)) (fun k ↦ Real.sqrt (u k) * g (t - k))
      have e1 : ∀ k, w k / Real.sqrt (u k) * (Real.sqrt (u k) * g (t - k)) = w k * g (t - k) :=
        fun k ↦ by
          have := (Real.sqrt_pos.2 (hupos k)).ne'
          field_simp
      have e2 : ∀ k, (w k / Real.sqrt (u k)) ^ 2 = w k ^ 2 / u k := fun k ↦ by
        rw [div_pow, Real.sq_sqrt (hupos k).le]
      have e3 : ∀ k, (Real.sqrt (u k) * g (t - k)) ^ 2 = u k * g (t - k) ^ 2 := fun k ↦ by
        rw [mul_pow, Real.sq_sqrt (hupos k).le]
      simp only [e1, e2, e3] at h
      exact h
    rcases hV0.eq_or_lt with hV00 | hVpos
    · rw [← hV00, Real.sqrt_zero, div_zero, abs_zero]
      exact Real.sqrt_nonneg _
    · have hsV : 0 < Real.sqrt V := Real.sqrt_pos.2 hVpos
      rw [abs_div, abs_of_pos hsV, div_le_iff₀ hsV, ← Real.sqrt_mul hS0]
      exact Real.abs_le_sqrt hcs
  · -- The geometric sequence with backward ratio `β₁/β₂` attains the bound.
    rw [hdir, hlarge]
    set C := (1 - β₁) * D₂ / (D₁ * (1 - β₂)) with hC
    have hCpos : 0 < C := div_pos (mul_pos (by linarith) hD₂pos) (mul_pos hD₁pos (by linarith))
    have hratio : ∀ k, w k / u k = C * (β₁ / β₂) ^ k := fun k ↦ by
      simp only [hw, hu, hC]
      have : β₂ ^ k ≠ 0 := (pow_pos hβ₂0 k).ne'
      have : (1 : ℝ) - β₂ ≠ 0 := by linarith
      rw [div_pow]
      field_simp
    have hidx : ∀ k ∈ Finset.range t, (β₁ / β₂) ^ (t - (t - k)) = (β₁ / β₂) ^ k := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [Nat.sub_sub_self hk.le]
    have hnum : ∑ k ∈ Finset.range t, w k * (β₁ / β₂) ^ (t - (t - k)) = S / C := by
      rw [hS, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hidx k hk]
      have hk := hratio k
      have hu0 := (hupos k).ne'
      rw [eq_div_iff hCpos.ne', mul_assoc, mul_comm _ C, ← hk]
      field_simp
    have hden : ∑ k ∈ Finset.range t, u k * ((β₁ / β₂) ^ (t - (t - k))) ^ 2 = S / C ^ 2 := by
      rw [hS, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hidx k hk]
      have hk := hratio k
      have hu0 := (hupos k).ne'
      have hr : (β₁ / β₂) ^ k = w k / u k / C := by
        rw [hk]
        field_simp
      rw [hr]
      field_simp
    rw [hnum, hden]
    have hSpos : 0 < S := by
      have h0 : (0 : ℕ) ∈ Finset.range t := Finset.mem_range.2 (by omega)
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun k _ ↦ div_nonneg (sq_nonneg (w k)) (hupos k).le) h0)
      refine div_pos (pow_pos ?_ 2) (hupos 0)
      simp only [hw, pow_zero, mul_one]
      exact div_pos (by linarith) hD₁pos
    rw [Real.sqrt_div' _ (sq_nonneg C), Real.sqrt_sq hCpos.le, div_div_div_cancel_right₀
      hCpos.ne', Real.div_sqrt]

/-- **For $0 \le \beta_1 < 1$, $0 < \beta_2 < 1$ and $\beta_1^2 < \beta_2$, the largest possible
value $L_t$ of $|d_t|$ with $\varepsilon = 0$ tends to
$(1 - \beta_1)/\sqrt{(1 - \beta_2)(1 - \beta_1^2/\beta_2)}$ as $t \to \infty$.** For
$0 \le \beta_1 < 1$, $0 < \beta_2 < 1$ and $\beta_1^2 < \beta_2$, the number
$L_t = \sqrt{\sum_{k < t} w_k^2/u_k}$, where $w_k$ is the weight of $g_{t-k}$ in $\hat m_t$ and
$u_k$ is the weight of $g_{t-k}^2$ in $\hat v_t$, tends to
$(1 - \beta_1)/\sqrt{(1 - \beta_2)(1 - \beta_1^2/\beta_2)}$ as $t \to \infty$. For $\beta_1 = 9/10$
and $\beta_2 = 999/1000$ the limit is $\sqrt{370/7}$.

Source: the limit $(1 - \beta_1)/\sqrt{(1 - \beta_2)(1 - \beta_1^2/\beta_2)} = (1 -
\beta_1)\sqrt{\beta_2/((1 - \beta_2)(\beta_2 - \beta_1^2))}$ is the bound in the proof of Theorem 3,
Appendix C, p. 15, of S. J. Reddi, S. Kale and S. Kumar, *On the Convergence of Adam and Beyond*,
ICLR 2018, arXiv:1904.09237v1 (not read; unverified). Derived here: the convergence of $L_t$ to it,
with its proof. -/
theorem tendsto_largestDirection {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂)
    (hβ₂1 : β₂ < 1) (h : β₁ ^ 2 < β₂) :
    Tendsto (largestDirection β₁ β₂) atTop
      (𝓝 ((1 - β₁) / Real.sqrt ((1 - β₂) * (1 - β₁ ^ 2 / β₂)))) := by
  set q := β₁ ^ 2 / β₂ with hq
  have hq0 : 0 ≤ q := div_nonneg (sq_nonneg _) hβ₂0.le
  have hq1 : q < 1 := by rw [hq, div_lt_one hβ₂0]; exact h
  -- The sum in the bound is a geometric sum times a factor.
  set A : ℕ → ℝ := fun t ↦ (1 - β₁) ^ 2 * (1 - β₂ ^ t) / ((1 - β₁ ^ t) ^ 2 * (1 - β₂)) with hA
  have hS : ∀ t, 1 ≤ t → largestDirection β₁ β₂ t =
      Real.sqrt (A t * ∑ k ∈ Finset.range t, q ^ k) := by
    intro t ht
    have ht0 : t ≠ 0 := by omega
    have hb1 : β₁ ^ t < 1 := pow_lt_one₀ hβ₁0 hβ₁1 ht0
    have hb2 : β₂ ^ t < 1 := pow_lt_one₀ hβ₂0.le hβ₂1 ht0
    rw [largestDirection, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hA, hq]
    have : β₂ ^ k ≠ 0 := (pow_pos hβ₂0 k).ne'
    have : (1 : ℝ) - β₁ ^ t ≠ 0 := by linarith
    have : (1 : ℝ) - β₂ ^ t ≠ 0 := by linarith
    have : (1 : ℝ) - β₂ ≠ 0 := by linarith
    rw [div_pow, div_pow, ← pow_mul, mul_comm 2 k, pow_mul]
    field_simp
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hβ₁0 hβ₁1
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hβ₂0.le hβ₂1
  have hAlim : Tendsto A atTop (𝓝 ((1 - β₁) ^ 2 * (1 - 0) / ((1 - 0) ^ 2 * (1 - β₂)))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub h2)).div
      (((tendsto_const_nhds.sub h1).pow 2).mul tendsto_const_nhds) (by simp; linarith)
  have hgeom := (hasSum_geometric_of_lt_one hq0 hq1).tendsto_sum_nat
  have hlim := (hAlim.mul hgeom).sqrt
  have heq : Real.sqrt ((1 - β₁) ^ 2 * (1 - 0) / ((1 - 0) ^ 2 * (1 - β₂)) * (1 - q)⁻¹) =
      (1 - β₁) / Real.sqrt ((1 - β₂) * (1 - q)) := by
    rw [show (1 - β₁) ^ 2 * (1 - 0) / ((1 - 0) ^ 2 * (1 - β₂)) * (1 - q)⁻¹ =
        (1 - β₁) ^ 2 / ((1 - β₂) * (1 - q)) by rw [sub_zero, one_pow, one_mul, mul_one]; field_simp,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [heq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact (hS t ht).symm

end Cslib.MachineLearning.AdamStepSizes
