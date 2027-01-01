/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Following a drifting mean with a constant step: the exact error and the best step

Averages with steps `1/n` weigh all observations equally, which suits a fixed mean but not a mean
that moves, for instance the returns of a changing policy. A constant step `0 < α < 1` gives more
weight to more recent observations. The mean drifts as `μ_{t+1} = μ_t + w_t` (`driftingMean`), the
observation is `μ_{t+1} + ε_t`, and the estimate is `m_{t+1} = m_t + α_t (μ_{t+1} + ε_t - m_t)`
(`trackingEstimate`), with `E w_t² = q` and `E ε_t² = σ²`. With square-integrable initial data,
increments and noises and pairwise orthogonality of the current error, increment and noise at each
step, the mean squared errors `S_t = E (m_t - μ_t)²` follow `S_{t+1} = (1 - α_t)² (S_t + q) + α_t²
σ²` (`errorRec`).

* `integral_sq_trackingError`: the mean squared errors follow this recursion when the increments
  and the noises are orthogonal to each other and to the current error.
* `errorRec_constant_harmonic`: with a constant step `0 < α < 2` (`α ≠ 0, 2` for the formula),
  `S_t = S(α) + (1 - α)^{2t} (S_0 - S(α))` with
  `S(α) = ((1 - α)² q + α² σ²) / (α (2 - α))` (`steadyError`); without drift,
  `S(α) = α σ² / (2 - α)`, while the steps `1/(t + 1)` give `S_t = σ² / t` for `t ≥ 1`.
* `errorRec_best_step`: for `q, σ² > 0`, the best constant step is `α* = (√(q² + 4 q σ²) - q) / (2
  σ²)` (`bestStep`), the root in `(0, 1)` of `α² σ² = (1 - α) q`, with `S(α*) = α* σ²`; and no
  sequence of steps does better in the long run: for any steps and `S_0 ≥ 0`, `S_{t+1} ≥ (S_t + q)
  σ² / (S_t + q + σ²)`, with equality exactly for the gain `(S_t + q) / (S_t + q + σ²)`, and `S_t ≥
  α* σ² - ρ^t |S_0 - α* σ²|` with `ρ = (σ² / (q + σ²))²`.

The recursion comes from `e_{t+1} = (1 - α_t)(e_t - w_t) + α_t ε_t` by expanding the square. For a
constant step `α ≠ 0, 2`, `S(α)` is the fixed point of one step and the distance to it is multiplied
by `(1 - α)²`. For `q, σ² > 0` and `0 < α < 2`, with `a = α*` and `q = a² σ² / (1 - a)`, `S(α) - a
σ² = σ² (α - a)² / ((1 - a) α (2 - α))`. For `q, σ² > 0`, `S_0 ≥ 0` and any steps, one step is a
quadratic in `α_t` whose minimum is `F(S_t) = (S_t + q) σ² / (S_t + q + σ²)`; the map `F` is
increasing, has the fixed point `α* σ²`, and contracts distances by at most `ρ` on `[0, ∞)`.

The orthogonality assumptions are meant for increments and noises that are centered and independent
of each other and of the past, including the initial data. For a random walk observed with
independent noise, the step of the equality case is the gain of the Kalman filter, and the
optimality of a constant step with the weight `α*` is a result of Muth (see the references).

## References

* R. E. Kalman, *A New Approach to Linear Filtering and Prediction Problems*, Journal of Basic
  Engineering 82, 1960 (not read; unverified).
* J. F. Muth, *Optimal Properties of Exponentially Weighted Forecasts*, Journal of the American
  Statistical Association 55, 1960 (not read; unverified).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Cslib.MachineLearning.StochasticApproximation.DriftingMean

/-! ### The process and the recursion of the errors -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **A mean that drifts by increments.** Let $\Omega$ be a set and let $\mu_0$ and $w_t$, for $t
\in \mathbb{N}$, be real functions on $\Omega$. The drifting mean is $\mu_0$ at time $0$ and
$\mu_{t+1} = \mu_t + w_t$, so that $\mu_t = \mu_0 + \sum_{s < t} w_s$.

Source: the random-walk component of the model of J. F. Muth, *Optimal Properties of Exponentially
Weighted Forecasts*, Journal of the American Statistical Association 55, 1960 (not read;
unverified). The recursion here allows arbitrary increments. -/
def driftingMean (μ₀ : Ω → ℝ) (w : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => μ₀
  | t + 1 => driftingMean μ₀ w t + w t

/-- **An estimate that follows a drifting mean with given steps.** Let $m_0$, $\mu_0$, $w_t$ and
$\varepsilon_t$, for $t \in \mathbb{N}$, be real functions on a set $\Omega$, let $\mu_t$ be the
mean that starts at $\mu_0$ and drifts by $\mu_{t+1} = \mu_t + w_t$, and let $\alpha_t$ be real
steps. The estimate is $m_0$ at time $0$ and $m_{t+1} = m_t + \alpha_t (\mu_{t+1} + \varepsilon_t -
m_t)$: it adds $\alpha_t$ times the difference between the observation $\mu_{t+1} + \varepsilon_t$
and the current estimate.

Source: for a constant step this is the exponential smoothing update studied by J. F. Muth, *Optimal
Properties of Exponentially Weighted Forecasts*, Journal of the American Statistical Association 55,
1960 (not read; unverified). Here the steps may vary. -/
def trackingEstimate (m₀ μ₀ : Ω → ℝ) (w ε : ℕ → Ω → ℝ) (α : ℕ → ℝ) : ℕ → Ω → ℝ
  | 0 => m₀
  | t + 1 => trackingEstimate m₀ μ₀ w ε α t +
      α t • (driftingMean μ₀ w (t + 1) + ε t - trackingEstimate m₀ μ₀ w ε α t)

/-- **The recursion of the mean squared errors of an estimate with given steps.** For real numbers
$q$, $\sigma^2$ and $S_0$ and real steps $\alpha_t$, the sequence starts at $S_0$ and satisfies
$S_{t+1} = (1 - \alpha_t)^2 (S_t + q) + \alpha_t^2 \sigma^2$ for every $t \in \mathbb{N}$.

Source: the scalar error variance update for a given gain in the random-walk model of linear
filtering; see R. E. Kalman, *A New Approach to Linear Filtering and Prediction Problems*, Journal
of Basic Engineering 82, 1960 (not read; unverified). Here the recursion allows arbitrary real
parameters. -/
def errorRec (q σ2 : ℝ) (α : ℕ → ℝ) (S₀ : ℝ) : ℕ → ℝ
  | 0 => S₀
  | t + 1 => (1 - α t) ^ 2 * (errorRec q σ2 α S₀ t + q) + α t ^ 2 * σ2

/-- **Limit of the error recursion for a constant step $0 < \alpha < 2$.** For real numbers $q$,
$\sigma^2$ and $\alpha$, $S(\alpha) = \bigl((1 - \alpha)^2 q + \alpha^2 \sigma^2\bigr) /
\bigl(\alpha (2 - \alpha)\bigr)$, read as $0$ when $\alpha = 0$ or $\alpha = 2$.

Source: introduced here. -/
noncomputable def steadyError (q σ2 α : ℝ) : ℝ :=
  ((1 - α) ^ 2 * q + α ^ 2 * σ2) / (α * (2 - α))

/-- **Optimal constant step for positive drift and noise second moments.** For real numbers $q$ and
$\sigma^2$, $\alpha^* = \bigl(\sqrt{q^2 + 4 q \sigma^2} - q\bigr) / (2 \sigma^2)$, where the square
root of a negative number is read as $0$ and the quotient as $0$ when $\sigma^2 = 0$.

Source: the optimal exponential smoothing weight in the random-walk model of J. F. Muth, *Optimal
Properties of Exponentially Weighted Forecasts*, Journal of the American Statistical Association 55,
1960 (not read; unverified). -/
noncomputable def bestStep (q σ2 : ℝ) : ℝ := (√(q ^ 2 + 4 * q * σ2) - q) / (2 * σ2)

omit [MeasurableSpace Ω] in
-- The error of the next estimate: `e (t + 1) = (1 - α t) (e t - w t) + α t ε t`.
private theorem trackingError_succ (m₀ μ₀ : Ω → ℝ) (w ε : ℕ → Ω → ℝ) (α : ℕ → ℝ) (t : ℕ)
    (ω : Ω) :
    trackingEstimate m₀ μ₀ w ε α (t + 1) ω - driftingMean μ₀ w (t + 1) ω =
      (1 - α t) * ((trackingEstimate m₀ μ₀ w ε α t ω - driftingMean μ₀ w t ω) - w t ω) +
        α t * ε t ω := by
  simp only [trackingEstimate, driftingMean, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  ring

-- The errors are square integrable.
private theorem memLp_trackingError {ν : Measure Ω} {m₀ μ₀ : Ω → ℝ} {w ε : ℕ → Ω → ℝ}
    (α : ℕ → ℝ) (hm₀ : MemLp m₀ 2 ν) (hμ₀ : MemLp μ₀ 2 ν) (hw : ∀ t, MemLp (w t) 2 ν)
    (hε : ∀ t, MemLp (ε t) 2 ν) :
    ∀ t, MemLp (fun ω ↦ trackingEstimate m₀ μ₀ w ε α t ω - driftingMean μ₀ w t ω) 2 ν := by
  intro t
  induction t with
  | zero => exact hm₀.sub hμ₀
  | succ t ih =>
    have h : (fun ω ↦ trackingEstimate m₀ μ₀ w ε α (t + 1) ω - driftingMean μ₀ w (t + 1) ω) =
        (1 - α t) • ((fun ω ↦ trackingEstimate m₀ μ₀ w ε α t ω - driftingMean μ₀ w t ω) - w t) +
          α t • ε t := by
      funext ω
      rw [trackingError_succ]
      simp [smul_eq_mul]
    rw [h]
    exact ((ih.sub (hw t)).const_smul _).add ((hε t).const_smul _)

/-- **Exact mean squared error recursion for square-integrable initial data, increments and noises
with constant increment and noise second moments and pairwise orthogonal current error, increment
and noise.** Let $\nu$ be a measure on $\Omega$, $\mu_0$ and $m_0$ square integrable functions (the
initial mean and estimate), and $w_t$, $\varepsilon_t$ square integrable functions (the drift and
the observation noise of step $t$). The mean drifts as $\mu_{t+1} = \mu_t + w_t$, the observation of
step $t$ is $\mu_{t+1} + \varepsilon_t$, and the estimate is $m_{t+1} = m_t + \alpha_t (\mu_{t+1} +
\varepsilon_t - m_t)$ with real steps $\alpha_t$. Let $e_t = m_t - \mu_t$ be the error. Assume that
for every $t$, $\int w_t^2 \, d\nu = q$, $\int \varepsilon_t^2 \, d\nu = \sigma^2$, and $\int w_t
\varepsilon_t \, d\nu = \int e_t w_t \, d\nu = \int e_t \varepsilon_t \, d\nu = 0$. Then $S_t = \int
e_t^2 \, d\nu$ satisfies $S_{t+1} = (1 - \alpha_t)^2 (S_t + q) + \alpha_t^2 \sigma^2$ for every $t$;
that is, $S_t$ is the value at $t$ of this recursion started at $S_0$.

Source: for a scalar random walk with independent centered increments, observation noise and initial
error, this is the error covariance update of R. E. Kalman, *A New Approach to Linear Filtering and
Prediction Problems*, Journal of Basic Engineering 82, 1960 (not read; unverified). Derived here:
the second-moment identity under the stated orthogonality assumptions for an arbitrary measure. -/
theorem integral_sq_trackingError {ν : Measure Ω} {m₀ μ₀ : Ω → ℝ} {w ε : ℕ → Ω → ℝ}
    (α : ℕ → ℝ) {q σ2 : ℝ} (hm₀ : MemLp m₀ 2 ν) (hμ₀ : MemLp μ₀ 2 ν)
    (hw : ∀ t, MemLp (w t) 2 ν) (hε : ∀ t, MemLp (ε t) 2 ν)
    (hwq : ∀ t, ∫ ω, w t ω ^ 2 ∂ν = q) (hεσ : ∀ t, ∫ ω, ε t ω ^ 2 ∂ν = σ2)
    (hwε : ∀ t, ∫ ω, w t ω * ε t ω ∂ν = 0)
    (hew : ∀ t, ∫ ω, (trackingEstimate m₀ μ₀ w ε α t ω - driftingMean μ₀ w t ω) * w t ω ∂ν = 0)
    (heε : ∀ t, ∫ ω, (trackingEstimate m₀ μ₀ w ε α t ω - driftingMean μ₀ w t ω) * ε t ω ∂ν = 0)
    (t : ℕ) :
    ∫ ω, (trackingEstimate m₀ μ₀ w ε α t ω - driftingMean μ₀ w t ω) ^ 2 ∂ν =
      errorRec q σ2 α (∫ ω, (m₀ ω - μ₀ ω) ^ 2 ∂ν) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    set e : Ω → ℝ := fun ω ↦ trackingEstimate m₀ μ₀ w ε α t ω - driftingMean μ₀ w t ω
    have he := memLp_trackingError α hm₀ hμ₀ hw hε t
    have i1 : Integrable (fun ω ↦ e ω ^ 2) ν := he.integrable_sq
    have i2 : Integrable (fun ω ↦ w t ω ^ 2) ν := (hw t).integrable_sq
    have i3 : Integrable (fun ω ↦ ε t ω ^ 2) ν := (hε t).integrable_sq
    have i4 : Integrable (fun ω ↦ e ω * w t ω) ν := he.integrable_mul (hw t)
    have i5 : Integrable (fun ω ↦ e ω * ε t ω) ν := he.integrable_mul (hε t)
    have i6 : Integrable (fun ω ↦ w t ω * ε t ω) ν := (hw t).integrable_mul (hε t)
    have hexp : ∀ ω, (trackingEstimate m₀ μ₀ w ε α (t + 1) ω - driftingMean μ₀ w (t + 1) ω) ^ 2 =
        (1 - α t) ^ 2 * e ω ^ 2 + (1 - α t) ^ 2 * w t ω ^ 2 + α t ^ 2 * ε t ω ^ 2 -
          2 * (1 - α t) ^ 2 * (e ω * w t ω) + 2 * ((1 - α t) * α t) * (e ω * ε t ω) -
            2 * ((1 - α t) * α t) * (w t ω * ε t ω) := fun ω ↦ by
      rw [trackingError_succ]; ring
    simp only [hexp]
    rw [integral_sub, integral_add, integral_sub, integral_add, integral_add,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, hwq, hεσ, hwε, hew, heε]
    · change _ = (1 - α t) ^ 2 * (errorRec q σ2 α _ t + q) + α t ^ 2 * σ2
      rw [← ih]
      ring
    all_goals first
      | exact (i1.const_mul _).add (i2.const_mul _)
      | exact i1.const_mul _
      | exact i2.const_mul _
      | exact i3.const_mul _
      | exact i4.const_mul _
      | exact i5.const_mul _
      | exact i6.const_mul _
      | exact ((i1.const_mul _).add (i2.const_mul _)).add (i3.const_mul _)
      | exact (((i1.const_mul _).add (i2.const_mul _)).add (i3.const_mul _)).sub (i4.const_mul _)
      | exact ((((i1.const_mul _).add (i2.const_mul _)).add (i3.const_mul _)).sub
          (i4.const_mul _)).add (i5.const_mul _)

/-! ### Constant and harmonic steps -/

-- The limit error is the fixed point of one step: `(1 - α)² (S + q) + α² σ² = S`.
private theorem steadyError_fixed {q σ2 α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) :
    (1 - α) ^ 2 * (steadyError q σ2 α + q) + α ^ 2 * σ2 = steadyError q σ2 α := by
  have h : α * (2 - α) ≠ 0 := mul_ne_zero hα0 (sub_ne_zero.2 (Ne.symm hα2))
  simp only [steadyError]
  field_simp
  ring

/-- **With a constant step $0 < \alpha < 2$ the error converges geometrically to an explicit limit;
without drift, the steps $1/(t + 1)$ give the error $\sigma^2/t$ after $t \ge 1$ steps.** For real
$q$, $\sigma^2$ and $S_0$ and real steps $\alpha_t$, let $S_{t+1} = (1 - \alpha_t)^2 (S_t + q) +
\alpha_t^2 \sigma^2$, and for $\alpha \ne 0,2$ let $S(\alpha) = \bigl((1 - \alpha)^2 q + \alpha^2
\sigma^2\bigr) / \bigl(\alpha (2 - \alpha)\bigr)$.

1. If $\alpha_t = \alpha$ for every $t$, with $\alpha \ne 0$ and $\alpha \ne 2$, then
   $S_t = S(\alpha) + (1 - \alpha)^{2t} (S_0 - S(\alpha))$ for every $t$.
2. If moreover $0 < \alpha < 2$, then $S_t \to S(\alpha)$.
3. If $q = 0$, then $S(\alpha) = \alpha \sigma^2 / (2 - \alpha)$ for $\alpha \ne 0, 2$, and with the
   steps $\alpha_t = 1/(t + 1)$, $S_{t+1} = \sigma^2 / (t + 1)$ for every $t$.

Source: derived here. -/
theorem errorRec_constant_harmonic (q σ2 S₀ : ℝ) :
    (∀ α : ℝ, α ≠ 0 → α ≠ 2 → ∀ t, errorRec q σ2 (fun _ ↦ α) S₀ t =
        steadyError q σ2 α + (1 - α) ^ (2 * t) * (S₀ - steadyError q σ2 α)) ∧
    (∀ α : ℝ, 0 < α → α < 2 →
      Tendsto (errorRec q σ2 (fun _ ↦ α) S₀) atTop (𝓝 (steadyError q σ2 α))) ∧
    (q = 0 → (∀ α : ℝ, α ≠ 0 → α ≠ 2 → steadyError q σ2 α = α * σ2 / (2 - α)) ∧
      ∀ t : ℕ, errorRec q σ2 (fun t ↦ 1 / ((t : ℝ) + 1)) S₀ (t + 1) = σ2 / ((t : ℝ) + 1)) := by
  have hconst : ∀ α : ℝ, α ≠ 0 → α ≠ 2 → ∀ t, errorRec q σ2 (fun _ ↦ α) S₀ t =
      steadyError q σ2 α + (1 - α) ^ (2 * t) * (S₀ - steadyError q σ2 α) := by
    intro α hα0 hα2 t
    induction t with
    | zero => simp [errorRec]
    | succ t ih =>
      have hfix := steadyError_fixed (q := q) (σ2 := σ2) hα0 hα2
      rw [errorRec, ih, show 2 * (t + 1) = 2 * t + 2 by ring, pow_add]
      linear_combination hfix
  refine ⟨hconst, fun α hα0 hα2 ↦ ?_, fun hq ↦ ⟨fun α hα0 hα2 ↦ ?_, fun t ↦ ?_⟩⟩
  · -- `(1 - α)^(2t) → 0`.
    have hr : |(1 - α) ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (S₀ - steadyError q σ2 α)
    have h2 := h.const_add (steadyError q σ2 α)
    rw [zero_mul, add_zero] at h2
    refine h2.congr fun t ↦ ?_
    rw [hconst α hα0.ne' (by linarith) t, pow_mul]
  · have h : 2 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα2)
    simp only [steadyError, hq]
    field_simp
    ring
  · induction t with
    | zero => simp [errorRec]
    | succ t ih =>
      rw [errorRec, ih, hq]
      have h1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      push_cast
      field_simp
      ring

/-! ### The best step -/

-- The errors stay nonnegative.
private theorem errorRec_nonneg {q σ2 : ℝ} (hq : 0 ≤ q) (hσ : 0 ≤ σ2) (α : ℕ → ℝ) {S₀ : ℝ}
    (hS₀ : 0 ≤ S₀) : ∀ t, 0 ≤ errorRec q σ2 α S₀ t := by
  intro t
  induction t with
  | zero => exact hS₀
  | succ t ih =>
    simp only [errorRec]
    positivity

-- One step against the best gain: for `A + B > 0`,
-- `(1 - a)² A + a² B - A B / (A + B) = (A + B) (a - A / (A + B))²`.
private theorem step_sub_gain {A B : ℝ} (h : 0 < A + B) (a : ℝ) :
    (1 - a) ^ 2 * A + a ^ 2 * B - A * B / (A + B) = (A + B) * (a - A / (A + B)) ^ 2 := by
  field_simp
  ring

-- The properties of the best step.
private theorem bestStep_spec {q σ2 : ℝ} (hq : 0 < q) (hσ : 0 < σ2) :
    0 < bestStep q σ2 ∧ bestStep q σ2 < 1 ∧
      bestStep q σ2 ^ 2 * σ2 = (1 - bestStep q σ2) * q := by
  have hD : 0 ≤ q ^ 2 + 4 * q * σ2 := by positivity
  have hb : bestStep q σ2 = (√(q ^ 2 + 4 * q * σ2) - q) / (2 * σ2) := rfl
  have hsq : √(q ^ 2 + 4 * q * σ2) ^ 2 = q ^ 2 + 4 * q * σ2 := Real.sq_sqrt hD
  have hgt : q < √(q ^ 2 + 4 * q * σ2) := (Real.lt_sqrt hq.le).2 (by nlinarith)
  have hlt : √(q ^ 2 + 4 * q * σ2) < q + 2 * σ2 := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  rw [hb]
  generalize √(q ^ 2 + 4 * q * σ2) = r at hsq hgt hlt
  refine ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith), ?_⟩
  rw [div_pow, div_mul_eq_mul_div, one_sub_div (by positivity), div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [hsq]

/-- **For $q > 0$, $\sigma^2 > 0$ and $S_0 \ge 0$, no sequence of steps has a smaller error in the
long run than the best constant step.** Let $q > 0$ and $\sigma^2 > 0$. For real steps $\alpha_t$
and $S_0 \ge 0$ let $S_{t+1} = (1 - \alpha_t)^2 (S_t + q) + \alpha_t^2 \sigma^2$. For a constant
step $0 < \alpha < 2$ let $S(\alpha) = \bigl((1 - \alpha)^2 q + \alpha^2 \sigma^2\bigr) /
\bigl(\alpha (2 - \alpha)\bigr)$ be its limit error, and let $\alpha^* = \bigl(\sqrt{q^2 + 4 q
\sigma^2} - q\bigr) / (2 \sigma^2)$.

1. $0 < \alpha^* < 1$ and $\alpha^{*2} \sigma^2 = (1 - \alpha^*) q$.
2. $S(\alpha^*) = \alpha^* \sigma^2$.
3. $\alpha^* \sigma^2 \le S(\alpha)$ for every $0 < \alpha < 2$.
4. For any steps and every $t$:
   $S_{t+1} \ge (S_t + q) \sigma^2 / (S_t + q + \sigma^2)$, with equality if and only if
   $\alpha_t = (S_t + q) / (S_t + q + \sigma^2)$; and
   $S_t \ge \alpha^* \sigma^2 - \rho^t |S_0 - \alpha^* \sigma^2|$ with
   $\rho = \bigl(\sigma^2 / (q + \sigma^2)\bigr)^2$.
5. For any steps and every $\delta > 0$, $S_t \ge \alpha^* \sigma^2 - \delta$ for all large $t$.

Source: the optimal exponential smoothing weight in items 1 to 3 is known for a random walk observed
with independent noise from J. F. Muth, *Optimal Properties of Exponentially Weighted Forecasts*,
Journal of the American Statistical Association 55, 1960 (not read; unverified). The minimizing gain
and variance update in item 4 are the scalar random-walk case of R. E. Kalman, *A New Approach to
Linear Filtering and Prediction Problems*, Journal of Basic Engineering 82, 1960 (not read;
unverified). Derived here: the comparison for arbitrary real step sequences in this recursion,
including the geometric lower bound and item 5. -/
theorem errorRec_best_step {q σ2 : ℝ} (hq : 0 < q) (hσ : 0 < σ2) :
    (0 < bestStep q σ2 ∧ bestStep q σ2 < 1 ∧
      bestStep q σ2 ^ 2 * σ2 = (1 - bestStep q σ2) * q) ∧
    steadyError q σ2 (bestStep q σ2) = bestStep q σ2 * σ2 ∧
    (∀ α : ℝ, 0 < α → α < 2 → bestStep q σ2 * σ2 ≤ steadyError q σ2 α) ∧
    ∀ (α : ℕ → ℝ) (S₀ : ℝ), 0 ≤ S₀ →
      (∀ t, ((errorRec q σ2 α S₀ t + q) * σ2 / (errorRec q σ2 α S₀ t + q + σ2) ≤
            errorRec q σ2 α S₀ (t + 1) ∧
          (errorRec q σ2 α S₀ (t + 1) =
              (errorRec q σ2 α S₀ t + q) * σ2 / (errorRec q σ2 α S₀ t + q + σ2) ↔
            α t = (errorRec q σ2 α S₀ t + q) / (errorRec q σ2 α S₀ t + q + σ2))) ∧
        bestStep q σ2 * σ2 - (σ2 / (q + σ2)) ^ (2 * t) * |S₀ - bestStep q σ2 * σ2| ≤
          errorRec q σ2 α S₀ t) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, bestStep q σ2 * σ2 - δ ≤ errorRec q σ2 α S₀ t := by
  obtain ⟨ha0, ha1, ha⟩ := bestStep_spec hq hσ
  set a := bestStep q σ2
  have h1a : 0 < 1 - a := by linarith
  have hqa : q = a ^ 2 * σ2 / (1 - a) := by field_simp; linarith
  refine ⟨⟨ha0, ha1, ha⟩, ?_, fun α hα0 hα2 ↦ ?_, fun α S₀ hS₀ ↦ ?_⟩
  · -- `S(a) = a σ²`.
    have h2 : a * (2 - a) ≠ 0 := by nlinarith
    simp only [steadyError]
    rw [div_eq_iff h2, hqa]
    field_simp
    ring
  · -- `S(α) - a σ² = σ² (α - a)² / ((1 - a) α (2 - α))`.
    have hd : 0 < α * (2 - α) := mul_pos hα0 (by linarith)
    have key : steadyError q σ2 α - a * σ2 = σ2 * (α - a) ^ 2 / ((1 - a) * (α * (2 - α))) := by
      simp only [steadyError]
      rw [hqa]
      field_simp
      ring
    have : 0 ≤ σ2 * (α - a) ^ 2 / ((1 - a) * (α * (2 - α))) := by positivity
    linarith
  · set S := errorRec q σ2 α S₀
    have hS : ∀ t, 0 ≤ S t := errorRec_nonneg hq.le hσ.le α hS₀
    set ρ := (σ2 / (q + σ2)) ^ 2
    have hρ0 : 0 ≤ ρ := sq_nonneg _
    have hρ1 : ρ < 1 := by
      have h : σ2 / (q + σ2) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      have h' : 0 ≤ σ2 / (q + σ2) := by positivity
      simp only [ρ]; nlinarith
    -- The best one-step error `F(s) = (s + q) σ² / (s + q + σ²)`.
    set F : ℝ → ℝ := fun s ↦ (s + q) * σ2 / (s + q + σ2)
    have hstep : ∀ t, F (S t) ≤ S (t + 1) ∧ (S (t + 1) = F (S t) ↔
        α t = (S t + q) / (S t + q + σ2)) := by
      intro t
      have hA : 0 < S t + q + σ2 := by linarith [hS t]
      have key := step_sub_gain (A := S t + q) (B := σ2) (by linarith) (α t)
      have hSt : S (t + 1) = (1 - α t) ^ 2 * (S t + q) + α t ^ 2 * σ2 := rfl
      have hF : F (S t) = (S t + q) * σ2 / (S t + q + σ2) := rfl
      refine ⟨?_, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · have : 0 ≤ (S t + q + σ2) * (α t - (S t + q) / (S t + q + σ2)) ^ 2 := by positivity
        linarith
      · have h0 : (S t + q + σ2) * (α t - (S t + q) / (S t + q + σ2)) ^ 2 = 0 := by linarith
        have := (mul_eq_zero.1 h0).resolve_left hA.ne'
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      · have key' := key
        rw [h, sub_self] at key'
        rw [hSt, hF, h]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at key'
        linarith [key']
    -- The fixed point `a σ²` and the contraction.
    set s := a * σ2
    have hs0 : 0 ≤ s := by positivity
    have hFs : F s = s := by
      simp only [F, s]
      have h : 0 < a * σ2 + q + σ2 := by positivity
      rw [div_eq_iff h.ne']
      have : a ^ 2 * σ2 ^ 2 = (1 - a) * q * σ2 := by rw [← ha]; ring
      nlinarith
    have hcontr : ∀ x, 0 ≤ x → x ≤ s → s - F x ≤ ρ * (s - x) := by
      intro x hx hxs
      have h1 : 0 < x + q + σ2 := by linarith
      have h2 : 0 < s + q + σ2 := by linarith
      have e : F s - F x = σ2 ^ 2 * (s - x) / ((x + q + σ2) * (s + q + σ2)) := by
        simp only [F]
        field_simp
        ring
      rw [hFs] at e
      have hden : (q + σ2) ^ 2 ≤ (x + q + σ2) * (s + q + σ2) := by nlinarith
      have hρ' : σ2 ^ 2 ≤ ρ * ((x + q + σ2) * (s + q + σ2)) := by
        simp only [ρ, div_pow]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hden (sq_nonneg σ2)]
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hρ' (by linarith : (0 : ℝ) ≤ s - x)]
    have hFmono : ∀ x y, 0 ≤ x → x ≤ y → F x ≤ F y := by
      intro x y hx hxy
      simp only [F]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg σ2) (sub_nonneg.2 hxy)]
    -- The geometric lower bound.
    have hgeo : ∀ t, s - ρ ^ t * |S₀ - s| ≤ S t := by
      intro t
      induction t with
      | zero =>
        simp only [pow_zero, one_mul]
        have : S 0 = S₀ := rfl
        rw [this]
        linarith [neg_abs_le (S₀ - s)]
      | succ t ih =>
        have hst := (hstep t).1
        have hab : 0 ≤ ρ ^ (t + 1) * |S₀ - s| := by positivity
        rcases le_or_gt s (S t) with h | h
        · have := hFmono s (S t) hs0 h
          linarith
        · have hc := hcontr (S t) (hS t) h.le
          have : ρ * (s - S t) ≤ ρ * (ρ ^ t * |S₀ - s|) :=
            mul_le_mul_of_nonneg_left (by linarith) hρ0
          rw [pow_succ]
          linarith
    have hρpow : ∀ t : ℕ, (σ2 / (q + σ2)) ^ (2 * t) = ρ ^ t := fun t ↦ by rw [pow_mul]
    refine ⟨fun t ↦ ⟨hstep t, by rw [hρpow]; exact hgeo t⟩, fun δ hδ ↦ ?_⟩
    -- The geometric term tends to `0`.
    have hlim : Tendsto (fun t ↦ ρ ^ t * |S₀ - s|) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const |S₀ - s|
      rwa [zero_mul] at this
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with t ht
    linarith [hgeo t]

end Cslib.MachineLearning.StochasticApproximation.DriftingMean
