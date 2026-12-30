/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
import MathlibExt.Algebra.AffineRecurrenceConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exponential average of the iterates of a noisy linear recursion

Let `μ` be a measure (for example a probability measure) and `E` the integral against it. For real
numbers `a, b, s`, square-integrable starts `x_0, y_0` and square-integrable noises
`ξ_0, ξ_1, …`, let `x_{t+1} = (1 - a) x_t + ξ_t` and `y_{t+1} = (1 - b) y_t + b x_{t+1}`. The
noises have the same second moment `E[ξ_t²] = s` and are orthogonal to each other and to the
starts: `E[ξ_t ξ_u] = 0` for `u < t` and `E[ξ_t x_0] = E[ξ_t y_0] = 0`. All the moments below are
second moments; they are variances and covariances when the means are zero. Write
`V = s/(a(2 - a))` and `ρ = (1 - a)(1 - b)`.

* `tendsto_integral_exponentialAverage`: `E[x_t] = (1 - a)^t E[x_0]` when the noises and `x_0`
  are integrable and the noises have mean `0`; `a(2 - a) E[x_t²] - s =
  (1 - a)^{2t} (a(2 - a) E[x_0²] - s)` for every `a`; `E[x_t²] → V` when `0 < a < 2`; and when
  moreover `0 < b < 2`, `E[x_t y_t] → bV/(1 - ρ)` and `E[y_t²] → V F` with
  `F = b(1 + ρ)/((2 - b)(1 - ρ))`.
* `exponentialAverage_factor_le`: for `a ≥ 0` and `0 < b ≤ 1`, `F ≤ b/(a + b - ab) ≤ 1`, where
  `a + b - ab = 1 - ρ`; when moreover `a ≤ 1`, `F ≥ b/(2(a + b - ab))`.
* `tendsto_integral_sq_stochasticGradient`: for `x_{t+1} = x_t - η(h x_t + ζ_t)` with
  `0 < ηh < 2` and noises `ζ_t` of second moment `v/B`, orthogonal to each other and to `x_0`,
  `E[x_t²] → ηv/(Bh(2 - ηh))`; for `c > 0` with `cηh < 2`, the recursion with the step `cη` and
  noises of second moment `v/(cB)` has the limit `ηv/(Bh(2 - ηh)) · (2 - ηh)/(2 - cηh)`.

**Reading: an exponential average of the weights.** Training with a constant step can retain a
nonzero limiting second moment, for `s > 0` and `0 < a < 2`: near an optimum, in one direction of a
quadratic loss and with a gradient noise that does not depend on the weights, the deviation `x_t` of
the weights from the optimum follows the first recursion, with `a` the step times the curvature, and
its second moment tends to `V`. One can evaluate the slowly moving average `y_t` instead, with a
small weight `b`; under the hypotheses of the first theorem with `0 < a < 2` and `0 < b ≤ 1`, its
limiting second moment is `V F`, at most `V b/(a + b - ab)`. As `a` and `b` tend to `0`,
`F (a + b)/b` tends to `1` (not formalized): the average keeps about the fraction `b/(a + b)` of the
noise. For a stochastic gradient step `η > 0` on the loss `h x²/2`, `h > 0`, on a probability space,
with batches of `B` examples and independent centred noises of variance `v` per example, independent
of the starts, `a = ηh` and `s = η² v/B`; multiplying the step and the batch size by the same
`c > 0`, with `cB` a whole number and `ηh, cηh < 2`, changes the limit only by the factor
`(2 - ηh)/(2 - cηh)`, which is close to `1` when `ηh` and `cηh` are small. Without noise and for
`0 < a ≤ 1`, `0 < b ≤ 1` and `y_0 = x_0`, `y_t` is a weighted mean of `x_0, …, x_t`, which are at
least as far from the optimum as `x_t`: the average does not follow a change of the optimum faster
than the weights (not formalized).

The second moments follow `X_{t+1} = (1 - a)² X_t + s`, `C_{t+1} = ρ C_t + b X_{t+1}` and
`Y_{t+1} = (1 - b)² Y_t + 2b(1 - b)(1 - a) C_t + b² X_{t+1}`, because each noise is orthogonal to
the earlier iterates and averages; their limits are those of affine recursions with convergent
inputs.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of Stochastic Approximation by Averaging*, SIAM
  Journal on Control and Optimization 30, 1992 (not read; unverified)
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace MathlibExt.Probability.TimeSeries.ExponentialAverageOfIterates

-- A recursion `c (n + 1) = r c n + f n` with `|r| < 1` and an input `f n → L` converges to
-- `L / (1 - r)`: after a time `N` with `|f n - L| ≤ δ`, `|c (N + k) - L / (1 - r)|` is at most
-- `|r| ^ k |c N - L / (1 - r)| + δ / (1 - |r|)`.
private theorem tendsto_of_affine_of_tendsto {r L : ℝ} {c f : ℕ → ℝ} (hr : |r| < 1)
    (hc : ∀ n, c (n + 1) = r * c n + f n) (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto c atTop (𝓝 (L / (1 - r))) := by
  have hr1 : (0 : ℝ) < 1 - |r| := by linarith
  have h1r : 1 - r ≠ 0 := by
    have := le_abs_self r
    intro h
    linarith
  set e : ℕ → ℝ := fun n ↦ c n - L / (1 - r) with he
  have hrec : ∀ n, e (n + 1) = r * e n + (f n - L) := fun n ↦ by
    simp only [he, hc n]
    field_simp
    ring
  have hbound : ∀ δ N, (∀ n, N ≤ n → |f n - L| ≤ δ) →
      ∀ k, |e (N + k)| ≤ |r| ^ k * |e N| + δ / (1 - |r|) := by
    intro δ N hN k
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (hN N le_rfl)
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, one_mul, le_add_iff_nonneg_right]
      positivity
    | succ k ih =>
      rw [← add_assoc, hrec, pow_succ]
      calc |r * e (N + k) + (f (N + k) - L)| ≤ |r| * |e (N + k)| + δ := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul]
            linarith [hN (N + k) (by omega)]
        _ ≤ |r| * (|r| ^ k * |e N| + δ / (1 - |r|)) + δ := by
            gcongr
        _ = |r| ^ k * |r| * |e N| + δ / (1 - |r|) := by
            field_simp
            ring
  have he0 : Tendsto e atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hf) (ε * (1 - |r|) / 2) (by positivity)
    have hpow : Tendsto (fun k ↦ |r| ^ k * |e N|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr).mul_const |e N|
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hpow) (ε / 2) (by positivity)
    refine ⟨N + K, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
    have hb := hbound _ N (fun m hm ↦ by
      have := hN m hm
      rw [Real.dist_eq] at this
      exact this.le) k
    have hk := hK k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    rw [Real.dist_eq, sub_zero]
    have : ε * (1 - |r|) / 2 / (1 - |r|) = ε / 2 := by
      field_simp
    linarith
  have := he0.add_const (L / (1 - r))
  rw [zero_add] at this
  exact this.congr fun n ↦ by simp [he]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- The integral of a combination of two integrable functions.
private theorem integral_lin2 {f g : Ω → ℝ} (p q : ℝ) (hf : Integrable f μ)
    (hg : Integrable g μ) : ∫ ω, (p * f ω + q * g ω) ∂μ = p * ∫ ω, f ω ∂μ + q * ∫ ω, g ω ∂μ := by
  rw [integral_add (hf.const_mul p) (hg.const_mul q), integral_const_mul, integral_const_mul]

-- The integral of a combination of three integrable functions.
private theorem integral_lin3 {f g k : Ω → ℝ} (p q r : ℝ) (hf : Integrable f μ)
    (hg : Integrable g μ) (hk : Integrable k μ) :
    ∫ ω, (p * f ω + q * g ω + r * k ω) ∂μ =
      p * ∫ ω, f ω ∂μ + q * ∫ ω, g ω ∂μ + r * ∫ ω, k ω ∂μ := by
  rw [integral_add (f := fun ω ↦ p * f ω + q * g ω) (g := fun ω ↦ r * k ω)
    ((hf.const_mul p).add (hg.const_mul q)) (hk.const_mul r), integral_lin2 p q hf hg,
    integral_const_mul]

-- The product of two square-integrable functions is integrable.
private theorem integrable_mul' {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  hf.integrable_mul hg

-- For the recursion `x (t + 1) = (1 - a) x t + ξ t`: the iterates are square integrable, each
-- noise is orthogonal to the iterates up to its own time, and the second moments follow
-- `X (t + 1) = (1 - a)² X t + s`.
private theorem iterate_moments {a s : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hξ : ∀ t, MemLp (ξ t) 2 μ) (hx0 : MemLp (x 0) 2 μ)
    (hx : ∀ t ω, x (t + 1) ω = (1 - a) * x t ω + ξ t ω)
    (hs : ∀ t, ∫ ω, ξ t ω ^ 2 ∂μ = s)
    (hξξ : ∀ u t, u < t → ∫ ω, ξ t ω * ξ u ω ∂μ = 0)
    (hξx : ∀ t, ∫ ω, ξ t ω * x 0 ω ∂μ = 0) :
    (∀ t, MemLp (x t) 2 μ) ∧ (∀ t T, t ≤ T → ∫ ω, ξ T ω * x t ω ∂μ = 0) ∧
    ∀ t, ∫ ω, x (t + 1) ω ^ 2 ∂μ = (1 - a) ^ 2 * ∫ ω, x t ω ^ 2 ∂μ + s := by
  have hxL : ∀ t, MemLp (x t) 2 μ := by
    intro t
    induction t with
    | zero => exact hx0
    | succ t ih =>
      have e : x (t + 1) = fun ω ↦ (1 - a) * x t ω + ξ t ω := funext (hx t)
      rw [e]
      exact (ih.const_mul (1 - a)).add (hξ t)
  have horth : ∀ t T, t ≤ T → ∫ ω, ξ T ω * x t ω ∂μ = 0 := by
    intro t
    induction t with
    | zero => exact fun T _ ↦ hξx T
    | succ t ih =>
      intro T hT
      have e : (fun ω ↦ ξ T ω * x (t + 1) ω) =
          fun ω ↦ (1 - a) * (ξ T ω * x t ω) + 1 * (ξ T ω * ξ t ω) := by
        funext ω
        rw [hx]
        ring
      rw [e, integral_lin2 _ _ (integrable_mul' (hξ T) (hxL t)) (integrable_mul' (hξ T) (hξ t)),
        ih T (by omega), hξξ t T (by omega)]
      ring
  refine ⟨hxL, horth, fun t ↦ ?_⟩
  have e : (fun ω ↦ x (t + 1) ω ^ 2) =
      fun ω ↦ (1 - a) ^ 2 * x t ω ^ 2 + 2 * (1 - a) * (ξ t ω * x t ω) + 1 * ξ t ω ^ 2 := by
    funext ω
    rw [hx]
    ring
  rw [e, integral_lin3 _ _ _ (hxL t).integrable_sq (integrable_mul' (hξ t) (hxL t))
    (hξ t).integrable_sq, horth t t le_rfl, hs]
  ring

/-- **With a constant step $a$ and an averaging weight $b$ in $(0, 2)$, the second moment of the
iterate tends to $V = s/(a(2 - a))$ and that of its exponential average to
$V b(1 + \rho)/((2 - b)(1 - \rho))$, with $\rho = (1 - a)(1 - b)$.** Let $\mu$ be a measure on a
set $\Omega$, for example a probability measure, and write $\mathbb{E}$ for the integral against
$\mu$. Let $a, b, s$ be real numbers. Let $x_0$, $y_0$ and $\xi_0, \xi_1, \dots$ be
square-integrable real functions on $\Omega$, and let $x_{t+1} = (1 - a) x_t + \xi_t$ and
$y_{t+1} = (1 - b) y_t + b x_{t+1}$ for every $t$. Assume that the noises $\xi_t$ have the same
second moment, $\mathbb{E}[\xi_t^2] = s$, and are orthogonal to each other and to the starts:
$\mathbb{E}[\xi_t \xi_u] = 0$ for $u < t$ and $\mathbb{E}[\xi_t x_0] = \mathbb{E}[\xi_t y_0] = 0$.
These are second moments; they are variances and covariances when the means are zero.

1. If the noises and $x_0$ are integrable and every noise has mean $0$, then
   $\mathbb{E}[x_t] = (1 - a)^t \mathbb{E}[x_0]$ for every $t$.
2. For every $t$: $a(2 - a)\mathbb{E}[x_t^2] - s = (1 - a)^{2t}(a(2 - a)\mathbb{E}[x_0^2] - s)$.
3. If $0 < a < 2$, then $\mathbb{E}[x_t^2]$ tends to $V = s/(a(2 - a))$.
4. If $0 < a < 2$ and $0 < b < 2$, then $\mathbb{E}[x_t y_t]$ tends to $bV/(1 - \rho)$ and
   $\mathbb{E}[y_t^2]$ tends to $V b(1 + \rho)/((2 - b)(1 - \rho))$.

Near an optimum, in one direction of a quadratic loss and with a gradient noise that does not depend
on the weights, $x_t$ is the deviation of the weights from the optimum after $t$ steps of a training
with a constant step, and $y_t$ is their exponential average.

Source: derived here. Background: B. T. Polyak and A. B. Juditsky, *Acceleration of Stochastic
Approximation by Averaging*, SIAM Journal on Control and Optimization 30, 1992 (not read;
unverified). -/
theorem tendsto_integral_exponentialAverage {a b s : ℝ} {ξ x y : ℕ → Ω → ℝ}
    (hξ : ∀ t, MemLp (ξ t) 2 μ) (hx0 : MemLp (x 0) 2 μ) (hy0 : MemLp (y 0) 2 μ)
    (hx : ∀ t ω, x (t + 1) ω = (1 - a) * x t ω + ξ t ω)
    (hy : ∀ t ω, y (t + 1) ω = (1 - b) * y t ω + b * x (t + 1) ω)
    (hs : ∀ t, ∫ ω, ξ t ω ^ 2 ∂μ = s)
    (hξξ : ∀ u t, u < t → ∫ ω, ξ t ω * ξ u ω ∂μ = 0)
    (hξx : ∀ t, ∫ ω, ξ t ω * x 0 ω ∂μ = 0) (hξy : ∀ t, ∫ ω, ξ t ω * y 0 ω ∂μ = 0) :
    ((∀ t, Integrable (ξ t) μ) → Integrable (x 0) μ → (∀ t, ∫ ω, ξ t ω ∂μ = 0) →
      ∀ t, ∫ ω, x t ω ∂μ = (1 - a) ^ t * ∫ ω, x 0 ω ∂μ) ∧
    (∀ t, a * (2 - a) * ∫ ω, x t ω ^ 2 ∂μ - s =
      (1 - a) ^ (2 * t) * (a * (2 - a) * ∫ ω, x 0 ω ^ 2 ∂μ - s)) ∧
    (0 < a → a < 2 → Tendsto (fun t ↦ ∫ ω, x t ω ^ 2 ∂μ) atTop (𝓝 (s / (a * (2 - a))))) ∧
    (0 < a → a < 2 → 0 < b → b < 2 →
      Tendsto (fun t ↦ ∫ ω, x t ω * y t ω ∂μ) atTop
        (𝓝 (b * (s / (a * (2 - a))) / (1 - (1 - a) * (1 - b)))) ∧
      Tendsto (fun t ↦ ∫ ω, y t ω ^ 2 ∂μ) atTop
        (𝓝 (s / (a * (2 - a)) * (b * (1 + (1 - a) * (1 - b)) /
          ((2 - b) * (1 - (1 - a) * (1 - b))))))) := by
  obtain ⟨hxL, horth, hX⟩ := iterate_moments hξ hx0 hx hs hξξ hξx
  -- The averages are square integrable and orthogonal to the later noises.
  have hyL : ∀ t, MemLp (y t) 2 μ := by
    intro t
    induction t with
    | zero => exact hy0
    | succ t ih =>
      have e : y (t + 1) = fun ω ↦ (1 - b) * y t ω + b * x (t + 1) ω := funext (hy t)
      rw [e]
      exact (ih.const_mul (1 - b)).add ((hxL (t + 1)).const_mul b)
  have horthy : ∀ t T, t ≤ T → ∫ ω, ξ T ω * y t ω ∂μ = 0 := by
    intro t
    induction t with
    | zero => exact fun T _ ↦ hξy T
    | succ t ih =>
      intro T hT
      have e : (fun ω ↦ ξ T ω * y (t + 1) ω) =
          fun ω ↦ (1 - b) * (ξ T ω * y t ω) + b * (ξ T ω * x (t + 1) ω) := by
        funext ω
        rw [hy]
        ring
      rw [e, integral_lin2 _ _ (integrable_mul' (hξ T) (hyL t))
        (integrable_mul' (hξ T) (hxL (t + 1))), ih T (by omega), horth (t + 1) T hT]
      ring
  -- The recursions of `C t = E[x t y t]` and `Y t = E[y t ^ 2]`.
  have hxy : ∀ t, ∫ ω, x (t + 1) ω * y t ω ∂μ = (1 - a) * ∫ ω, x t ω * y t ω ∂μ := by
    intro t
    have e : (fun ω ↦ x (t + 1) ω * y t ω) =
        fun ω ↦ (1 - a) * (x t ω * y t ω) + 1 * (ξ t ω * y t ω) := by
      funext ω
      rw [hx]
      ring
    rw [e, integral_lin2 _ _ (integrable_mul' (hxL t) (hyL t)) (integrable_mul' (hξ t) (hyL t)),
      horthy t t le_rfl]
    ring
  have hC : ∀ t, ∫ ω, x (t + 1) ω * y (t + 1) ω ∂μ =
      (1 - a) * (1 - b) * ∫ ω, x t ω * y t ω ∂μ + b * ∫ ω, x (t + 1) ω ^ 2 ∂μ := by
    intro t
    have e : (fun ω ↦ x (t + 1) ω * y (t + 1) ω) =
        fun ω ↦ (1 - b) * (x (t + 1) ω * y t ω) + b * x (t + 1) ω ^ 2 := by
      funext ω
      rw [hy]
      ring
    rw [e, integral_lin2 _ _ (integrable_mul' (hxL (t + 1)) (hyL t)) (hxL (t + 1)).integrable_sq,
      hxy]
    ring
  have hY : ∀ t, ∫ ω, y (t + 1) ω ^ 2 ∂μ = (1 - b) ^ 2 * ∫ ω, y t ω ^ 2 ∂μ +
      (2 * b * (1 - b) * (1 - a) * ∫ ω, x t ω * y t ω ∂μ + b ^ 2 * ∫ ω, x (t + 1) ω ^ 2 ∂μ) := by
    intro t
    have e : (fun ω ↦ y (t + 1) ω ^ 2) = fun ω ↦ (1 - b) ^ 2 * y t ω ^ 2 +
        2 * b * (1 - b) * (x (t + 1) ω * y t ω) + b ^ 2 * x (t + 1) ω ^ 2 := by
      funext ω
      rw [hy]
      ring
    rw [e, integral_lin3 _ _ _ (hyL t).integrable_sq (integrable_mul' (hxL (t + 1)) (hyL t))
      (hxL (t + 1)).integrable_sq, hxy]
    ring
  -- The limit of the second moments of the iterates.
  have hXlim : 0 < a → a < 2 →
      Tendsto (fun t ↦ ∫ ω, x t ω ^ 2 ∂μ) atTop (𝓝 (s / (a * (2 - a)))) := by
    intro ha ha2
    have habs : |(1 - a) ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have h := MathlibExt.AffineRecurrence.affine_tendsto_fixedPoint
      (x := fun t ↦ ∫ ω, x t ω ^ 2 ∂μ) hX habs
    rwa [show 1 - (1 - a) ^ 2 = a * (2 - a) by ring] at h
  refine ⟨fun hξi hx0i hmean t ↦ ?_, fun t ↦ ?_, hXlim, fun ha ha2 hb hb2 ↦ ?_⟩
  · -- The means.
    have hxi : ∀ t, Integrable (x t) μ := by
      intro t
      induction t with
      | zero => exact hx0i
      | succ t ih =>
        have e : x (t + 1) = fun ω ↦ (1 - a) * x t ω + ξ t ω := funext (hx t)
        rw [e]
        exact (ih.const_mul (1 - a)).add (hξi t)
    induction t with
    | zero => simp
    | succ t ih =>
      have e : (fun ω ↦ x (t + 1) ω) = fun ω ↦ (1 - a) * x t ω + 1 * ξ t ω := by
        funext ω
        rw [hx]
        ring
      rw [e, integral_lin2 _ _ (hxi t) (hξi t), hmean, ih, pow_succ]
      ring
  · -- The closed form: `a (2 - a) X t - s` is multiplied by `(1 - a)²` at each step.
    have h := MathlibExt.AffineRecurrence.errorCorrection_eq (1 - (1 - a) ^ 2) 0
      (v := fun t ↦ a * (2 - a) * ∫ ω, x t ω ^ 2 ∂μ - s) (fun t ↦ by
        simp only [hX t]
        ring) t
    simp only [sub_zero, zero_add, sub_sub_cancel] at h
    rw [h, pow_mul]
  · have hρ : |(1 - a) * (1 - b)| < 1 := by
      rw [abs_mul]
      have h1 : |1 - a| < 1 := by rw [abs_lt]; constructor <;> linarith
      have h2 : |1 - b| < 1 := by rw [abs_lt]; constructor <;> linarith
      nlinarith [abs_nonneg (1 - a), abs_nonneg (1 - b)]
    have hXs := (hXlim ha ha2).comp (tendsto_add_atTop_nat 1)
    have hClim := tendsto_of_affine_of_tendsto (c := fun t ↦ ∫ ω, x t ω * y t ω ∂μ)
      (f := fun t ↦ b * ∫ ω, x (t + 1) ω ^ 2 ∂μ) hρ hC (hXs.const_mul b)
    refine ⟨hClim, ?_⟩
    have hb' : |(1 - b) ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hYlim := tendsto_of_affine_of_tendsto (c := fun t ↦ ∫ ω, y t ω ^ 2 ∂μ)
      (f := fun t ↦ 2 * b * (1 - b) * (1 - a) * ∫ ω, x t ω * y t ω ∂μ +
        b ^ 2 * ∫ ω, x (t + 1) ω ^ 2 ∂μ) hb' hY
      ((hClim.const_mul (2 * b * (1 - b) * (1 - a))).add (hXs.const_mul (b ^ 2)))
    convert hYlim using 2
    have h1 : (1 : ℝ) - (1 - a) * (1 - b) ≠ 0 := by
      have := le_abs_self ((1 - a) * (1 - b))
      intro h
      linarith
    have h2 : (2 : ℝ) - b ≠ 0 := by linarith
    have h3 : (1 : ℝ) - (1 - b) ^ 2 ≠ 0 := by nlinarith
    have h4 : a * (2 - a) ≠ 0 := by nlinarith
    field_simp
    ring

/-- **The factor $F = b(1 + \rho)/((2 - b)(1 - \rho))$ by which, for $0 < a < 2$, an exponential
average of weight $b \le 1$ multiplies the limiting second moment is at most $b/(a + b - ab) \le 1$,
and at least half of this bound for steps $a \le 1$.** Let $a \ge 0$ and $0 < b \le 1$ be real
numbers, $\rho = (1 - a)(1 - b)$, so that $1 - \rho = a + b - ab$, and
$F = b(1 + \rho)/((2 - b)(1 - \rho))$.

1. $F \le b/(a + b - ab)$.
2. $b/(a + b - ab) \le 1$.
3. If moreover $a \le 1$, then $b/(2(a + b - ab)) \le F$.

Under the hypotheses of `tendsto_integral_exponentialAverage` with $0 < a < 2$ and $0 < b \le 1$,
$F$ is the factor by which the exponential average with weight $b$ multiplies the limiting second
moment of the iterates, for instance of the weights in a training with the constant step $a$ (times
the curvature).

Source: derived here. Background: B. T. Polyak and A. B. Juditsky, *Acceleration of Stochastic
Approximation by Averaging*, SIAM Journal on Control and Optimization 30, 1992 (not read;
unverified). -/
theorem exponentialAverage_factor_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hb1 : b ≤ 1) :
    b * (1 + (1 - a) * (1 - b)) / ((2 - b) * (1 - (1 - a) * (1 - b))) ≤ b / (a + b - a * b) ∧
    b / (a + b - a * b) ≤ 1 ∧
    (a ≤ 1 → b / (2 * (a + b - a * b)) ≤
      b * (1 + (1 - a) * (1 - b)) / ((2 - b) * (1 - (1 - a) * (1 - b)))) := by
  -- `1 - (1 - a)(1 - b) = a + b - a b = a (1 - b) + b ≥ b > 0`.
  have hd : 1 - (1 - a) * (1 - b) = a + b - a * b := by ring
  have hab : 0 ≤ a * (1 - b) := mul_nonneg ha (by linarith)
  have hd0 : 0 < a + b - a * b := by nlinarith
  have h2b : 0 < 2 - b := by linarith
  rw [hd]
  refine ⟨?_, ?_, fun ha1 ↦ ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hd0]
    have : (1 - a) * (1 - b) ≤ 1 - b := by nlinarith
    have := mul_le_mul_of_nonneg_left this (le_of_lt (mul_pos hb hd0))
    nlinarith
  · rw [div_le_one hd0]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hρ : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ b * (a + b - a * b) * (2 * (1 - a) * (1 - b) + b) := by positivity
    nlinarith

-- The second moment of the iterates of a stochastic gradient step `η` on `h x² / 2`, with
-- gradient noises `ζ t` of second moment `v / B`, tends to `η v / (B h (2 - η h))`.
private theorem tendsto_integral_sq_gradientStep {η h v B : ℝ} (hηh : 0 < η * h)
    (hηh2 : η * h < 2) {ζ x : ℕ → Ω → ℝ} (hζ : ∀ t, MemLp (ζ t) 2 μ) (hx0 : MemLp (x 0) 2 μ)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - η * (h * x t ω + ζ t ω))
    (hv : ∀ t, ∫ ω, ζ t ω ^ 2 ∂μ = v / B) (hζζ : ∀ u t, u < t → ∫ ω, ζ t ω * ζ u ω ∂μ = 0)
    (hζx : ∀ t, ∫ ω, ζ t ω * x 0 ω ∂μ = 0) :
    Tendsto (fun t ↦ ∫ ω, x t ω ^ 2 ∂μ) atTop (𝓝 (η * v / (B * h * (2 - η * h)))) := by
  -- The recursion with `a = η h` and the noises `-η ζ t`, of second moment `η² v / B`.
  have hlim := (tendsto_integral_exponentialAverage (b := 1) (y := x) (s := η ^ 2 * (v / B))
    (ξ := fun t ω ↦ -η * ζ t ω) (fun t ↦ (hζ t).const_mul (-η)) hx0 hx0
    (fun t ω ↦ by rw [hx]; ring) (fun t ω ↦ by ring)
    (fun t ↦ by
      simp only [mul_pow, neg_sq]
      rw [integral_const_mul, hv])
    (fun u t hut ↦ by
      simp only [show ∀ ω, -η * ζ t ω * (-η * ζ u ω) = η ^ 2 * (ζ t ω * ζ u ω) from
        fun ω ↦ by ring]
      rw [integral_const_mul, hζζ u t hut, mul_zero])
    (fun t ↦ by
      simp only [mul_assoc]
      rw [integral_const_mul, hζx, mul_zero])
    (fun t ↦ by
      simp only [mul_assoc]
      rw [integral_const_mul, hζx, mul_zero])).2.2.1 hηh hηh2
  convert hlim using 2
  have hη : η ≠ 0 := by rintro rfl; simp at hηh
  have hh : h ≠ 0 := by rintro rfl; simp at hηh
  have h2 : 2 - η * h ≠ 0 := by linarith
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  · field_simp

/-- **For a stochastic gradient step $\eta$ on $h x^2/2$ with $0 < \eta h < 2$ and gradient noises
of second moment $v/B$, the second moment of the iterate tends to $\eta v/(Bh(2 - \eta h))$;
multiplying the step and the batch size by $c > 0$ with $c\eta h < 2$ multiplies this limit by
$(2 - \eta h)/(2 - c\eta h)$.** Let $\mu$ be a measure on a set $\Omega$, for example a probability
measure, write $\mathbb{E}$ for the integral against $\mu$, and let $\eta, h, v, B$ be real numbers
with $0 < \eta h < 2$.

1. Let $x_0$ and $\zeta_0, \zeta_1, \dots$ be square-integrable real functions on $\Omega$ with the
   same second moment $\mathbb{E}[\zeta_t^2] = v/B$, orthogonal to each other and to the start
   ($\mathbb{E}[\zeta_t \zeta_u] = 0$ for $u < t$ and $\mathbb{E}[\zeta_t x_0] = 0$), and let
   $x_{t+1} = x_t - \eta(h x_t + \zeta_t)$. Then $\mathbb{E}[x_t^2]$ tends to
   $\eta v/(Bh(2 - \eta h))$.
2. Let $c > 0$ with $c\eta h < 2$, and let $x_0$ and $\zeta_0, \zeta_1, \dots$ be as in item 1
   except that $\mathbb{E}[\zeta_t^2] = v/(cB)$, with $x_{t+1} = x_t - c\eta(h x_t + \zeta_t)$. Then
   $\mathbb{E}[x_t^2]$ tends to $\eta v/(Bh(2 - \eta h)) \cdot (2 - \eta h)/(2 - c\eta h)$.

On a probability space, for $\eta, h > 0$ and whole numbers $B, cB \ge 1$, $x_t$ can be the
deviation of a weight from the optimum of the loss $h x^2/2$, $\eta$ the step and $\zeta_t$ the
noise of a gradient averaged over a batch of $B$ examples ($cB$ in item 2), whose noises are
independent, centred, of variance $v$ and independent of the start.

Source: derived here. Background: B. T. Polyak and A. B. Juditsky, *Acceleration of Stochastic
Approximation by Averaging*, SIAM Journal on Control and Optimization 30, 1992 (not read;
unverified). -/
theorem tendsto_integral_sq_stochasticGradient {η h v B : ℝ} (hηh : 0 < η * h)
    (hηh2 : η * h < 2) :
    (∀ ζ x : ℕ → Ω → ℝ, (∀ t, MemLp (ζ t) 2 μ) → MemLp (x 0) 2 μ →
      (∀ t ω, x (t + 1) ω = x t ω - η * (h * x t ω + ζ t ω)) →
      (∀ t, ∫ ω, ζ t ω ^ 2 ∂μ = v / B) → (∀ u t, u < t → ∫ ω, ζ t ω * ζ u ω ∂μ = 0) →
      (∀ t, ∫ ω, ζ t ω * x 0 ω ∂μ = 0) →
      Tendsto (fun t ↦ ∫ ω, x t ω ^ 2 ∂μ) atTop (𝓝 (η * v / (B * h * (2 - η * h))))) ∧
    (∀ c : ℝ, 0 < c → c * η * h < 2 →
      ∀ ζ x : ℕ → Ω → ℝ, (∀ t, MemLp (ζ t) 2 μ) → MemLp (x 0) 2 μ →
      (∀ t ω, x (t + 1) ω = x t ω - c * η * (h * x t ω + ζ t ω)) →
      (∀ t, ∫ ω, ζ t ω ^ 2 ∂μ = v / (c * B)) → (∀ u t, u < t → ∫ ω, ζ t ω * ζ u ω ∂μ = 0) →
      (∀ t, ∫ ω, ζ t ω * x 0 ω ∂μ = 0) →
      Tendsto (fun t ↦ ∫ ω, x t ω ^ 2 ∂μ) atTop
        (𝓝 (η * v / (B * h * (2 - η * h)) * ((2 - η * h) / (2 - c * η * h))))) := by
  refine ⟨fun ζ x hζ hx0 hx hv hζζ hζx ↦
    tendsto_integral_sq_gradientStep hηh hηh2 hζ hx0 hx hv hζζ hζx,
    fun c hc hc2 ζ x hζ hx0 hx hv hζζ hζx ↦ ?_⟩
  have hlim := tendsto_integral_sq_gradientStep (η := c * η) (B := c * B)
    (by rw [mul_assoc]; positivity) hc2 hζ hx0 hx hv hζζ hζx
  convert hlim using 2
  have h2 : 2 - η * h ≠ 0 := by linarith
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  rcases eq_or_ne (2 - c * η * h) 0 with h3 | h3
  · rw [h3]; simp
  field_simp

end MathlibExt.Probability.TimeSeries.ExponentialAverageOfIterates
