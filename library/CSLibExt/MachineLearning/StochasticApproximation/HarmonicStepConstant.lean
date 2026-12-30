/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space

import MathlibExt.Analysis.Series.AveragingRecursion
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Steps $a/(t+1)$ in stochastic approximation with orthogonal noises of one second moment

How should one choose the constant $a$ in the steps $a/(t+1)$ of stochastic approximation? This
module answers the question on the simplest problem: the gradient $h x$ of $\frac h2 x^2$ is
observed with orthogonal noises of the same second moment $\sigma^2$. The second moment $m_t$ of
the iterate $X_t$ then satisfies an exact recursion: $t m_t$ converges when $2ah > 1$, is at
least $a^2 \sigma^2 \sum_{k<t} \frac{1}{k+1}$ when $2ah \le 1$, and the choice $a = 1/h$ gives
$m_t = \sigma^2 / (h^2 t)$ exactly.

Throughout, $\mu$ is a measure on $\Omega$, $a$, $h$ and $\sigma$ are real numbers, and the
iterates $X_t$ and the noises $\varepsilon_t$ are real functions on $\Omega$ with
$X_{t+1} = X_t - \frac{a}{t+1} (h X_t + \varepsilon_t)$, with $X_0$ and every $\varepsilon_t$
square integrable, $\int \varepsilon_s \varepsilon_t \, d\mu = 0$ for $s \ne t$,
$\int \varepsilon_t^2 \, d\mu = \sigma^2$ and $\int X_0 \varepsilon_t \, d\mu = 0$ for every $t$.
Write $m_t = \int X_t^2 \, d\mu$.

* `IsNoisyHarmonicRun`: the iterates and the noises satisfy these conditions.
* `second_moment_step`: for every such run,
  $m_{t+1} = (1 - \frac{ah}{t+1})^2 m_t + \frac{a^2 \sigma^2}{(t+1)^2}$ for every $t$.
* `second_moment_limit`: for every such run with $2ah > 1$, $t m_t \to a^2 \sigma^2 / (2ah - 1)$
  as $t \to \infty$, and $\sigma^2 / h^2 \le a^2 \sigma^2 / (2ah - 1)$ with equality exactly when
  $\sigma = 0$ or $ah = 1$.
* `second_moment_lower_bound`: for every such run with $2ah \le 1$,
  $t m_t \ge a^2 \sigma^2 \sum_{k<t} \frac{1}{k+1}$ for every $t$, and $t m_t \to \infty$ when
  $a \ne 0$ and $\sigma \ne 0$.
* `second_moment_best_step`: for every such run with $ah = 1$, $m_t = \sigma^2 / (h^2 t)$ for every
  $t \ge 1$.

**Reading.** With $h = 1$ and fair random signs as noises ($\sigma = 1$), started at $5$: the
steps $1/(t+1)$ give $m_t = 1/t$ for every $t \ge 1$, the steps $2/(t+1)$ give
$t m_t \to 4/3$, and the steps $1/(2(t+1))$ give $t m_t \to \infty$.

## References

* H. Robbins and S. Monro, *A stochastic approximation method*, Annals of Mathematical
  Statistics 22 (1951).
* K. L. Chung, *On a stochastic approximation method*, Annals of Mathematical Statistics 25 (1954).
* J. Sacks, *Asymptotic distribution of stochastic approximation procedures*, Annals of
  Mathematical Statistics 29 (1958).
* F. Bach and E. Moulines, *Non-asymptotic analysis of stochastic approximation algorithms for
  machine learning*, Advances in Neural Information Processing Systems 24 (2011).
-/

@[expose] public section

namespace Cslib.MachineLearning.StochasticApproximation.HarmonicStepConstant

open Finset Filter Topology MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a h σ : ℝ} {X ε : ℕ → Ω → ℝ}

/-- **Steps $a/(t+1)$ on $\frac h2 x^2$ with orthogonal noises of the same second moment.**
For a measure $\mu$ on $\Omega$, real numbers $a$, $h$ and $\sigma$, iterates $X_t$ and noises
$\varepsilon_t$ (real functions on $\Omega$, $t = 0, 1, \dots$), the predicate says that
$X_{t+1} = X_t - \frac{a}{t+1} (h X_t + \varepsilon_t)$ at every point, which is a step of size
$a/(t+1)$ along the gradient $h X_t$ of $\frac h2 x^2$ observed with the noise $\varepsilon_t$;
that $X_0$ and every $\varepsilon_t$ are square integrable; that
$\int \varepsilon_s \varepsilon_t \, d\mu = 0$ for $s \ne t$; and that
$\int \varepsilon_t^2 \, d\mu = \sigma^2$ and $\int X_0 \varepsilon_t \, d\mu = 0$ for every $t$.

Source: the stochastic approximation method of H. Robbins and S. Monro, *A stochastic
approximation method*, Annals of Mathematical Statistics 22 (1951), with the steps $a/(t+1)$,
for the gradient of $\frac h2 x^2$ observed with additive noise; written here as a predicate on
the iterates and the noises. -/
structure IsNoisyHarmonicRun (μ : Measure Ω) (a h σ : ℝ) (X ε : ℕ → Ω → ℝ) : Prop where
  /-- One step: the gradient $h x$ of $\frac h2 x^2$ is observed with the noise $\varepsilon_t$,
  and the step size is $a/(t+1)$. -/
  step : ∀ t ω, X (t + 1) ω = X t ω - a / ((t : ℝ) + 1) * (h * X t ω + ε t ω)
  /-- The start has a finite second moment. -/
  memLp_start : MemLp (X 0) 2 μ
  /-- Every noise has a finite second moment. -/
  memLp_noise : ∀ t, MemLp (ε t) 2 μ
  /-- Distinct noises are orthogonal. -/
  orthogonal : ∀ s t, s ≠ t → ∫ ω, ε s ω * ε t ω ∂μ = 0
  /-- Every noise has the second moment $\sigma^2$. -/
  second_moment : ∀ t, ∫ ω, ε t ω ^ 2 ∂μ = σ ^ 2
  /-- The start is orthogonal to every noise. -/
  start_orthogonal : ∀ t, ∫ ω, X 0 ω * ε t ω ∂μ = 0

namespace IsNoisyHarmonicRun

-- Every iterate has a finite second moment.
private lemma memLp_iterate (hX : IsNoisyHarmonicRun μ a h σ X ε) : ∀ t, MemLp (X t) 2 μ
  | 0 => hX.memLp_start
  | t + 1 => by
    have e : X (t + 1) = fun ω => (1 - a * h / ((t : ℝ) + 1)) * X t ω -
        a / ((t : ℝ) + 1) * ε t ω := by
      funext ω
      rw [hX.step]
      ring
    rw [e]
    exact ((hX.memLp_iterate t).const_mul _).sub ((hX.memLp_noise t).const_mul _)

-- Every iterate is orthogonal to the noises of its step and of the later steps.
private lemma integral_mul_noise (hX : IsNoisyHarmonicRun μ a h σ X ε) :
    ∀ t s, t ≤ s → ∫ ω, X t ω * ε s ω ∂μ = 0
  | 0, s, _ => hX.start_orthogonal s
  | t + 1, s, hts => by
    have e : (fun ω => X (t + 1) ω * ε s ω) = fun ω =>
        (1 - a * h / ((t : ℝ) + 1)) * (X t ω * ε s ω) - a / ((t : ℝ) + 1) * (ε t ω * ε s ω) := by
      funext ω
      rw [hX.step]
      ring
    rw [e, integral_sub, integral_const_mul, integral_const_mul,
      hX.integral_mul_noise t s (by omega), hX.orthogonal t s (by omega)]
    · ring
    · exact ((hX.memLp_iterate t).integrable_mul (hX.memLp_noise s)).const_mul _
    · exact ((hX.memLp_noise t).integrable_mul (hX.memLp_noise s)).const_mul _

end IsNoisyHarmonicRun

/-- **With steps $a/(t+1)$ on $\frac h2 x^2$ and orthogonal noises of second moment $\sigma^2$, the
second moments satisfy $m_{t+1} = (1 - \frac{ah}{t+1})^2 m_t + \frac{a^2 \sigma^2}{(t+1)^2}$.** Let
$\mu$ be a measure on $\Omega$, let $a$, $h$ and $\sigma$ be real numbers, and let $X_t$ and
$\varepsilon_t$, $t = 0, 1, \dots$, be real functions on $\Omega$ with
$X_{t+1} = X_t - \frac{a}{t+1} (h X_t + \varepsilon_t)$: steps of size $a/(t+1)$ along the gradient
of $\frac h2 x^2$ observed with the noise $\varepsilon_t$. Assume that $X_0$ and every
$\varepsilon_t$ are square integrable, that $\int \varepsilon_s \varepsilon_t \, d\mu = 0$ for
$s \ne t$, and that $\int \varepsilon_t^2 \, d\mu = \sigma^2$ and
$\int X_0 \varepsilon_t \, d\mu = 0$ for every $t$. Let $m_t = \int X_t^2 \, d\mu$. Then for every
$t \ge 0$,
$$m_{t+1} = \Bigl(1 - \frac{ah}{t+1}\Bigr)^2 m_t + \frac{a^2 \sigma^2}{(t+1)^2}.$$

Source: derived here. -/
theorem second_moment_step (hX : IsNoisyHarmonicRun μ a h σ X ε) (t : ℕ) :
    ∫ ω, X (t + 1) ω ^ 2 ∂μ =
      (1 - a * h / ((t : ℝ) + 1)) ^ 2 * ∫ ω, X t ω ^ 2 ∂μ + a ^ 2 * σ ^ 2 / ((t : ℝ) + 1) ^ 2 := by
  set q := 1 - a * h / ((t : ℝ) + 1)
  set b := a / ((t : ℝ) + 1)
  have e : (fun ω => X (t + 1) ω ^ 2) = fun ω =>
      q ^ 2 * X t ω ^ 2 - 2 * q * b * (X t ω * ε t ω) + b ^ 2 * ε t ω ^ 2 := by
    funext ω
    rw [hX.step]
    simp only [q, b]
    ring
  have hXt := hX.memLp_iterate t
  have hεt := hX.memLp_noise t
  rw [e, integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul,
    hX.integral_mul_noise t t le_rfl, hX.second_moment t]
  · simp only [b]
    field_simp
    ring
  · exact hXt.integrable_sq.const_mul _
  · exact (hXt.integrable_mul hεt).const_mul _
  · exact (hXt.integrable_sq.const_mul _).sub ((hXt.integrable_mul hεt).const_mul _)
  · exact hεt.integrable_sq.const_mul _

/-! ### The recursion of the second moments

The sequences $t m_t$ along the recursion of the second moments. -/

-- One step of `t m_t`: `(t + 1) m_{t+1} = (t + 1 - c)² m_t / (t + 1) + K / (t + 1)`.
private lemma succ_mul_eq {c K : ℝ} {m : ℕ → ℝ}
    (hrec : ∀ t : ℕ, m (t + 1) = (1 - c / ((t : ℝ) + 1)) ^ 2 * m t + K / ((t : ℝ) + 1) ^ 2)
    (t : ℕ) :
    ((t : ℝ) + 1) * m (t + 1) =
      ((t : ℝ) + 1 - c) ^ 2 / ((t : ℝ) + 1) * m t + K / ((t : ℝ) + 1) := by
  have ht : (0 : ℝ) < t + 1 := by positivity
  rw [hrec]
  field_simp

-- For `2c ≤ 1`, `t m_t` grows at least like `K` times the harmonic sums.
private lemma lower_of_recursion {c K : ℝ} (hc : 2 * c ≤ 1) {m : ℕ → ℝ} (hm : ∀ t, 0 ≤ m t)
    (hrec : ∀ t : ℕ, m (t + 1) = (1 - c / ((t : ℝ) + 1)) ^ 2 * m t + K / ((t : ℝ) + 1) ^ 2) :
    ∀ t : ℕ, K * ∑ k ∈ range t, 1 / ((k : ℝ) + 1) ≤ t * m t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : (0 : ℝ) < t + 1 := by positivity
    have key : (t : ℝ) ≤ ((t : ℝ) + 1 - c) ^ 2 / ((t : ℝ) + 1) := by
      rw [le_div_iff₀ ht]
      have h1 : 0 ≤ ((t : ℝ) + 1) * (1 - 2 * c) := mul_nonneg ht.le (by linarith)
      nlinarith [sq_nonneg c]
    have hstep := succ_mul_eq hrec t
    have hmono : (t : ℝ) * m t ≤ ((t : ℝ) + 1 - c) ^ 2 / ((t : ℝ) + 1) * m t :=
      mul_le_mul_of_nonneg_right key (hm t)
    rw [sum_range_succ, mul_add]
    push_cast
    rw [hstep, mul_one_div]
    linarith

-- For `2c > 1`, `t m_t` tends to `K / (2c - 1)`.
private lemma limit_of_recursion {c K : ℝ} (hc : 1 < 2 * c) {m : ℕ → ℝ}
    (hrec : ∀ t : ℕ, m (t + 1) = (1 - c / ((t : ℝ) + 1)) ^ 2 * m t + K / ((t : ℝ) + 1) ^ 2) :
    Tendsto (fun t : ℕ => (t : ℝ) * m t) atTop (𝓝 (K / (2 * c - 1))) := by
  have hc1 : 0 < 2 * c - 1 := by linarith
  set L := K / (2 * c - 1) with hL
  -- the gains `α t` and inputs `z t` of the averaging recursion of `t m_t - L`
  set D : ℕ → ℝ := fun t => (2 * c - 1) * ((t : ℝ) + 1) - c ^ 2 with hDdef
  set α : ℕ → ℝ := fun t => D t / ((t : ℝ) * ((t : ℝ) + 1)) with hα
  set z : ℕ → ℝ := fun t => (L * c ^ 2 - K) / D t with hz
  set e : ℕ → ℝ := fun t => (t : ℝ) * m t - L with he
  set T₀ : ℕ := ⌈2 * c ^ 2 / (2 * c - 1)⌉₊ + ⌈2 * c⌉₊ + 1 with hT₀
  have hlarge : ∀ t : ℕ, T₀ ≤ t →
      2 * c ^ 2 ≤ (2 * c - 1) * t ∧ 2 * c ≤ t ∧ (1 : ℝ) ≤ t := by
    intro t ht
    have h1 : 2 * c ^ 2 / (2 * c - 1) ≤ ⌈2 * c ^ 2 / (2 * c - 1)⌉₊ := Nat.le_ceil _
    have h2 : 2 * c ≤ ⌈2 * c⌉₊ := Nat.le_ceil _
    have h3 : ((T₀ : ℕ) : ℝ) ≤ t := by exact_mod_cast ht
    have h4 : ((T₀ : ℕ) : ℝ) = ⌈2 * c ^ 2 / (2 * c - 1)⌉₊ + ⌈2 * c⌉₊ + 1 := by
      rw [hT₀]; push_cast; ring
    have h5 : (0 : ℝ) ≤ ⌈2 * c⌉₊ := by positivity
    have h6 : (0 : ℝ) ≤ ⌈2 * c ^ 2 / (2 * c - 1)⌉₊ := by positivity
    refine ⟨?_, by linarith, by linarith⟩
    have : 2 * c ^ 2 / (2 * c - 1) ≤ t := by linarith
    rw [div_le_iff₀ hc1] at this
    linarith
  have hDpos : ∀ t : ℕ, T₀ ≤ t → (2 * c - 1) * ((t : ℝ) + 1) / 2 ≤ D t := by
    intro t ht
    obtain ⟨h1, -, -⟩ := hlarge t ht
    simp only [hDdef]
    nlinarith
  have hrecu : ∀ t : ℕ, T₀ ≤ t → e (t + 1) = (1 - α t) * e t + α t * z t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hlarge t ht
    have hD0 : D t ≠ 0 := (lt_of_lt_of_le (by positivity) (hDpos t ht)).ne'
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have hαz : α t * z t = (L * c ^ 2 - K) / ((t : ℝ) * ((t : ℝ) + 1)) := by
      simp only [hα, hz]
      field_simp
    have hK : K = L * (2 * c - 1) := by rw [hL, div_mul_cancel₀ K hc1.ne']
    have hstep := succ_mul_eq hrec t
    rw [hαz]
    simp only [he, hα]
    push_cast
    rw [hstep, hK]
    simp only [hDdef]
    field_simp
    ring
  -- bounds on the gains
  have hαbd : ∀ t : ℕ, T₀ ≤ t →
      α t ∈ Set.Icc (0 : ℝ) 1 ∧ (2 * c - 1) / (2 * ((t : ℝ) + 1)) ≤ α t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hlarge t ht
    have hD := hDpos t ht
    have hpos : (0 : ℝ) < (t : ℝ) * ((t : ℝ) + 1) := by positivity
    have hD' : D t ≤ (t : ℝ) * ((t : ℝ) + 1) := by
      simp only [hDdef]
      nlinarith [mul_le_mul_of_nonneg_right (show 2 * c - 1 ≤ (t : ℝ) by linarith)
        (show (0 : ℝ) ≤ (t : ℝ) + 1 by positivity), sq_nonneg c]
    refine ⟨⟨div_nonneg (le_trans (by positivity) hD) hpos.le, ?_⟩, ?_⟩
    · rw [hα, div_le_one hpos]
      exact hD'
    · simp only [hα]
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith
  have hmem : ∀ n : ℕ, α (n + T₀) ∈ Set.Icc (0 : ℝ) 1 := fun n => (hαbd (n + T₀) (by omega)).1
  have hdiv : Tendsto (fun N => ∑ n ∈ range N, α (n + T₀)) atTop atTop := by
    have hκ : 0 < (2 * c - 1) / (2 * ((T₀ : ℝ) + 1)) := by positivity
    refine tendsto_atTop_mono (fun N => ?_)
      ((Real.tendsto_sum_range_one_div_nat_succ_atTop).const_mul_atTop hκ)
    rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    refine le_trans ?_ (hαbd (n + T₀) (by omega)).2
    have e1 : (2 * c - 1) / (2 * ((T₀ : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) =
        (2 * c - 1) / (2 * (((T₀ : ℝ) + 1) * ((n : ℝ) + 1))) := by
      field_simp
    rw [e1]
    push_cast
    apply div_le_div_of_nonneg_left hc1.le (by positivity)
    have hn : (0 : ℝ) ≤ n := by positivity
    have hT : (0 : ℝ) ≤ T₀ := by positivity
    nlinarith
  have hzlim : Tendsto (fun n => z (n + T₀)) atTop (𝓝 0) := by
    have hDlim : Tendsto D atTop atTop := by
      have h1 : Tendsto (fun t : ℕ => (2 * c - 1) * ((t : ℝ) + 1)) atTop atTop :=
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hc1
      exact (tendsto_atTop_add_const_right _ (-c ^ 2) h1).congr fun t => by simp only [hDdef]; ring
    exact (tendsto_const_nhds.div_atTop hDlim).comp (tendsto_add_atTop_nat T₀)
  have hx := MetaMathlibExt.tendsto_zero_of_averaging hmem hdiv hzlim
    (x := fun n => e (n + T₀)) (fun n => by
      rw [show n + 1 + T₀ = (n + T₀) + 1 by omega]
      exact hrecu (n + T₀) (by omega))
  have he0 : Tendsto e atTop (𝓝 0) := (tendsto_add_atTop_iff_nat T₀).1 hx
  have := he0.add_const L
  simp only [he, zero_add, sub_add_cancel] at this
  exact this

-- For `c = 1`, `t² m_t = K t`.
private lemma exact_of_recursion {K : ℝ} {m : ℕ → ℝ}
    (hrec : ∀ t : ℕ, m (t + 1) = (1 - 1 / ((t : ℝ) + 1)) ^ 2 * m t + K / ((t : ℝ) + 1) ^ 2) :
    ∀ t : ℕ, (t : ℝ) ^ 2 * m t = K * t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : (0 : ℝ) < t + 1 := by positivity
    push_cast
    rw [hrec]
    field_simp
    linear_combination ih

/-- **With steps $a/(t+1)$ on $\frac h2 x^2$, orthogonal noises of second moment $\sigma^2$ and
$2ah > 1$, $t m_t$ tends to $a^2 \sigma^2 / (2ah - 1)$, which is at least $\sigma^2 / h^2$, with
equality exactly when $\sigma = 0$ or $ah = 1$.** Let $\mu$ be a measure on $\Omega$, let $a$, $h$
and $\sigma$ be real numbers, and let $X_t$ and $\varepsilon_t$, $t = 0, 1, \dots$, be real
functions on $\Omega$ with $X_{t+1} = X_t - \frac{a}{t+1} (h X_t + \varepsilon_t)$: steps of size
$a/(t+1)$ along the gradient of $\frac h2 x^2$ observed with the noise $\varepsilon_t$. Assume that
$X_0$ and every $\varepsilon_t$ are square integrable, that
$\int \varepsilon_s \varepsilon_t \, d\mu = 0$ for $s \ne t$, and that
$\int \varepsilon_t^2 \, d\mu = \sigma^2$ and $\int X_0 \varepsilon_t \, d\mu = 0$ for every $t$.
Let $m_t = \int X_t^2 \, d\mu$. Assume $2ah > 1$ (so $h \ne 0$). Then:

1. $t m_t$ tends to $a^2 \sigma^2 / (2ah - 1)$ as $t \to \infty$;
2. $\sigma^2 / h^2 \le a^2 \sigma^2 / (2ah - 1)$, with equality exactly when $\sigma = 0$ or
   $ah = 1$.

Source: in substance, for independent noises, this limit of $t m_t$ is in K. L. Chung, *On a
stochastic approximation method*, Annals of Mathematical Statistics 25 (1954), and its constant
$a^2 \sigma^2 / (2ah - 1)$ is the asymptotic variance of $\sqrt t \, X_t$ in J. Sacks, *Asymptotic
distribution of stochastic approximation procedures*, Annals of Mathematical Statistics 29 (1958).
Upper bounds on the mean squared error for steps $C/t$, with three cases according as twice $C$
times the curvature is above, equal to or below $1$, are, in substance, in F. Bach and E. Moulines,
*Non-asymptotic analysis of stochastic approximation algorithms for machine learning*, Advances in
Neural Information Processing Systems 24 (2011). Derived here: the limit for orthogonal noises, item
2, and the proofs. -/
theorem second_moment_limit (hX : IsNoisyHarmonicRun μ a h σ X ε) (h2 : 1 < 2 * a * h) :
    Tendsto (fun t : ℕ => (t : ℝ) * ∫ ω, X t ω ^ 2 ∂μ) atTop
        (𝓝 (a ^ 2 * σ ^ 2 / (2 * a * h - 1))) ∧
      σ ^ 2 / h ^ 2 ≤ a ^ 2 * σ ^ 2 / (2 * a * h - 1) ∧
      (σ ^ 2 / h ^ 2 = a ^ 2 * σ ^ 2 / (2 * a * h - 1) ↔ σ = 0 ∨ a * h = 1) := by
  have hc : 1 < 2 * (a * h) := by linarith
  refine ⟨?_, ?_⟩
  · have := limit_of_recursion hc (m := fun t => ∫ ω, X t ω ^ 2 ∂μ) (K := a ^ 2 * σ ^ 2)
      (fun t => by rw [second_moment_step hX t])
    simpa only [mul_assoc] using this
  · have hh : h ≠ 0 := by rintro rfl; simp at h2; linarith
    have hpos : 0 < 2 * a * h - 1 := by linarith
    have hpos' := hpos.ne'
    have hdiff : a ^ 2 * σ ^ 2 / (2 * a * h - 1) - σ ^ 2 / h ^ 2 =
        σ ^ 2 * (a * h - 1) ^ 2 / (h ^ 2 * (2 * a * h - 1)) := by
      rw [div_sub_div _ _ hpos' (pow_ne_zero 2 hh), div_eq_div_iff
        (mul_ne_zero hpos' (pow_ne_zero 2 hh)) (mul_ne_zero (pow_ne_zero 2 hh) hpos')]
      ring
    have hnn : 0 ≤ σ ^ 2 * (a * h - 1) ^ 2 / (h ^ 2 * (2 * a * h - 1)) := by positivity
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq
      have h0 : σ ^ 2 * (a * h - 1) ^ 2 / (h ^ 2 * (2 * a * h - 1)) = 0 := by linarith
      rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 h0)
        · exact Or.inr (by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0])
      · exfalso
        have : h ^ 2 * (2 * a * h - 1) ≠ 0 := by positivity
        exact this h0
    · rintro (h0 | h0)
      · subst h0; simp
      · have : σ ^ 2 * (a * h - 1) ^ 2 / (h ^ 2 * (2 * a * h - 1)) = 0 := by
          rw [h0]; simp
        linarith

/-- **With steps $a/(t+1)$ on $\frac h2 x^2$, orthogonal noises of second moment $\sigma^2$ and
$2ah \le 1$, $t m_t \ge a^2 \sigma^2 \sum_{k<t} \frac{1}{k+1}$ for every $t$, and $t m_t$ tends to
infinity when $a \ne 0$ and $\sigma \ne 0$.** Let $\mu$ be a measure on $\Omega$, let $a$, $h$ and
$\sigma$ be real numbers, and let $X_t$ and $\varepsilon_t$, $t = 0, 1, \dots$, be real functions on
$\Omega$ with $X_{t+1} = X_t - \frac{a}{t+1} (h X_t + \varepsilon_t)$: steps of size $a/(t+1)$ along
the gradient of $\frac h2 x^2$ observed with the noise $\varepsilon_t$. Assume that $X_0$ and every
$\varepsilon_t$ are square integrable, that $\int \varepsilon_s \varepsilon_t \, d\mu = 0$ for
$s \ne t$, and that $\int \varepsilon_t^2 \, d\mu = \sigma^2$ and
$\int X_0 \varepsilon_t \, d\mu = 0$ for every $t$. Let $m_t = \int X_t^2 \, d\mu$. Assume
$2ah \le 1$. Then:

1. for every $t \ge 0$, $t m_t \ge a^2 \sigma^2 \sum_{k=0}^{t-1} \frac{1}{k+1}$, an empty sum for
   $t = 0$; for $a = 0$ or $\sigma = 0$ this says only $t m_t \ge 0$;
2. if $a \ne 0$ and $\sigma \ne 0$, then $t m_t \to \infty$ as $t \to \infty$.

Source: in substance, for independent noises, that $t m_t$ is unbounded when $2ah \le 1$ is in K. L.
Chung, *On a stochastic approximation method*, Annals of Mathematical Statistics 25 (1954). Upper
bounds on the mean squared error for steps $C/t$, with three cases according as twice $C$ times the
curvature is above, equal to or below $1$, are, in substance, in F. Bach and E. Moulines,
*Non-asymptotic analysis of stochastic approximation algorithms for machine learning*, Advances in
Neural Information Processing Systems 24 (2011). Derived here: the lower bound for every $t$ and its
proof. -/
theorem second_moment_lower_bound (hX : IsNoisyHarmonicRun μ a h σ X ε) (h2 : 2 * a * h ≤ 1) :
    (∀ t : ℕ, a ^ 2 * σ ^ 2 * ∑ k ∈ range t, 1 / ((k : ℝ) + 1) ≤ t * ∫ ω, X t ω ^ 2 ∂μ) ∧
      (a ≠ 0 → σ ≠ 0 → Tendsto (fun t : ℕ => (t : ℝ) * ∫ ω, X t ω ^ 2 ∂μ) atTop atTop) := by
  have hlow := lower_of_recursion (c := a * h) (by linarith) (m := fun t => ∫ ω, X t ω ^ 2 ∂μ)
    (K := a ^ 2 * σ ^ 2) (fun t => integral_nonneg fun ω => sq_nonneg _)
    (fun t => by rw [second_moment_step hX t])
  refine ⟨hlow, fun ha hσ => ?_⟩
  have hK : 0 < a ^ 2 * σ ^ 2 := by positivity
  exact tendsto_atTop_mono hlow (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hK)

/-- **With steps $a/(t+1)$ on $\frac h2 x^2$, orthogonal noises of second moment $\sigma^2$ and
$a = 1/h$, the second moment is exactly $m_t = \sigma^2 / (h^2 t)$ for every $t \ge 1$.** Let $\mu$
be a measure on $\Omega$, let $a$, $h$ and $\sigma$ be real numbers, and let $X_t$ and
$\varepsilon_t$, $t = 0, 1, \dots$, be real functions on $\Omega$ with
$X_{t+1} = X_t - \frac{a}{t+1} (h X_t + \varepsilon_t)$: steps of size $a/(t+1)$ along the gradient
of $\frac h2 x^2$ observed with the noise $\varepsilon_t$. Assume that $X_0$ and every
$\varepsilon_t$ are square integrable, that $\int \varepsilon_s \varepsilon_t \, d\mu = 0$ for
$s \ne t$, and that $\int \varepsilon_t^2 \, d\mu = \sigma^2$ and
$\int X_0 \varepsilon_t \, d\mu = 0$ for every $t$. Let $m_t = \int X_t^2 \, d\mu$. Assume $ah = 1$,
so $h \ne 0$ and $a = 1/h$. Then $m_t = \sigma^2 / (h^2 t)$ for every $t \ge 1$.

Source: derived here. -/
theorem second_moment_best_step (hX : IsNoisyHarmonicRun μ a h σ X ε) (hah : a * h = 1) :
    ∀ t : ℕ, 1 ≤ t → ∫ ω, X t ω ^ 2 ∂μ = σ ^ 2 / (h ^ 2 * t) := by
  intro t ht
  have hh : h ≠ 0 := by rintro rfl; simp at hah
  have hex := exact_of_recursion (m := fun t => ∫ ω, X t ω ^ 2 ∂μ) (K := a ^ 2 * σ ^ 2)
    (fun t => by rw [second_moment_step hX t, hah]) t
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have ha : a = 1 / h := by field_simp; linarith
  rw [ha] at hex
  field_simp at hex ⊢
  nlinarith [hex]

end Cslib.MachineLearning.StochasticApproximation.HarmonicStepConstant
