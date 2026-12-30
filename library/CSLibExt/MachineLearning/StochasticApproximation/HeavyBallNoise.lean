/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The heavy ball method on a quadratic with orthogonal noises of one second moment

How does momentum change the noise that the stochastic gradient method leaves? Take the simplest
problem: the gradient $h x$ of $\frac h2 x^2$ is observed with orthogonal noises of the same second
moment $\sigma^2$, and the heavy ball method takes the step $\eta$ and the momentum $\beta$. The
second moment $m_t$ of the iterate $X_t$ satisfies an exact recursion, and for $|\beta| < 1$ and
$0 < \eta h < 2(1 + \beta)$ it converges to
$(1 + \beta)\eta\sigma^2 / ((1 - \beta)h(2(1 + \beta) - \eta h))$. At a fixed effective step
$\gamma = \eta/(1 - \beta) > 0$, with $h > 0$ and $\sigma \ne 0$, this limit decreases strictly with
$\beta$ on the interval $((\gamma h - 2)/(\gamma h + 2), 1)$ of the momenta that it allows, which is
never empty, also when $\gamma h \ge 2$.

Throughout, $\mu$ is a measure on $\Omega$, $\eta$, $\beta$, $h$ and $\sigma$ are real numbers, and
the iterates $X_t$ and the noises $\varepsilon_t$ are real functions on $\Omega$ with
$X_{t+2} = X_{t+1} - \eta(h X_{t+1} + \varepsilon_t) + \beta(X_{t+1} - X_t)$, with $X_0$, $X_1$
and every $\varepsilon_t$ square integrable, $\int \varepsilon_s \varepsilon_t \, d\mu = 0$ for
$s \ne t$, $\int \varepsilon_t^2 \, d\mu = \sigma^2$ and
$\int X_0 \varepsilon_t \, d\mu = \int X_1 \varepsilon_t \, d\mu = 0$ for every $t$. Write
$m_t = \int X_t^2 \, d\mu$, $c_t = \int X_{t+1} X_t \, d\mu$ and $\varphi = 1 + \beta - \eta h$.

* `IsNoisyHeavyBallRun`: the iterates and the noises satisfy these conditions.
* `moment_recursion`: for every such run and every $t$,
  $m_{t+2} = \varphi^2 m_{t+1} + \beta^2 m_t - 2\varphi\beta c_t + \eta^2\sigma^2$ and
  $c_{t+1} = \varphi m_{t+1} - \beta c_t$.
* `second_moment_limit`: for every such run with $|\beta| < 1$ and $0 < \eta h < 2(1 + \beta)$,
  $m_t \to (1 + \beta)\eta\sigma^2 / ((1 - \beta)h(2(1 + \beta) - \eta h))$.
* `fixed_effective_step`: for $\gamma > 0$, $h > 0$ and $\sigma \ne 0$, with
  $L(\beta) = (1 + \beta)\gamma\sigma^2 / (h(2(1 + \beta) - \gamma(1 - \beta)h))$ and the interval
  $S = ((\gamma h - 2)/(\gamma h + 2), 1)$: $\beta \in S$ exactly when $-1 < \beta < 1$ and
  $0 < \gamma(1 - \beta)h < 2(1 + \beta)$; every such run with the step $\gamma(1 - \beta)$ and a
  momentum $\beta \in S$ has $m_t \to L(\beta)$; $L$ is strictly decreasing on $S$;
  $L(\beta) \to \gamma\sigma^2/(2h)$ as $\beta \to 1$ from below; and if $\gamma h < 2$, then
  $0 \in S$ and $L(0) = \gamma\sigma^2/(h(2 - \gamma h))$.
* `small_steps`: for $|\beta| < 1$, $h > 0$ and $\sigma \ne 0$, with $L_\gamma(\beta)$ the value of
  $L(\beta)$ for the effective step $\gamma$: for $0 < \gamma h < 1 + \beta$, every such run with
  the step $\gamma(1 - \beta)$ and the momentum $\beta$ has $m_t \to L_\gamma(\beta)$ and every such
  run with the step $\gamma$ and the momentum $0$ has $m_t \to L_\gamma(0)$; as $\gamma \to 0$ from
  above, $L_\gamma(\beta)/L_\gamma(0) \to 1$ and $L_\gamma(\beta) / (\gamma\sigma^2/(2h)) \to 1$.

**Reading.** With $h = \sigma = 1$: the step $1/10$ and the momentum $1/2$ give the limit $3/29$,
and plain steps $1/5$ give $1/9$; the step and the momentum $1/2$, an effective step $1$, give
$3/5$, and plain steps $1$ give $1$; the step $1/100$ and the momentum $9/10$ give $19/379$, and
plain steps $1/10$ give $1/19$. With the effective step $2$, the interval of momenta is $(0, 1)$,
which does not contain $0$, and the momentum $1/2$ gives the limit $3/2$.

## References

* B. T. Polyak, *Some methods of speeding up the convergence of iteration methods*, USSR
  Computational Mathematics and Mathematical Physics 4 (1964).
* G. E. P. Box and G. M. Jenkins, *Time series analysis: forecasting and control*, Holden-Day
  (1970).
* K. Yuan, B. Ying and A. H. Sayed, *On the influence of momentum acceleration on online
  learning*, Journal of Machine Learning Research 17 (2016).
* I. Gitman, H. Lang, P. Zhang and L. Xiao, *Understanding the role of momentum in stochastic
  gradient methods*, Advances in Neural Information Processing Systems 32 (2019).
-/

@[expose] public section

namespace Cslib.MachineLearning.StochasticApproximation.HeavyBallNoise

open Filter Topology MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {η β h σ : ℝ} {X ε : ℕ → Ω → ℝ}

/-- **The heavy ball method on $\frac h2 x^2$ with orthogonal noises of the same second moment.**
For a measure $\mu$ on $\Omega$, real numbers $\eta$ (the step), $\beta$ (the momentum), $h$ and
$\sigma$, iterates $X_t$ and noises $\varepsilon_t$ (real functions on $\Omega$, $t = 0, 1, \dots$),
the predicate says that $X_{t+2} = X_{t+1} - \eta(h X_{t+1} + \varepsilon_t) + \beta(X_{t+1} - X_t)$
at every point, which is a step of the heavy ball method along the gradient $h X_{t+1}$ of
$\frac h2 x^2$ observed with the noise $\varepsilon_t$; that the starts $X_0$ and $X_1$ and every
$\varepsilon_t$ are square integrable; that $\int \varepsilon_s \varepsilon_t \, d\mu = 0$ for
$s \ne t$; and that $\int \varepsilon_t^2 \, d\mu = \sigma^2$ and
$\int X_0 \varepsilon_t \, d\mu = \int X_1 \varepsilon_t \, d\mu = 0$ for every $t$.

Source: the heavy ball method of B. T. Polyak, *Some methods of speeding up the convergence of
iteration methods*, USSR Computational Mathematics and Mathematical Physics 4 (1964), for the
gradient of $\frac h2 x^2$ observed with additive noise; written here as a predicate on the iterates
and the noises. -/
structure IsNoisyHeavyBallRun (μ : Measure Ω) (η β h σ : ℝ) (X ε : ℕ → Ω → ℝ) : Prop where
  /-- One step: the gradient $h x$ of $\frac h2 x^2$ is observed with the noise $\varepsilon_t$,
  the step size is $\eta$ and the momentum is $\beta$. -/
  step : ∀ t ω, X (t + 2) ω = X (t + 1) ω - η * (h * X (t + 1) ω + ε t ω) +
    β * (X (t + 1) ω - X t ω)
  /-- The first start has a finite second moment. -/
  memLp_zero : MemLp (X 0) 2 μ
  /-- The second start has a finite second moment. -/
  memLp_one : MemLp (X 1) 2 μ
  /-- Every noise has a finite second moment. -/
  memLp_noise : ∀ t, MemLp (ε t) 2 μ
  /-- Distinct noises are orthogonal. -/
  orthogonal : ∀ s t, s ≠ t → ∫ ω, ε s ω * ε t ω ∂μ = 0
  /-- Every noise has the second moment $\sigma^2$. -/
  second_moment : ∀ t, ∫ ω, ε t ω ^ 2 ∂μ = σ ^ 2
  /-- The first start is orthogonal to every noise. -/
  zero_orthogonal : ∀ t, ∫ ω, X 0 ω * ε t ω ∂μ = 0
  /-- The second start is orthogonal to every noise. -/
  one_orthogonal : ∀ t, ∫ ω, X 1 ω * ε t ω ∂μ = 0

namespace IsNoisyHeavyBallRun

-- The step as a combination of the two last iterates and the noise.
private lemma step' (hX : IsNoisyHeavyBallRun μ η β h σ X ε) (t : ℕ) (ω : Ω) :
    X (t + 2) ω = (1 + β - η * h) * X (t + 1) ω - β * X t ω - η * ε t ω := by
  rw [hX.step]
  ring

-- Every iterate has a finite second moment.
private lemma memLp_iterate (hX : IsNoisyHeavyBallRun μ η β h σ X ε) (t : ℕ) :
    MemLp (X t) 2 μ := by
  have key : ∀ t, MemLp (X t) 2 μ ∧ MemLp (X (t + 1)) 2 μ := by
    intro t
    induction t with
    | zero => exact ⟨hX.memLp_zero, hX.memLp_one⟩
    | succ t ih =>
      refine ⟨ih.2, ?_⟩
      have e : X (t + 2) = fun ω =>
          (1 + β - η * h) * X (t + 1) ω - β * X t ω - η * ε t ω := funext (hX.step' t)
      rw [e]
      exact ((ih.2.const_mul _).sub (ih.1.const_mul _)).sub ((hX.memLp_noise t).const_mul _)
  exact (key t).1

-- Every iterate is orthogonal to the noises of its step and of the later steps.
private lemma integral_mul_noise (hX : IsNoisyHeavyBallRun μ η β h σ X ε) :
    ∀ t s, t ≤ s + 1 → ∫ ω, X t ω * ε s ω ∂μ = 0 := by
  have key : ∀ t, (∀ s, t ≤ s + 1 → ∫ ω, X t ω * ε s ω ∂μ = 0) ∧
      (∀ s, t + 1 ≤ s + 1 → ∫ ω, X (t + 1) ω * ε s ω ∂μ = 0) := by
    intro t
    induction t with
    | zero => exact ⟨fun s _ => hX.zero_orthogonal s, fun s _ => hX.one_orthogonal s⟩
    | succ t ih =>
      refine ⟨ih.2, fun s hs => ?_⟩
      have e : (fun ω => X (t + 1 + 1) ω * ε s ω) = fun ω =>
          (1 + β - η * h) * (X (t + 1) ω * ε s ω) - β * (X t ω * ε s ω) -
            η * (ε t ω * ε s ω) := by
        funext ω
        rw [hX.step' t]
        ring
      have i1 := ((hX.memLp_iterate (t + 1)).integrable_mul (hX.memLp_noise s)).const_mul
        (1 + β - η * h)
      have i2 := ((hX.memLp_iterate t).integrable_mul (hX.memLp_noise s)).const_mul β
      have i3 := ((hX.memLp_noise t).integrable_mul (hX.memLp_noise s)).const_mul η
      rw [e, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
        integral_const_mul, ih.2 s (by omega), ih.1 s (by omega), hX.orthogonal t s (by omega)]
      · ring
      all_goals first | exact i1 | exact i2 | exact i3 | exact i1.sub i2
  exact fun t s hts => (key t).1 s hts

end IsNoisyHeavyBallRun

/-- **For the heavy ball method on $\frac h2 x^2$ with orthogonal noises of second moment $\sigma^2$
and two square-integrable starts orthogonal to every noise, the second moments $m_t$ and the
products $c_t = \int X_{t+1} X_t \, d\mu$ satisfy
$m_{t+2} = \varphi^2 m_{t+1} + \beta^2 m_t - 2\varphi\beta c_t + \eta^2\sigma^2$ and
$c_{t+1} = \varphi m_{t+1} - \beta c_t$, with $\varphi = 1 + \beta - \eta h$.** Let $\mu$ be a
measure on $\Omega$, let $\eta$, $\beta$, $h$ and $\sigma$ be real numbers, and let $X_t$ and
$\varepsilon_t$, $t = 0, 1, \dots$, be real functions on $\Omega$ with
$X_{t+2} = X_{t+1} - \eta(h X_{t+1} + \varepsilon_t) + \beta(X_{t+1} - X_t)$: steps of the heavy
ball method along the gradient of $\frac h2 x^2$ observed with the noise $\varepsilon_t$. Assume
that $X_0$, $X_1$ and every $\varepsilon_t$ are square integrable, that
$\int \varepsilon_s \varepsilon_t \, d\mu = 0$ for $s \ne t$, and that
$\int \varepsilon_t^2 \, d\mu = \sigma^2$ and
$\int X_0 \varepsilon_t \, d\mu = \int X_1 \varepsilon_t \, d\mu = 0$ for every $t$. Let
$m_t = \int X_t^2 \, d\mu$, $c_t = \int X_{t+1} X_t \, d\mu$ and $\varphi = 1 + \beta - \eta h$.
Then for every $t$:

1. $m_{t+2} = \varphi^2 m_{t+1} + \beta^2 m_t - 2\varphi\beta c_t + \eta^2\sigma^2$;
2. $c_{t+1} = \varphi m_{t+1} - \beta c_t$.

Source: derived here, for the heavy ball method of B. T. Polyak, *Some methods of speeding up the
convergence of iteration methods*, USSR Computational Mathematics and Mathematical Physics 4 (1964).
-/
theorem moment_recursion (hX : IsNoisyHeavyBallRun μ η β h σ X ε) (t : ℕ) :
    let φ := 1 + β - η * h
    ∫ ω, X (t + 2) ω ^ 2 ∂μ = φ ^ 2 * ∫ ω, X (t + 1) ω ^ 2 ∂μ + β ^ 2 * ∫ ω, X t ω ^ 2 ∂μ -
        2 * φ * β * ∫ ω, X (t + 1) ω * X t ω ∂μ + η ^ 2 * σ ^ 2 ∧
      ∫ ω, X (t + 2) ω * X (t + 1) ω ∂μ =
        φ * ∫ ω, X (t + 1) ω ^ 2 ∂μ - β * ∫ ω, X (t + 1) ω * X t ω ∂μ := by
  intro φ
  have ha := hX.memLp_iterate (t + 1)
  have hb := hX.memLp_iterate t
  have he := hX.memLp_noise t
  have hae := hX.integral_mul_noise (t + 1) t le_rfl
  have hbe := hX.integral_mul_noise t t (by omega)
  constructor
  · have e : (fun ω => X (t + 2) ω ^ 2) = fun ω =>
        φ ^ 2 * X (t + 1) ω ^ 2 + β ^ 2 * X t ω ^ 2 - 2 * φ * β * (X (t + 1) ω * X t ω) -
          2 * φ * η * (X (t + 1) ω * ε t ω) + 2 * β * η * (X t ω * ε t ω) +
          η ^ 2 * ε t ω ^ 2 := by
      funext ω
      rw [hX.step' t]
      ring
    have i1 := ha.integrable_sq.const_mul (φ ^ 2)
    have i2 := hb.integrable_sq.const_mul (β ^ 2)
    have i3 := (ha.integrable_mul hb).const_mul (2 * φ * β)
    have i4 := (ha.integrable_mul he).const_mul (2 * φ * η)
    have i5 := (hb.integrable_mul he).const_mul (2 * β * η)
    have i6 := he.integrable_sq.const_mul (η ^ 2)
    rw [e, integral_add, integral_add, integral_sub, integral_sub, integral_add]
    · simp only [integral_const_mul, hae, hbe, hX.second_moment t]
      ring
    all_goals first
      | exact i1 | exact i2 | exact i3 | exact i4 | exact i5 | exact i6
      | exact i1.add i2 | exact (i1.add i2).sub i3 | exact ((i1.add i2).sub i3).sub i4
      | exact (((i1.add i2).sub i3).sub i4).add i5
  · have e : (fun ω => X (t + 2) ω * X (t + 1) ω) = fun ω =>
        φ * X (t + 1) ω ^ 2 - β * (X (t + 1) ω * X t ω) - η * (X (t + 1) ω * ε t ω) := by
      funext ω
      rw [hX.step' t]
      ring
    have i1 := ha.integrable_sq.const_mul φ
    have i3 := (ha.integrable_mul hb).const_mul β
    have i4 := (ha.integrable_mul he).const_mul η
    rw [e, integral_sub, integral_sub]
    · simp only [integral_const_mul, hae]
      ring
    all_goals first | exact i1 | exact i3 | exact i4 | exact i1.sub i3

/-! ### The recursion without noise -/

-- Solutions of `y (t + 2) = φ y (t + 1) - β y t` tend to `0` when `|β| < 1` and `|φ| < 1 + β`.
private lemma tendsto_zero_of_recursion {φ β : ℝ} (hβ : |β| < 1) (hφ : |φ| < 1 + β)
    {y : ℕ → ℝ} (hy : ∀ t, y (t + 2) = φ * y (t + 1) - β * y t) : Tendsto y atTop (𝓝 0) := by
  obtain ⟨hβa, hβb⟩ := abs_lt.1 hβ
  obtain ⟨hφa, hφb⟩ := abs_lt.1 hφ
  rcases lt_or_ge (φ ^ 2) (4 * β) with hc | hr
  · -- Complex roots: `y (t + 1)² - φ y (t + 1) y t + β y t²` is multiplied by `β` at each step.
    have hβ0 : 0 < β := by nlinarith [sq_nonneg φ]
    have hk : 0 < β - φ ^ 2 / 4 := by linarith
    have hVp : ∀ t, y (t + 1) ^ 2 - φ * y (t + 1) * y t + β * y t ^ 2 =
        β ^ t * (y 1 ^ 2 - φ * y 1 * y 0 + β * y 0 ^ 2) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show t + 1 + 1 = t + 2 from rfl, hy t]
        linear_combination β * ih
    have hsq : Tendsto (fun t => y t ^ 2) atTop (𝓝 0) := by
      have hlim : Tendsto (fun t => β ^ t * (y 1 ^ 2 - φ * y 1 * y 0 + β * y 0 ^ 2) /
          (β - φ ^ 2 / 4)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβb).mul_const
          (y 1 ^ 2 - φ * y 1 * y 0 + β * y 0 ^ 2)).div_const (β - φ ^ 2 / 4)
        simpa using this
      refine squeeze_zero (fun t => sq_nonneg _) (fun t => ?_) hlim
      rw [le_div_iff₀ hk, ← hVp]
      nlinarith [sq_nonneg (y (t + 1) - φ * y t / 2)]
    have h1 := hsq.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h1
    exact (tendsto_zero_iff_abs_tendsto_zero y).2 h1
  · -- Real roots `l₁ ≥ l₂` in `(-1, 1)`.
    obtain ⟨s, hs0, hss⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = φ ^ 2 - 4 * β :=
      ⟨√(φ ^ 2 - 4 * β), Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
    have hsa : s < 2 - φ := by nlinarith
    have hsb : s < 2 + φ := by nlinarith
    have hφ2 : -2 < φ := by linarith
    have hφ3 : φ < 2 := by linarith
    have hl1 : |(φ + s) / 2| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hl2 : |(φ - s) / 2| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hsum : (φ + s) / 2 + (φ - s) / 2 = φ := by ring
    have hprod : (φ + s) / 2 * ((φ - s) / 2) = β := by linear_combination -hss / 4
    -- The two first-order combinations are geometric.
    have hz : ∀ l l' : ℝ, l + l' = φ → l * l' = β →
        ∀ t, y (t + 1) - l' * y t = l ^ t * (y 1 - l' * y 0) := by
      intro l l' hs hp t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show t + 1 + 1 = t + 2 from rfl, hy t, pow_succ]
        linear_combination l * ih - y (t + 1) * hs + y t * hp
    have hz1 := hz _ _ hsum hprod
    have hz2 := hz ((φ - s) / 2) ((φ + s) / 2) (by ring) (by linear_combination -hss / 4)
    rcases hs0.lt_or_eq with hpos | hzero
    · -- Distinct roots: `y t` is a combination of the two geometric sequences.
      have e : ∀ t, y t = (((φ + s) / 2) ^ t * (y 1 - (φ - s) / 2 * y 0) -
          ((φ - s) / 2) ^ t * (y 1 - (φ + s) / 2 * y 0)) / s := by
        intro t
        rw [← hz1 t, ← hz2 t]
        field_simp
        ring
      have hl := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hl1).mul_const
        (y 1 - (φ - s) / 2 * y 0)).sub ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hl2).mul_const
        (y 1 - (φ + s) / 2 * y 0)) |>.div_const s
      simp only [zero_mul, sub_self, zero_div] at hl
      exact hl.congr fun t => (e t).symm
    · -- A double root `l = φ / 2`.
      subst hzero
      have hl : |φ / 2| < 1 := by simpa using hl1
      have e : ∀ t, y (t + 1) = (φ / 2) ^ (t + 1) * y 0 + (t + 1) * (φ / 2) ^ t *
          (y 1 - φ / 2 * y 0) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          have h1 := hz1 (t + 1)
          simp only [add_zero] at h1
          push_cast
          rw [pow_succ, pow_succ]
          linear_combination h1 + (φ / 2) * ih
      have hg := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hl).comp (tendsto_add_atTop_nat 1)
      have ht := (tendsto_self_mul_const_pow_of_abs_lt_one hl).add
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hl)
      have hlim := (hg.mul_const (y 0)).add (ht.mul_const (y 1 - φ / 2 * y 0))
      simp only [zero_mul, add_zero] at hlim
      refine (tendsto_add_atTop_iff_nat 1).1 (hlim.congr fun t => ?_)
      rw [e t]
      simp only [Function.comp]
      ring

-- Solutions of `y (t + 2) = φ y (t + 1) - β y t` with given first values.
private def sol (φ β a b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | t + 2 => φ * sol φ β a b (t + 1) - β * sol φ β a b t

private lemma sol_succ_succ (φ β a b : ℝ) (t : ℕ) :
    sol φ β a b (t + 2) = φ * sol φ β a b (t + 1) - β * sol φ β a b t := rfl

-- The deviations of the moments from a fixed point are quadratic forms in two solutions.
private lemma deviation_eq {φ β : ℝ} {d1 d0 e : ℕ → ℝ} (h0 : ∀ t, d0 (t + 1) = d1 t)
    (h1 : ∀ t, d1 (t + 1) = φ ^ 2 * d1 t + β ^ 2 * d0 t - 2 * φ * β * e t)
    (h2 : ∀ t, e (t + 1) = φ * d1 t - β * e t) (t : ℕ) :
    d1 t = d1 0 * sol φ β 0 1 (t + 1) ^ 2 +
        2 * e 0 * sol φ β 0 1 (t + 1) * sol φ β 1 0 (t + 1) + d0 0 * sol φ β 1 0 (t + 1) ^ 2 ∧
      d0 t = d1 0 * sol φ β 0 1 t ^ 2 + 2 * e 0 * sol φ β 0 1 t * sol φ β 1 0 t +
        d0 0 * sol φ β 1 0 t ^ 2 ∧
      e t = d1 0 * sol φ β 0 1 (t + 1) * sol φ β 0 1 t +
        e 0 * (sol φ β 0 1 (t + 1) * sol φ β 1 0 t + sol φ β 1 0 (t + 1) * sol φ β 0 1 t) +
        d0 0 * sol φ β 1 0 (t + 1) * sol φ β 1 0 t := by
  induction t with
  | zero => simp [sol]
  | succ t ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, i1, i2, i3, show t + 1 + 1 = t + 2 from rfl, sol_succ_succ, sol_succ_succ]
      ring
    · rw [h0, i1]
    · rw [h2, i1, i3, show t + 1 + 1 = t + 2 from rfl, sol_succ_succ, sol_succ_succ]
      ring

/-! ### The limit of the second moments -/

/-- **For the heavy ball method on $\frac h2 x^2$ with orthogonal noises of second moment
$\sigma^2$, $|\beta| < 1$ and $0 < \eta h < 2(1 + \beta)$, the second moment tends to
$(1 + \beta)\eta\sigma^2 / ((1 - \beta)h(2(1 + \beta) - \eta h))$.** Let $\mu$ be a measure on
$\Omega$, let $\eta$, $\beta$, $h$ and $\sigma$ be real numbers, and let $X_t$ and $\varepsilon_t$,
$t = 0, 1, \dots$, be real functions on $\Omega$ with
$X_{t+2} = X_{t+1} - \eta(h X_{t+1} + \varepsilon_t) + \beta(X_{t+1} - X_t)$: steps of the heavy
ball method along the gradient of $\frac h2 x^2$ observed with the noise $\varepsilon_t$. Assume
that $X_0$, $X_1$ and every $\varepsilon_t$ are square integrable, that
$\int \varepsilon_s \varepsilon_t \, d\mu = 0$ for $s \ne t$, and that
$\int \varepsilon_t^2 \, d\mu = \sigma^2$ and
$\int X_0 \varepsilon_t \, d\mu = \int X_1 \varepsilon_t \, d\mu = 0$ for every $t$. Assume
$|\beta| < 1$ and $0 < \eta h < 2(1 + \beta)$. Then, as $t \to \infty$,
$$\int X_t^2 \, d\mu \to \frac{(1 + \beta)\eta\sigma^2}{(1 - \beta)h(2(1 + \beta) - \eta h)}.$$

Source: in substance, the limit agrees with the stationary variance formula for a centered
autoregression of order two with coefficients $1+\beta-\eta h$ and $-\beta$ and innovation variance
$\eta^2\sigma^2$, as in G. E. P. Box and G. M. Jenkins, *Time series analysis: forecasting and
control*, Holden-Day (1970). The convergence under the stated assumptions on the starts and noises
is derived here. -/
theorem second_moment_limit (hX : IsNoisyHeavyBallRun μ η β h σ X ε) (hβ : |β| < 1)
    (h0 : 0 < η * h) (h2 : η * h < 2 * (1 + β)) :
    Tendsto (fun t => ∫ ω, X t ω ^ 2 ∂μ) atTop
      (𝓝 ((1 + β) * η * σ ^ 2 / ((1 - β) * h * (2 * (1 + β) - η * h)))) := by
  obtain ⟨hβa, hβb⟩ := abs_lt.1 hβ
  have hη : η ≠ 0 := by rintro rfl; simp at h0
  have hh : h ≠ 0 := by rintro rfl; simp at h0
  have hD : 2 * (1 + β) - η * h ≠ 0 := by linarith
  have hb1 : 1 - β ≠ 0 := by linarith
  have hb2 : 1 + β ≠ 0 := by linarith
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = 1 + β - η * h := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (1 + β) * η * σ ^ 2 / ((1 - β) * h * (2 * (1 + β) - η * h)) :=
    ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨cs, hcs⟩ : ∃ cs, cs * (1 + β) = φ * M := ⟨φ * M / (1 + β), div_mul_cancel₀ _ hb2⟩
  have hMD : M * ((1 - β) * h * (2 * (1 + β) - η * h)) = (1 + β) * η * σ ^ 2 := by
    rw [hM]
    exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hb1 hh) hD)
  have hfix1 : M = φ ^ 2 * M + β ^ 2 * M - 2 * φ * β * cs + η ^ 2 * σ ^ 2 := by
    refine mul_left_cancel₀ hb2 ?_
    subst hφ
    linear_combination η * hMD + 2 * (1 + β - η * h) * β * hcs
  have hfix2 : cs = φ * M - β * cs := by linear_combination hcs
  have hrec := fun t => (moment_recursion hX t).1
  have hcrec := fun t => (moment_recursion hX t).2
  simp only [← hφ] at hrec hcrec
  have hdev := deviation_eq (φ := φ) (β := β) (d1 := fun t => ∫ ω, X (t + 1) ω ^ 2 ∂μ - M)
    (d0 := fun t => ∫ ω, X t ω ^ 2 ∂μ - M)
    (e := fun t => ∫ ω, X (t + 1) ω * X t ω ∂μ - cs) (fun t => rfl)
    (fun t => by
      rw [show t + 1 + 1 = t + 2 from rfl, hrec t]
      linear_combination -hfix1)
    (fun t => by
      rw [show t + 1 + 1 = t + 2 from rfl, hcrec t]
      linear_combination -hfix2)
  have hφ1 : |φ| < 1 + β := abs_lt.2 ⟨by linarith, by linarith⟩
  have hp := tendsto_zero_of_recursion hβ hφ1 (sol_succ_succ φ β 0 1)
  have hq := tendsto_zero_of_recursion hβ hφ1 (sol_succ_succ φ β 1 0)
  have hlim := ((((hp.pow 2).const_mul (∫ ω, X 1 ω ^ 2 ∂μ - M)).add
    (((hp.const_mul (2 * (∫ ω, X 1 ω * X 0 ω ∂μ - cs))).mul hq))).add
    ((hq.pow 2).const_mul (∫ ω, X 0 ω ^ 2 ∂μ - M))).add_const M
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    zero_add] at hlim
  refine hlim.congr fun t => ?_
  have := (hdev t).2.1
  simp only [zero_add] at this
  linear_combination -this

/-! ### Momentum at a fixed effective step -/

/-- **At a fixed effective step $\gamma = \eta/(1 - \beta) > 0$, the limit of the second moment of
the heavy ball method on $\frac h2 x^2$, $h > 0$, with orthogonal noises of second moment
$\sigma^2 \ne 0$, decreases strictly with the momentum $\beta$ on the interval of the momenta it
allows, and tends to $\gamma\sigma^2/(2h)$ as $\beta \to 1$.** Let $\gamma > 0$, $h > 0$ and
$\sigma \ne 0$ be real numbers, let
$L(\beta) = (1 + \beta)\gamma\sigma^2 / (h(2(1 + \beta) - \gamma(1 - \beta)h))$, and let $S$ be the
interval $((\gamma h - 2)/(\gamma h + 2), 1)$. Then:

1. $\beta \in S$ exactly when $-1 < \beta < 1$ and $0 < \gamma(1 - \beta)h < 2(1 + \beta)$;
2. for every $\beta \in S$, every measure $\mu$ on $\Omega$ and all real functions $X_t$ and
   $\varepsilon_t$ on $\Omega$ with
   $X_{t+2} = X_{t+1} - \gamma(1 - \beta)(h X_{t+1} + \varepsilon_t) + \beta(X_{t+1} - X_t)$, steps
   of the heavy ball method along the gradient of $\frac h2 x^2$ observed with noises
   $\varepsilon_t$, from starts $X_0$ and $X_1$, where $X_0$, $X_1$ and every $\varepsilon_t$ are
   square integrable, $\int \varepsilon_s \varepsilon_t \, d\mu = 0$ for $s \ne t$, and
   $\int \varepsilon_t^2 \, d\mu = \sigma^2$ and
   $\int X_0 \varepsilon_t \, d\mu = \int X_1 \varepsilon_t \, d\mu = 0$ for every $t$, the second
   moment $\int X_t^2 \, d\mu$ tends to $L(\beta)$;
3. $L$ is strictly decreasing on $S$;
4. $L(\beta) \to \gamma\sigma^2/(2h)$ as $\beta \to 1$ from below;
5. if $\gamma h < 2$, then $0 \in S$ and $L(0) = \gamma\sigma^2/(h(2 - \gamma h))$.

Source: the stability condition for normalized heavy ball on quadratics with nonnegative momentum is
in substance in I. Gitman, H. Lang, P. Zhang and L. Xiao, *Understanding the role of momentum in
stochastic gradient methods*, Advances in Neural Information Processing Systems 32 (2019). The
formulation on the full signed-momentum interval under the stated orthogonality assumptions is
written here; the strict comparison and endpoint-limit proofs are derived here. -/
theorem fixed_effective_step {γ : ℝ} (hγ : 0 < γ) (hh : 0 < h) (hσ : σ ≠ 0) :
    let L := fun β : ℝ => (1 + β) * γ * σ ^ 2 / (h * (2 * (1 + β) - γ * (1 - β) * h))
    let S := Set.Ioo ((γ * h - 2) / (γ * h + 2)) 1
    (∀ β, β ∈ S ↔ -1 < β ∧ β < 1 ∧ 0 < γ * (1 - β) * h ∧ γ * (1 - β) * h < 2 * (1 + β)) ∧
      (∀ β ∈ S, ∀ X ε : ℕ → Ω → ℝ, IsNoisyHeavyBallRun μ (γ * (1 - β)) β h σ X ε →
        Tendsto (fun t => ∫ ω, X t ω ^ 2 ∂μ) atTop (𝓝 (L β))) ∧
      StrictAntiOn L S ∧
      Tendsto L (𝓝[<] 1) (𝓝 (γ * σ ^ 2 / (2 * h))) ∧
      (γ * h < 2 → (0 : ℝ) ∈ S ∧ L 0 = γ * σ ^ 2 / (h * (2 - γ * h))) := by
  intro L S
  have hgh : 0 < γ * h := mul_pos hγ hh
  have hmem : ∀ β, β ∈ S ↔
      -1 < β ∧ β < 1 ∧ 0 < γ * (1 - β) * h ∧ γ * (1 - β) * h < 2 * (1 + β) := by
    intro β
    simp only [S, Set.mem_Ioo, div_lt_iff₀ (show 0 < γ * h + 2 by linarith)]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : 0 < γ * (1 - β) * h := by
        have : 0 < 1 - β := by linarith
        positivity
      refine ⟨by nlinarith, h2, h3, by nlinarith⟩
    · rintro ⟨_, h2, _, h4⟩
      exact ⟨by nlinarith, h2⟩
  -- The denominator is positive on `S`.
  have hD : ∀ β ∈ S, 0 < 2 * (1 + β) - γ * (1 - β) * h := fun β hb => by
    have := (hmem β).1 hb
    linarith [this.2.2.2]
  refine ⟨hmem, fun β hb X ε hX => ?_, fun a ha b hb hab => ?_, ?_, fun h2 => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := (hmem β).1 hb
    have hlim := second_moment_limit hX (abs_lt.2 ⟨h1, h2⟩) (by linarith) h4
    convert hlim using 2
    have hb1 : 1 - β ≠ 0 := by linarith
    have hD' := (hD β hb).ne'
    simp only [L]
    field_simp
  · have hDa := hD a ha
    have hDb := hD b hb
    have hσ2 : 0 < σ ^ 2 := by positivity
    simp only [L]
    rw [div_lt_div_iff₀ (mul_pos hh hDb) (mul_pos hh hDa)]
    have hpos : 0 < γ * σ ^ 2 * h * (2 * γ * h * (b - a)) := by
      have : 0 < b - a := by linarith
      positivity
    have expand : (1 + a) * γ * σ ^ 2 * (h * (2 * (1 + b) - γ * (1 - b) * h)) -
        (1 + b) * γ * σ ^ 2 * (h * (2 * (1 + a) - γ * (1 - a) * h)) =
        γ * σ ^ 2 * h * (2 * γ * h * (b - a)) := by ring
    linarith
  · have hc : ContinuousAt L 1 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      norm_num
      exact hh.ne'
    have h1 : L 1 = γ * σ ^ 2 / (2 * h) := by
      simp only [L]
      field_simp
      ring
    rw [← h1]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · refine ⟨(hmem 0).2 ⟨by norm_num, by norm_num, by simpa using hgh, by linarith⟩, ?_⟩
    simp only [L]
    ring_nf

/-- **For small effective steps $\gamma$, the heavy ball method on $\frac h2 x^2$, $h > 0$, with
orthogonal noises of second moment $\sigma^2 \ne 0$ and the momentum $\beta$, $|\beta| < 1$, leaves
the same second moment as plain steps $\gamma$, to first order: the ratio of the two limits tends to
$1$, and both are equivalent to $\gamma\sigma^2/(2h)$.** Let $\beta$, $h$ and $\sigma$ be real
numbers with $|\beta| < 1$, $h > 0$ and $\sigma \ne 0$, and for $\gamma > 0$ let
$L_\gamma(\beta) = (1 + \beta)\gamma\sigma^2 / (h(2(1 + \beta) - \gamma(1 - \beta)h))$, so that
$L_\gamma(0) = \gamma\sigma^2/(h(2 - \gamma h))$. Then:

1. for every $\gamma$ with $0 < \gamma h < 1 + \beta$, every measure $\mu$ on $\Omega$ and all real
   functions $X_t$ and $\varepsilon_t$ on $\Omega$ with
   $X_{t+2} = X_{t+1} - \gamma(1 - \beta)(h X_{t+1} + \varepsilon_t) + \beta(X_{t+1} - X_t)$, steps
   of the heavy ball method along the gradient of $\frac h2 x^2$ observed with noises
   $\varepsilon_t$, from starts $X_0$ and $X_1$, where $X_0$, $X_1$ and every $\varepsilon_t$ are
   square integrable, $\int \varepsilon_s \varepsilon_t \, d\mu = 0$ for $s \ne t$, and
   $\int \varepsilon_t^2 \, d\mu = \sigma^2$ and
   $\int X_0 \varepsilon_t \, d\mu = \int X_1 \varepsilon_t \, d\mu = 0$ for every $t$, the second
   moment $\int X_t^2 \, d\mu$ tends to $L_\gamma(\beta)$; and with the step $\gamma$ and the
   momentum $0$ in place of $\gamma(1 - \beta)$ and $\beta$, it tends to $L_\gamma(0)$;
2. $L_\gamma(\beta) / L_\gamma(0) \to 1$ as $\gamma \to 0$ from above;
3. $L_\gamma(\beta) / (\gamma\sigma^2/(2h)) \to 1$ as $\gamma \to 0$ from above.

Source: in substance, that for small steps the heavy ball method with the step $\eta$ and the
momentum $\beta$ performs in mean square like plain steps $\eta/(1 - \beta)$ is in K. Yuan, B. Ying
and A. H. Sayed, *On the influence of momentum acceleration on online learning*, Journal of Machine
Learning Research 17 (2016); the limits here are derived here. -/
theorem small_steps (hβ : |β| < 1) (hh : 0 < h) (hσ : σ ≠ 0) :
    (∀ γ : ℝ, 0 < γ → γ * h < 1 + β →
      (∀ X ε : ℕ → Ω → ℝ, IsNoisyHeavyBallRun μ (γ * (1 - β)) β h σ X ε →
        Tendsto (fun t => ∫ ω, X t ω ^ 2 ∂μ) atTop
          (𝓝 ((1 + β) * γ * σ ^ 2 / (h * (2 * (1 + β) - γ * (1 - β) * h))))) ∧
      (∀ X ε : ℕ → Ω → ℝ, IsNoisyHeavyBallRun μ γ 0 h σ X ε →
        Tendsto (fun t => ∫ ω, X t ω ^ 2 ∂μ) atTop (𝓝 (γ * σ ^ 2 / (h * (2 - γ * h)))))) ∧
    Tendsto (fun γ => (1 + β) * γ * σ ^ 2 / (h * (2 * (1 + β) - γ * (1 - β) * h)) /
        (γ * σ ^ 2 / (h * (2 - γ * h)))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun γ => (1 + β) * γ * σ ^ 2 / (h * (2 * (1 + β) - γ * (1 - β) * h)) /
        (γ * σ ^ 2 / (2 * h))) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨hβa, hβb⟩ := abs_lt.1 hβ
  have hb1 : 0 < 1 - β := by linarith
  have hb2 : 0 < 1 + β := by linarith
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hsmall : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < γ ∧ γ * h < 1 + β ∧ γ * h < 1 := by
    have hpos : 0 < min ((1 + β) / h) (1 / h) := lt_min (by positivity) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hpos] with γ hγ
    obtain ⟨h1, h2⟩ := hγ
    have h3 := (lt_min_iff.1 h2).1
    have h4 := (lt_min_iff.1 h2).2
    rw [lt_div_iff₀ hh] at h3 h4
    exact ⟨h1, h3, h4⟩
  -- Positivity of the denominators for small steps.
  have hden : ∀ γ : ℝ, 0 < γ → γ * h < 1 + β → 0 < 2 * (1 + β) - γ * (1 - β) * h := by
    intro γ h1 h2
    have : γ * (1 - β) * h < 2 * (1 + β) := by nlinarith [mul_pos h1 hh]
    linarith
  refine ⟨fun γ h1 h2 => ⟨fun X ε hX => ?_, fun X ε hX => ?_⟩, ?_, ?_⟩
  · have hd := hden γ h1 h2
    have hlim := second_moment_limit hX hβ (by have := mul_pos h1 hh; nlinarith) (by linarith)
    convert hlim using 2
    have hb1' := hb1.ne'
    field_simp
  · have hlim := second_moment_limit hX (by norm_num) (mul_pos h1 hh) (by linarith)
    convert hlim using 2
    ring_nf
  · have hc : ContinuousAt (fun γ : ℝ => (1 + β) * (2 - γ * h) /
        (2 * (1 + β) - γ * (1 - β) * h)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp only [zero_mul, sub_zero]
      positivity
    have hlim : Tendsto (fun γ : ℝ => (1 + β) * (2 - γ * h) /
        (2 * (1 + β) - γ * (1 - β) * h)) (𝓝[>] 0) (𝓝 1) := by
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      convert this using 2
      field_simp
      ring
    refine hlim.congr' ?_
    filter_upwards [hsmall] with γ ⟨h1, h2, h3⟩
    have hd1 := hden γ h1 h2
    have hd2 : 0 < 2 - γ * h := by linarith
    rw [div_div_div_eq, eq_div_iff (mul_pos (mul_pos hh hd1) (by positivity)).ne',
      div_mul_eq_mul_div, div_eq_iff hd1.ne']
    ring
  · have hc : ContinuousAt (fun γ : ℝ => 2 * (1 + β) / (2 * (1 + β) - γ * (1 - β) * h)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp only [zero_mul, sub_zero]
      positivity
    have hlim : Tendsto (fun γ : ℝ => 2 * (1 + β) / (2 * (1 + β) - γ * (1 - β) * h))
        (𝓝[>] 0) (𝓝 1) := by
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      convert this using 2
      field_simp
      ring
    refine hlim.congr' ?_
    filter_upwards [hsmall] with γ ⟨h1, h2, h3⟩
    have hd1 := hden γ h1 h2
    rw [div_div_div_eq, eq_div_iff (mul_pos (mul_pos hh hd1) (by positivity)).ne',
      div_mul_eq_mul_div, div_eq_iff hd1.ne']
    ring

end Cslib.MachineLearning.StochasticApproximation.HeavyBallNoise
