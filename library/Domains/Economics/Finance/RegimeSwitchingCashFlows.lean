/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import MathlibExt.Analysis.ODE.ExponentialGrowth
import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.OrnsteinUhlenbeck

/-!
# Firm cash flows driven by an idiosyncratic diffusion and a two-state aggregate shock

In the capital-structure model of Hackbarth, Miao and Morellec, an infinitely lived firm earns the
operating profit $x_t y_t$. The idiosyncratic shock $x_t$ is a geometric Brownian motion with
drift $\mu$ and volatility $\sigma$; the aggregate shock $y_t$ takes the value $y_L$ or $y_H$ and
switches between the two regimes as a continuous-time Markov chain that leaves regime $i$ at rate
$\lambda_i$, independently of $x$. Profit is taxed at rate $\tau$, and the abandonment value
$A_i(x)$ is the expected value, discounted at the riskless rate $r$, of the after-tax operating
profit when the shocks start at $x$ and in regime $i$. In default the firm is liquidated for
$\alpha_i A_i(x)$. The firm's debt has principal $p$ and coupon $c$, and is retired at rate $m$
and replaced by identical debt.

The regimes are `0` (the low regime $L$) and `1` (the high regime $H$). The shocks live on a
measurable space `Ω` with a measure `P`: a real process `W` and a step sequence `ξ` that drives
the chain through `ProbabilityTheory.ctmcPath`; `IsShocks` says that `W` is a Brownian motion,
that `ξ` has the law `ProbabilityTheory.ctmcInputMeasure` of the steps of the two-state chain,
and that the two are independent.

## Main definitions

* `Model`: the riskless rate, the drift and volatility of the idiosyncratic shock, the tax rate,
  and the values, exit rates and recovery rates of the two regimes.
* `regimeGenerator`: the generator of the aggregate shock.
* `IsShocks`: a Brownian motion and independent steps of the two-state chain.
* `Model.idiosyncraticShock`, `Model.aggregateShock`, `Model.operatingProfit`: $x_t$, $y_t$ and
  $x_t y_t$.
* `Model.abandonmentValue`, `Model.liquidationValue`: $A_i(x)$ and $\alpha_i A_i(x)$.
* `exitTime`: the time at which the chain started in a regime first jumps.
* `Debt`, `Debt.outstandingFraction`, `Debt.retirementDensity`: the debt structure
  $(c, m, p)$ and the values $e^{-mt}$ and $m e^{-mt}$, which for $t \ge 0$ are the fraction of
  an issue still outstanding at time $t$ (for $m \ge 0$) and the density at $t$ of the time at
  which a unit of debt is retired (for $m > 0$).

## Main results

* `IsShocks.measureReal_lt_exitTime`: $P(\ell_i > t) = e^{-\lambda_i t}$ for $t \ge 0$.
* `Model.indepFun_idiosyncraticShock_aggregateShock`: the two shocks are independent.
* `Model.integrable_discountedProfit`: for shocks of the model with
  $(t, \omega) \mapsto W_t(\omega)$ jointly measurable and for $\mu < r$, the discounted after-tax
  profit is integrable on $(0, \infty) \times \Omega$, so the abandonment value is a finite
  expectation.
* `Debt.eq_outstandingFraction`, `Debt.hasDerivAt_outstandingFraction`,
  `Debt.integral_mul_retirementDensity`: the fraction still outstanding of an issue retired at
  rate $m$ is $e^{-mt}$, the retirement density is its rate of decrease, and for $m > 0$ the
  average maturity is $1/m$.
* `Debt.principal_mul_outstandingFraction_add_integral`: replacing retired debt keeps the
  principal at $p$.
* `exists_isShocks`: the shocks exist, with measurable coordinates and continuous paths.

Further API: `Model.integral_idiosyncraticShock` ($E[x_t] = x e^{\mu t}$),
`Model.hasLaw_log_idiosyncraticShock` ($\log(x_t / x)$ is Gaussian with mean
$(\mu - \sigma^2/2) t$ and variance $\sigma^2 t$), `Model.ae_idiosyncraticShock_zero` and
`Model.ae_aggregateShock_zero` (the shocks start at $x$ and $y_i$ almost surely),
`Model.abandonmentValue_mul`, `Model.abandonmentValue_nonneg` and
`Debt.retirementDensity_eq_exponentialPDFReal` (for $t \ge 0$ the retirement density equals
Mathlib's `exponentialPDFReal` with rate $m$, the exponential density when $m > 0$).

## Implementation notes

* The source writes the idiosyncratic shock as the solution of
  $dx_t = \mu x_t\,dt + \sigma x_t\,dW_t$. Here it is the closed form
  $x_t = x \exp((\mu - \sigma^2/2) t + \sigma W_t)$; that this process solves the Itô equation is
  Itô's formula for a function with unbounded derivatives, which is not proved here. The results
  above check that it has the law of the geometric Brownian motion: it starts at $x$, its mean is
  $x e^{\mu t}$, and $\log(x_t / x)$ is Gaussian with mean $(\mu - \sigma^2/2) t$ and variance
  $\sigma^2 t$.
* The source defines $A_i(x)$ as a conditional expectation given $x_0 = x$ and $y_0 = y_i$. Here
  the idiosyncratic shock is started at $x$ and the chain in regime $i$, driven by the same `W` and
  `ξ` for every starting point, and $A_i(x)$ is the expectation for these starting points.
* The independence of the two shocks is assumed as the independence of the Brownian path `W` and
  of the steps `ξ`; the shocks are functions of these, hence independent.
* The source's probability space is complete; completeness changes no integral, and nothing here
  uses it. That both shocks are observed by all agents, and the shareholders' default policy, are
  not formalized: the definitions here do not depend on them.
* Integrals are Bochner integrals, read as `0` for integrands that are not integrable.
* The two results on the outstanding fraction are those of the exponential path of
  `MathlibExt.Analysis.ODE.ExponentialGrowth` (`expGrowthPath_hasDerivAt`,
  `eq_expGrowthPath_of_hasDerivAt`) with initial value $1$ and rate $-m$.

## References

* [D. Hackbarth, J. Miao and E. Morellec, *Capital structure, credit risk, and macroeconomic
  conditions* (§2.1, §3)][hackbarth2006capital]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Domains.Economics.Finance.RegimeSwitchingCashFlows

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Parameters of the regime-switching cash-flow model.** The model has a riskless rate $r$, a
drift $\mu$ and a volatility $\sigma$ of the idiosyncratic shock, and a tax rate $\tau$ on
operating profit; and for each regime $i$ of the aggregate shock, $i = 0$ (the low regime $L$) or
$i = 1$ (the high regime $H$), the value $y_i$ of the shock, the rate $\lambda_i$ at which the shock
leaves regime $i$, and the recovery rate $\alpha_i$ of the firm's assets in default. All are
arbitrary real numbers.

Source: introduced here, for the model of [D. Hackbarth, J. Miao and E. Morellec, *Capital
structure, credit risk, and macroeconomic conditions* (§2.1, §3)][hackbarth2006capital], which is
stated there for $\mu < r$, $\sigma > 0$, $y_H > y_L > 0$, $\lambda_L, \lambda_H > 0$ and
$\alpha_L, \alpha_H \in (0, 1)$. -/
structure Model where
  /-- The riskless rate $r$. -/
  r : ℝ
  /-- The drift $\mu$ of the idiosyncratic shock. -/
  μ : ℝ
  /-- The volatility $\sigma$ of the idiosyncratic shock. -/
  σ : ℝ
  /-- The tax rate $\tau$ on operating profit. -/
  τ : ℝ
  /-- The value $y_i$ of the aggregate shock in regime $i$: $y_L = y_0$ and $y_H = y_1$. -/
  y : Fin 2 → ℝ
  /-- The rate $\lambda_i$ at which the aggregate shock leaves regime $i$. -/
  rate : Fin 2 → ℝ
  /-- The recovery rate $\alpha_i$ of the firm's assets in default in regime $i$. -/
  α : Fin 2 → ℝ

/-- **Generator of the aggregate shock.** For rates $\lambda_0$ and $\lambda_1$, the matrix on the
regimes $\{0, 1\}$

$$Q = \begin{pmatrix} -\lambda_0 & \lambda_0 \\ \lambda_1 & -\lambda_1 \end{pmatrix}.$$

Source: introduced here, for the two-state Markov chain of [D. Hackbarth, J. Miao and E. Morellec,
*Capital structure, credit risk, and macroeconomic conditions* (§3)][hackbarth2006capital], which
leaves state $i$ at rate $\lambda_i > 0$. -/
def regimeGenerator (rate : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-rate 0, rate 0; rate 1, -rate 1]

-- For nonnegative rates, the generator of the aggregate shock is a rate matrix.
theorem isRateMatrix_regimeGenerator {rate : Fin 2 → ℝ} (h : ∀ i, 0 ≤ rate i) :
    IsRateMatrix (regimeGenerator rate) where
  nonneg_of_ne := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [regimeGenerator]
  sum_row := by
    intro i
    fin_cases i <;> simp [regimeGenerator, Fin.sum_univ_two]

theorem regimeGenerator_apply_self (rate : Fin 2 → ℝ) (i : Fin 2) :
    regimeGenerator rate i i = -rate i := by
  fin_cases i <;> simp [regimeGenerator]

/-- **Shocks of the regime-switching cash-flow model.** Let $\Omega$ carry a measure $P$, let
$W = (W_t)_{t \ge 0}$ be a real process on $\Omega$, and let $\xi$ map each $\omega$ to a sequence
of steps $(f_n, E_n)_{n \ge 0}$, each a map $f_n$ of the regimes $\{0, 1\}$ to themselves and a
real clock $E_n$. Given rates $\lambda_0, \lambda_1$, the pair $(W, \xi)$ is a pair of shocks of
the model when:

* $W$ is a standard Brownian motion under $P$: its finite-dimensional laws are those of Brownian
  motion ($W_0 = 0$ almost surely, and increments over disjoint intervals independent and centred
  Gaussian with variance the length of the interval), and almost every path $t \mapsto W_t$ is
  continuous;
* $\lambda_0, \lambda_1 \ge 0$, and under $P$ the steps are independent and identically distributed,
  with $E_n$ exponential with rate $1$ and independent of $f_n$, and with $f_n(0)$ and $f_n(1)$
  independent, where $f_n(i)$ is almost surely the other regime when $\lambda_i \ne 0$ and almost
  surely $i$ when $\lambda_i = 0$;
* the path $(W_t)_{t \ge 0}$ is independent of the step sequence $\xi$.

Source: introduced here, for the shocks of [D. Hackbarth, J. Miao and E. Morellec, *Capital
structure, credit risk, and macroeconomic conditions* (§2.1, §3)][hackbarth2006capital], where $W$
is a standard Brownian motion and the aggregate shock is a two-state Markov chain, leaving state
$i$ at rate $\lambda_i > 0$, independent of the idiosyncratic shock. -/
structure IsShocks (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ)
    (rate : Fin 2 → ℝ) : Prop where
  /-- The process `W` is a Brownian motion. -/
  isBrownianReal : IsBrownianReal W P
  /-- The rates are nonnegative. -/
  rate_nonneg : ∀ i, 0 ≤ rate i
  /-- The steps have the law of the steps of the two-state chain. -/
  hasLaw : HasLaw ξ (ctmcInputMeasure (isRateMatrix_regimeGenerator rate_nonneg)) P
  /-- The Brownian path and the steps are independent. -/
  indepFun : IndepFun (fun ω t ↦ W t ω) ξ P

namespace Model

variable (M : Model)

/-- **Idiosyncratic shock in the regime-switching cash-flow model.** For a model with drift $\mu$
and volatility $\sigma$, a real process $W = (W_t)_{t \ge 0}$ on $\Omega$ and a real $x$, the
process

$$x_t(\omega) = x \exp\bigl((\mu - \sigma^2/2)\, t + \sigma W_t(\omega)\bigr), \qquad t \ge 0,$$

the closed form of the geometric Brownian motion with drift $\mu$ and volatility $\sigma$ driven by
$W$, which starts at $x_0 = x$ when $W_0 = 0$.

Source: introduced here, for the idiosyncratic shock of [D. Hackbarth, J. Miao and E. Morellec,
*Capital structure, credit risk, and macroeconomic conditions* (§2.1, (2))][hackbarth2006capital],
which is stated there as the geometric Brownian motion $dx_t = \mu x_t\,dt + \sigma x_t\,dW_t$ with
$x_0 > 0$ given, $\mu < r$, $\sigma > 0$ and $W$ a standard Brownian motion. -/
noncomputable def idiosyncraticShock (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x * Real.exp ((M.μ - M.σ ^ 2 / 2) * t + M.σ * W t ω)

/-- **Aggregate shock in the regime-switching cash-flow model.** For a model with values $y_0$,
$y_1$ and rates $\lambda_0$, $\lambda_1$, a map $\xi$ from $\Omega$ to step sequences
$(f_n, E_n)_{n \ge 0}$ (each $f_n$ a map of the regimes $\{0, 1\}$ to themselves and $E_n$ real) and
a regime $i$, the process $y_t(\omega) = y_{X_t}$, $t \ge 0$, where $X_t$ is the regime at time $t$
of the chain started in regime $i$ and driven by $\xi(\omega)$: the jump chain is $Y_0 = i$ and
$Y_{n+1} = f_n(Y_n)$, the holding times are $S_n = E_n / \lambda_{Y_n}$ (infinite when
$\lambda_{Y_n} = 0$, and $0$ when this ratio is negative), the jump times are $T_0 = 0$ and
$T_{n+1} = T_n + S_n$, and $X_t = Y_n$ for $T_n \le t < T_{n+1}$; when $t$ is at or after every
$T_n$, $X_t$ is a fixed regime that depends on neither $i$, the rates nor $\omega$.

Source: introduced here, for the aggregate shock of [D. Hackbarth, J. Miao and E. Morellec,
*Capital structure, credit risk, and macroeconomic conditions* (§3)][hackbarth2006capital], which
is stated there as a two-state Markov chain with values $y_H > y_L > 0$ that leaves state $i$ at
rate $\lambda_i > 0$. -/
noncomputable def aggregateShock (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ) (i : Fin 2) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  M.y (ctmcPath (regimeGenerator M.rate) i (ξ ω) t)

/-- **Operating profit in the regime-switching cash-flow model.** For a model with drift $\mu$,
volatility $\sigma$, values $y_0$, $y_1$ and rates $\lambda_0$, $\lambda_1$, a real process $W$ on
$\Omega$, a map $\xi$ from $\Omega$ to step sequences $(f_n, E_n)_{n \ge 0}$ (each $f_n$ a map of
the regimes $\{0, 1\}$ to themselves and $E_n$ real), a regime $i$ and a real $x$, the process
$f(x_t, y_t) = x_t\, y_t$, $t \ge 0$, where $x_t = x \exp((\mu - \sigma^2/2)\, t + \sigma W_t)$ is
the idiosyncratic shock and $y_t = y_{X_t}$ is the aggregate shock, $X_t$ being the regime at time
$t$ of the two-state chain started in regime $i$ and driven by $\xi$: it moves from its $n$-th
regime $Y_n$ to $f_n(Y_n)$ after the holding time $E_n / \lambda_{Y_n}$ (infinite when
$\lambda_{Y_n} = 0$ and $0$ when this ratio is negative), and $X_t$ is a fixed regime, depending on
neither $i$, the rates nor $\omega$, when $t$ is at or after every jump time.

Source: introduced here, for the operating profit of [D. Hackbarth, J. Miao and E. Morellec,
*Capital structure, credit risk, and macroeconomic conditions* (§2.1, (1))][hackbarth2006capital].
-/
noncomputable def operatingProfit (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ)
    (i : Fin 2) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M.idiosyncraticShock W x t ω * M.aggregateShock ξ i t ω

/-- **Abandonment value in the regime-switching cash-flow model.** For a model with riskless rate
$r$, tax rate $\tau$, drift $\mu$, volatility $\sigma$, values $y_0$, $y_1$ and rates $\lambda_0$,
$\lambda_1$, a measure $P$ on $\Omega$, a real process $W$ on $\Omega$, a map $\xi$ from $\Omega$ to
step sequences $(f_n, E_n)_{n \ge 0}$ (each $f_n$ a map of the regimes $\{0, 1\}$ to themselves and
$E_n$ real), a regime $i$ and a real $x$,

$$
A_i(x) = \int_\Omega \int_0^\infty e^{-rt}\,(1 - \tau)\, x_t(\omega)\, y_t(\omega)\,dt\,dP(\omega),
$$

where $x_t = x \exp((\mu - \sigma^2/2)\, t + \sigma W_t)$ is the idiosyncratic shock and
$y_t = y_{X_t}$ is the aggregate shock, $X_t$ being the regime at time $t$ of the two-state chain
started in regime $i$ and driven by $\xi$: it moves from its $n$-th regime $Y_n$ to $f_n(Y_n)$ after
the holding time $E_n / \lambda_{Y_n}$ (infinite when $\lambda_{Y_n} = 0$ and $0$ when this ratio is
negative), and $X_t$ is a fixed regime, depending on neither $i$, the rates nor $\omega$, when $t$
is at or after every jump time. The after-tax operating profit is $(1 - \tau)\, x_t y_t$ whatever
its sign (full loss offsets). For a probability measure $P$, $A_i(x)$ is the expected discounted
after-tax operating profit. Both integrals are Bochner integrals, read as $0$ when the integrand is
not integrable.

Source: introduced here, for the abandonment value of [D. Hackbarth, J. Miao and E. Morellec,
*Capital structure, credit risk, and macroeconomic conditions* (§3.1.1, (4))][hackbarth2006capital],
which is defined there as the conditional expectation of
$\int_0^\infty e^{-rt}(1 - \tau)\, x_t y_t\,dt$ given $x_0 = x$ and $y_0 = y_i$, for a standard
Brownian motion $W$, an aggregate shock independent of $x$, $\mu < r$, $\sigma > 0$,
$y_H > y_L > 0$ and $\lambda_L, \lambda_H > 0$. -/
noncomputable def abandonmentValue (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  ∫ ω, (∫ t in Ioi (0 : ℝ), Real.exp (-(M.r * t)) *
    ((1 - M.τ) * M.operatingProfit W ξ i x t.toNNReal ω)) ∂P

/-- **Liquidation value in the regime-switching cash-flow model.** For a model with riskless rate
$r$, tax rate $\tau$, drift $\mu$, volatility $\sigma$, values $y_0$, $y_1$, rates $\lambda_0$,
$\lambda_1$ and recovery rates $\alpha_0$, $\alpha_1$, a measure $P$ on $\Omega$, a real process $W$
on $\Omega$, a map $\xi$ from $\Omega$ to step sequences $(f_n, E_n)_{n \ge 0}$ (each $f_n$ a map of
the regimes $\{0, 1\}$ to themselves and $E_n$ real), a regime $i$ and a real $x$, the value
$\alpha_i A_i(x)$ for which the firm is liquidated in default, where
$A_i(x) = \int_\Omega \int_0^\infty e^{-rt}(1 - \tau)\, x_t y_t\,dt\,dP$ is the abandonment value
(Bochner integrals, read as $0$ when the integrand is not integrable), with
$x_t = x \exp((\mu - \sigma^2/2)\, t + \sigma W_t)$ the idiosyncratic shock and $y_t = y_{X_t}$ the
aggregate shock, $X_t$ being the regime at time $t$ of the two-state chain started in regime $i$ and
driven by $\xi$: it moves from its $n$-th regime $Y_n$ to $f_n(Y_n)$ after the holding time
$E_n / \lambda_{Y_n}$ (infinite when $\lambda_{Y_n} = 0$ and $0$ when this ratio is negative), and
$X_t$ is a fixed regime, depending on neither $i$, the rates nor $\omega$, when $t$ is at or after
every jump time.

Source: introduced here, for the liquidation value of [D. Hackbarth, J. Miao and E. Morellec,
*Capital structure, credit risk, and macroeconomic conditions* (§2.1)][hackbarth2006capital], which
is stated there for recovery rates $\alpha_i \in (0, 1)$. -/
noncomputable def liquidationValue (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  M.α i * M.abandonmentValue P W ξ i x

end Model

/-! ### The exit time from a regime -/

/-- **Exit time from a regime of the aggregate shock.** For rates $\lambda_0$, $\lambda_1$, a regime
$i$ and a step sequence $(f_n, E_n)_{n \ge 0}$, the first jump time $T_1 = S_0$ of the two-state
chain started in regime $i$: $S_0 = \max(E_0 / \lambda_i, 0)$ when $\lambda_i \ne 0$, and
$S_0 = \infty$ when $\lambda_i = 0$.

Source: introduced here, for the time $\ell_i$ to leave state $i$ of [D. Hackbarth, J. Miao and
E. Morellec, *Capital structure, credit risk, and macroeconomic conditions*
(§3, (3))][hackbarth2006capital], which is stated there for $\lambda_i > 0$. -/
noncomputable def exitTime (rate : Fin 2 → ℝ) (i : Fin 2) (s : ℕ → (Fin 2 → Fin 2) × ℝ) :
    ℝ≥0∞ :=
  ctmcJumpTime (regimeGenerator rate) i s 1

theorem exitTime_eq (rate : Fin 2 → ℝ) (i : Fin 2) (s : ℕ → (Fin 2 → Fin 2) × ℝ) :
    exitTime rate i s = if rate i = 0 then ∞ else ENNReal.ofReal ((s 0).2 / rate i) := by
  by_cases h : rate i = 0 <;>
    simp [exitTime, ctmcJumpTime, ctmcHoldingTime, ctmcJumpChain, regimeGenerator_apply_self, h]

theorem measurable_exitTime (rate : Fin 2 → ℝ) (i : Fin 2) : Measurable (exitTime rate i) :=
  measurable_ctmcJumpTime i 1

-- The clock of the first step is exponential with rate `1`.
private lemma map_clock_ctmcInputMeasure {rate : Fin 2 → ℝ} (h : ∀ i, 0 ≤ rate i) :
    (ctmcInputMeasure (isRateMatrix_regimeGenerator h)).map (fun s ↦ (s 0).2) =
      expMeasure 1 :=
  ctmc_map_clock_infinitePi _ (isRateMatrix_regimeGenerator h).ctmcStepMeasure_map_snd 0

-- The exit-time law under the law of the steps.
theorem ctmcInputMeasure_real_lt_exitTime {rate : Fin 2 → ℝ} (h : ∀ i, 0 ≤ rate i) (i : Fin 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (ctmcInputMeasure (isRateMatrix_regimeGenerator h)).real
        {s | ENNReal.ofReal t < exitTime rate i s} = Real.exp (-(rate i * t)) := by
  rcases (h i).eq_or_lt with h0 | hpos
  · have hset : {s | ENNReal.ofReal t < exitTime rate i s} = univ := by
      ext s
      simp [exitTime_eq, ← h0]
    simp [hset, ← h0]
  · have hset : {s | ENNReal.ofReal t < exitTime rate i s} =
        {s : ℕ → (Fin 2 → Fin 2) × ℝ | (s 0).2 ≤ rate i * t}ᶜ := by
      ext s
      simp only [exitTime_eq, hpos.ne', ↓reduceIte, mem_compl_iff, Set.mem_ofPred_eq, not_le]
      rw [ENNReal.ofReal_lt_ofReal_iff', lt_div_iff₀ hpos]
      constructor
      · rintro ⟨h1, -⟩
        linarith
      · intro h1
        refine ⟨by linarith, ?_⟩
        exact div_pos (by nlinarith) hpos
    have hX : HasLaw (fun s : ℕ → (Fin 2 → Fin 2) × ℝ ↦ (s 0).2) (expMeasure 1)
        (ctmcInputMeasure (isRateMatrix_regimeGenerator h)) :=
      ⟨(measurable_snd.comp (measurable_pi_apply 0)).aemeasurable, map_clock_ctmcInputMeasure h⟩
    rw [hset, measureReal_compl (measurableSet_le (by fun_prop) measurable_const),
      probReal_univ, measureReal_le_of_hasLaw_expMeasure one_pos hX (mul_nonneg hpos.le ht)]
    ring_nf

/-- **Exponential exit times of the aggregate shock.** Let $(W, \xi)$ be shocks of the
regime-switching cash-flow model with rates $\lambda_0, \lambda_1$ under $P$: $W$ is a standard
Brownian motion, $\lambda_0, \lambda_1 \ge 0$, the steps $\xi = (f_n, E_n)_{n \ge 0}$ are
independent and identically distributed with $E_n$ exponential with rate $1$ and independent of
$f_n$ (and $f_n(i)$ almost surely the other regime when $\lambda_i \ne 0$ and almost surely $i$
when $\lambda_i = 0$), and $W$ is independent of $\xi$. For each regime $i$, let $\ell_i$ be the
first jump time of the chain started in regime $i$: $\ell_i = \max(E_0 / \lambda_i, 0)$ when
$\lambda_i \ne 0$ and $\ell_i = \infty$ when $\lambda_i = 0$. Then for every $t \ge 0$,

$$P(\ell_i > t) = e^{-\lambda_i t}.$$

Source: [D. Hackbarth, J. Miao and E. Morellec, *Capital structure, credit risk, and macroeconomic
conditions* (§3, (3))][hackbarth2006capital], which is stated there for $\lambda_i > 0$. -/
theorem IsShocks.measureReal_lt_exitTime {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ} {rate : Fin 2 → ℝ} (hS : IsShocks P W ξ rate)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ENNReal.ofReal t < exitTime rate i (ξ ω)} = Real.exp (-(rate i * t)) := by
  rw [hS.hasLaw.measureReal_eq (p := fun s ↦ ENNReal.ofReal t < exitTime rate i s)
    (measurableSet_lt measurable_const (measurable_exitTime rate i))]
  exact ctmcInputMeasure_real_lt_exitTime hS.rate_nonneg i ht

theorem IsShocks.isProbabilityMeasure {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ} {rate : Fin 2 → ℝ} (hS : IsShocks P W ξ rate) :
    IsProbabilityMeasure P :=
  hS.hasLaw.isProbabilityMeasure

/-- **Existence of the shocks of the regime-switching cash-flow model.** For rates
$\lambda_0, \lambda_1 \ge 0$ there are a measurable space $\Omega$ with a measure $P$, a real
process $W = (W_t)_{t \ge 0}$ on $\Omega$ and a measurable map $\xi$ from $\Omega$ to step
sequences such that $(W, \xi)$ is a pair of shocks of the model: $W$ is a standard Brownian motion
under $P$, the steps $(f_n, E_n)_{n \ge 0}$ are independent and identically distributed under $P$
with $E_n$ exponential with rate $1$ and independent of $f_n$, $f_n(0)$ and $f_n(1)$ independent,
and $f_n(i)$ almost surely the other regime when $\lambda_i \ne 0$ and almost surely $i$ when
$\lambda_i = 0$, and the path of $W$ is independent of the steps. Moreover each $W_t$ is
measurable and every path $t \mapsto W_t$ is continuous.

Source: derived here. -/
theorem exists_isShocks {rate : Fin 2 → ℝ} (h : ∀ i, 0 ≤ rate i) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
      (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ),
      IsShocks P W ξ rate ∧ (∀ t, Measurable (W t)) ∧ (∀ ω, Continuous fun t ↦ W t ω) ∧
        Measurable ξ := by
  obtain ⟨μ, hB⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B, hBm, hBc, -, hBW⟩ :=
    hB.exists_isBrownianReal_modification fun t ↦ measurable_pi_apply t
  set ν := ctmcInputMeasure (isRateMatrix_regimeGenerator h)
  have hfst : HasLaw (Prod.fst : (ℝ≥0 → ℝ) × (ℕ → (Fin 2 → Fin 2) × ℝ) → ℝ≥0 → ℝ) μ
      (μ.prod ν) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  refine ⟨(ℝ≥0 → ℝ) × (ℕ → (Fin 2 → Fin 2) × ℝ), inferInstance, μ.prod ν,
    fun t ω ↦ B t ω.1, Prod.snd, ⟨?_, h, ?_, ?_⟩, fun t ↦ (hBm t).comp measurable_fst,
    fun ω ↦ hBc ω.1, measurable_snd⟩
  · exact { toIsPreBrownianReal := ⟨fun I ↦ (hBW.hasLaw I).comp hfst⟩,
            cont := ae_of_all _ fun ω ↦ hBc ω.1 }
  · exact ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  · exact indepFun_prod (X := fun (w : ℝ≥0 → ℝ) (t : ℝ≥0) ↦ B t w) (Y := id)
      (Measurable.of_eval hBm) measurable_id

namespace Model

variable (M : Model)

/-! ### The idiosyncratic shock -/

theorem idiosyncraticShock_pos (W : ℝ≥0 → Ω → ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) (ω : Ω) :
    0 < M.idiosyncraticShock W x t ω :=
  mul_pos hx (Real.exp_pos _)

-- The idiosyncratic shock starts at `x`.
theorem ae_idiosyncraticShock_zero {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) (x : ℝ) :
    ∀ᵐ ω ∂P, M.idiosyncraticShock W x 0 ω = x := by
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
  simp [idiosyncraticShock, hω]

-- `log (x_t / x)` is Gaussian with mean `(μ - σ² / 2) t` and variance `σ² t`.
theorem hasLaw_log_idiosyncraticShock {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) {x : ℝ} (hx : x ≠ 0) (t : ℝ≥0) :
    HasLaw (fun ω ↦ Real.log (M.idiosyncraticShock W x t ω / x))
      (gaussianReal ((M.μ - M.σ ^ 2 / 2) * t) (⟨M.σ ^ 2, sq_nonneg _⟩ * t)) P := by
  have h := gaussianReal_const_add (gaussianReal_const_mul (hW.hasLaw_eval t) M.σ)
    ((M.μ - M.σ ^ 2 / 2) * t)
  simp only [mul_zero, zero_add] at h
  refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [idiosyncraticShock, hx]

private lemma integrable_exp_mul_eval {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) (σ : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (σ * W t ω)) P :=
  (hW.hasLaw_eval t).integrable_comp (f := fun y ↦ Real.exp (σ * y))
    (integrable_exp_mul_gaussianReal σ)

-- The mean of the idiosyncratic shock grows at the rate `μ`.
theorem integral_idiosyncraticShock {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) (x : ℝ) (t : ℝ≥0) :
    ∫ ω, M.idiosyncraticShock W x t ω ∂P = x * Real.exp (M.μ * t) := by
  have hsplit : ∀ ω, M.idiosyncraticShock W x t ω =
      x * Real.exp ((M.μ - M.σ ^ 2 / 2) * t) * Real.exp (M.σ * W t ω) := by
    intro ω
    simp only [idiosyncraticShock, Real.exp_add]
    ring
  have hmgf := mgf_gaussianReal (hW.hasLaw_eval t) M.σ
  simp only [mgf] at hmgf
  simp_rw [hsplit]
  rw [integral_const_mul, hmgf, mul_assoc, ← Real.exp_add]
  ring_nf

/-! ### The aggregate shock -/

theorem aggregateShock_eq_or_eq (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ) (i : Fin 2) (t : ℝ≥0)
    (ω : Ω) : M.aggregateShock ξ i t ω = M.y 0 ∨ M.aggregateShock ξ i t ω = M.y 1 := by
  unfold aggregateShock
  generalize ctmcPath (regimeGenerator M.rate) i (ξ ω) t = j
  fin_cases j <;> simp

-- The aggregate shock started in regime `i` starts at `y i`.
theorem ae_aggregateShock_zero {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ} (hS : IsShocks P W ξ M.rate) (i : Fin 2) :
    ∀ᵐ ω ∂P, M.aggregateShock ξ i 0 ω = M.y i := by
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal 0 < exitTime M.rate i (ξ ω) := by
    have hs : MeasurableSet {s | ENNReal.ofReal 0 < exitTime M.rate i s} :=
      measurableSet_lt measurable_const (measurable_exitTime _ _)
    have h0 := ctmcInputMeasure_real_lt_exitTime hS.rate_nonneg i le_rfl
    rw [mul_zero, neg_zero, Real.exp_zero, measureReal_def] at h0
    rw [hS.hasLaw.ae_iff (measurableSet_setOfPred.1 hs), ae_iff_measure_eq hs.nullMeasurableSet,
      measure_univ]
    exact (ENNReal.toReal_eq_one_iff _).1 h0
  filter_upwards [hae] with ω hω
  have h1 : (0 : ℝ≥0∞) < ctmcHoldingTime (regimeGenerator M.rate) i (ξ ω) 0 := by
    simpa [exitTime, ctmcJumpTime] using hω
  rw [aggregateShock, ctmcPath_eq_ite]
  simp [h1]

/-- **Independence of the two shocks of the regime-switching cash-flow model.** Let $(W, \xi)$ be
shocks of the model, with drift $\mu$, volatility $\sigma$, values $y_0$, $y_1$ and rates
$\lambda_0$, $\lambda_1$, under $P$: $W$ is a standard Brownian motion,
$\lambda_0, \lambda_1 \ge 0$, the steps $\xi = (f_n, E_n)_{n \ge 0}$ are independent and identically
distributed with $E_n$ exponential with rate $1$ and independent of $f_n$ (and $f_n(i)$ almost
surely the other regime when $\lambda_i \ne 0$ and almost surely $i$ when $\lambda_i = 0$), and $W$
is independent of $\xi$. Then for every real $x$ and regime $i$, the idiosyncratic shock
$(x_t)_{t \ge 0}$, $x_t = x \exp((\mu - \sigma^2/2)\, t + \sigma W_t)$, is independent of the
aggregate shock $(y_t)_{t \ge 0}$, $y_t = y_{X_t}$, as random elements of the space of real
functions on $[0, \infty)$. Here $X_t$ is the regime at time $t$ of the two-state chain started in
regime $i$ and driven by $\xi$: it moves from its $n$-th regime $Y_n$ to $f_n(Y_n)$ after the
holding time $E_n / \lambda_{Y_n}$ (infinite when $\lambda_{Y_n} = 0$ and $0$ when this ratio is
negative), and $X_t$ is a fixed regime, depending on neither $i$, the rates nor $\omega$, when $t$
is at or after every jump time.

Source: derived here, for the independence of the two shocks that [D. Hackbarth, J. Miao and
E. Morellec, *Capital structure, credit risk, and macroeconomic conditions*
(§2.1)][hackbarth2006capital] assumes. -/
theorem indepFun_idiosyncraticShock_aggregateShock {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ} (hS : IsShocks P W ξ M.rate) (x : ℝ) (i : Fin 2) :
    IndepFun (fun ω t ↦ M.idiosyncraticShock W x t ω) (fun ω t ↦ M.aggregateShock ξ i t ω) P :=
  hS.indepFun.comp
    (φ := fun (w : ℝ≥0 → ℝ) (t : ℝ≥0) ↦ x * Real.exp ((M.μ - M.σ ^ 2 / 2) * t + M.σ * w t))
    (ψ := fun s t ↦ M.y (ctmcPath (regimeGenerator M.rate) i s t))
    (Measurable.of_eval fun t ↦ by fun_prop)
    (Measurable.of_eval fun t ↦ (Measurable.of_discrete (f := M.y)).comp
      (measurable_ctmcPath i t))

/-! ### The abandonment value -/

theorem abandonmentValue_mul (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ) (i : Fin 2) (c x : ℝ) :
    M.abandonmentValue P W ξ i (c * x) = c * M.abandonmentValue P W ξ i x := by
  have h : ∀ ω (t : ℝ), Real.exp (-(M.r * t)) *
      ((1 - M.τ) * M.operatingProfit W ξ i (c * x) t.toNNReal ω) =
      c * (Real.exp (-(M.r * t)) * ((1 - M.τ) * M.operatingProfit W ξ i x t.toNNReal ω)) := by
    intro ω t
    simp only [operatingProfit, idiosyncraticShock]
    ring
  simp only [abandonmentValue, h, integral_const_mul]

theorem abandonmentValue_nonneg (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) (hτ : M.τ ≤ 1)
    (hy : ∀ j, 0 ≤ M.y j) : 0 ≤ M.abandonmentValue P W ξ i x :=
  integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.2 hτ)
      (mul_nonneg (mul_nonneg hx (Real.exp_pos _).le) (hy _)))

/-- **Finite abandonment value in the regime-switching cash-flow model.** Let $(W, \xi)$ be shocks
of the model under $P$: $W$ a standard Brownian motion, rates $\lambda_0, \lambda_1 \ge 0$, steps
$\xi = (f_n, E_n)_{n \ge 0}$ independent and identically distributed with $E_n$ exponential with
rate $1$ and independent of $f_n$ (and $f_n(i)$ almost surely the other regime when
$\lambda_i \ne 0$ and almost surely $i$ when $\lambda_i = 0$), and $W$ independent of $\xi$. Let
$(t, \omega) \mapsto W_t(\omega)$ be jointly measurable, and let the drift $\mu$ be below the
riskless rate $r$. Then for every regime $i$ and real $x$, the discounted after-tax operating profit
$(t, \omega) \mapsto e^{-rt}(1 - \tau)\, x_t(\omega)\, y_t(\omega)$, with tax rate $\tau$, is
integrable on $(0, \infty) \times \Omega$ for the product of Lebesgue measure and $P$, where
$x_t = x \exp((\mu - \sigma^2/2)\, t + \sigma W_t)$ is the idiosyncratic shock, $\sigma$ being the
volatility, and $y_t = y_{X_t}$ the aggregate shock with values $y_0$, $y_1$. Here $X_t$ is the
regime at time $t$ of the two-state chain started in regime $i$ and driven by $\xi$: it moves from
its $n$-th regime $Y_n$ to $f_n(Y_n)$ after the holding time $E_n / \lambda_{Y_n}$ (infinite when
$\lambda_{Y_n} = 0$ and $0$ when this ratio is negative), and $X_t$ is a fixed regime, depending on
neither $i$, the rates nor $\omega$, when $t$ is at or after every jump time.

Source: derived here, for the abandonment value of [D. Hackbarth, J. Miao and E. Morellec,
*Capital structure, credit risk, and macroeconomic conditions* (§3.1.1, (4))][hackbarth2006capital],
which is stated there for $\mu < r$. -/
theorem integrable_discountedProfit {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ} (hS : IsShocks P W ξ M.rate)
    (hW : Measurable (Function.uncurry W)) (hr : M.μ < M.r) (i : Fin 2) (x : ℝ) :
    Integrable (fun p : ℝ × Ω ↦ Real.exp (-(M.r * p.1)) *
      ((1 - M.τ) * M.operatingProfit W ξ i x p.1.toNNReal p.2))
      ((volume.restrict (Ioi 0)).prod P) := by
  have := hS.isProbabilityMeasure
  have hB := hS.isBrownianReal.toIsPreBrownianReal
  set C : ℝ := |1 - M.τ| * |x| * (|M.y 0| + |M.y 1|) with hC
  have hWm : Measurable fun p : ℝ × Ω ↦ W p.1.toNNReal p.2 :=
    hW.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  -- the dominating function
  have hG : Integrable (fun p : ℝ × Ω ↦ C * Real.exp (-(M.r * p.1) +
      (M.μ - M.σ ^ 2 / 2) * p.1) * Real.exp (M.σ * W p.1.toNNReal p.2))
      ((volume.restrict (Ioi 0)).prod P) := by
    rw [integrable_prod_iff (by fun_prop)]
    refine ⟨Filter.Eventually.of_forall fun t ↦ ?_, ?_⟩
    · exact (integrable_exp_mul_eval hB M.σ t.toNNReal).const_mul
        (C * Real.exp (-(M.r * t) + (M.μ - M.σ ^ 2 / 2) * t))
    have hint : IntegrableOn (fun t : ℝ ↦ C * Real.exp ((M.μ - M.r) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (sub_neg.2 hr) 0).const_mul C
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    dsimp only
    have habs : ∀ ω : Ω, ‖C * Real.exp (-(M.r * t) + (M.μ - M.σ ^ 2 / 2) * t) *
        Real.exp (M.σ * W t.toNNReal ω)‖ =
        C * Real.exp (-(M.r * t) + (M.μ - M.σ ^ 2 / 2) * t) *
          Real.exp (M.σ * W t.toNNReal ω) := fun ω ↦
      Real.norm_of_nonneg (by positivity)
    simp_rw [habs]
    have hmgf := mgf_gaussianReal (hB.hasLaw_eval t.toNNReal) M.σ
    simp only [mgf] at hmgf
    rw [integral_const_mul, hmgf, Real.coe_toNNReal t ht', mul_assoc C, ← Real.exp_add]
    congr 2
    ring
  have hF : AEStronglyMeasurable (fun p : ℝ × Ω ↦ Real.exp (-(M.r * p.1)) *
      ((1 - M.τ) * M.operatingProfit W ξ i x p.1.toNNReal p.2))
      ((volume.restrict (Ioi 0)).prod P) := by
    have hξ : AEMeasurable (fun p : ℝ × Ω ↦ (p.1.toNNReal, ξ p.2))
        ((volume.restrict (Ioi 0)).prod P) :=
      (measurable_real_toNNReal.comp measurable_fst).aemeasurable.prodMk
        hS.hasLaw.aemeasurable.comp_snd
    have hchain : AEMeasurable (fun p : ℝ × Ω ↦
        M.y (ctmcPath (regimeGenerator M.rate) i (ξ p.2) p.1.toNNReal))
        ((volume.restrict (Ioi 0)).prod P) :=
      ((Measurable.of_discrete (f := M.y)).comp
        (measurable_ctmcPath_uncurry i)).comp_aemeasurable hξ
    refine AEMeasurable.aestronglyMeasurable ?_
    simp only [operatingProfit, idiosyncraticShock, aggregateShock]
    exact ((by fun_prop : Measurable fun p : ℝ × Ω ↦ Real.exp (-(M.r * p.1)) *
      ((1 - M.τ) * (x * Real.exp ((M.μ - M.σ ^ 2 / 2) * (p.1.toNNReal : ℝ) +
        M.σ * W p.1.toNNReal p.2)))).aemeasurable.mul hchain).congr
      (Filter.Eventually.of_forall fun p ↦ by simp only [Pi.mul_apply]; ring)
  have hpos : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod P), p.1 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  refine hG.mono hF (hpos.mono fun p hp ↦ ?_)
  have hp' : (0 : ℝ) ≤ p.1 := le_of_lt hp
  have hy : |M.y (ctmcPath (regimeGenerator M.rate) i (ξ p.2) p.1.toNNReal)| ≤
      |M.y 0| + |M.y 1| := by
    generalize ctmcPath (regimeGenerator M.rate) i (ξ p.2) p.1.toNNReal = j
    fin_cases j <;> simp
  set K : ℝ := |1 - M.τ| * |x| * (Real.exp (-(M.r * p.1)) *
    Real.exp ((M.μ - M.σ ^ 2 / 2) * p.1) * Real.exp (M.σ * W p.1.toNNReal p.2)) with hK
  have hK0 : 0 ≤ K := by positivity
  calc ‖Real.exp (-(M.r * p.1)) * ((1 - M.τ) * M.operatingProfit W ξ i x p.1.toNNReal p.2)‖
      = K * |M.y (ctmcPath (regimeGenerator M.rate) i (ξ p.2) p.1.toNNReal)| := by
        simp only [operatingProfit, idiosyncraticShock, aggregateShock, Real.norm_eq_abs,
          abs_mul, Real.abs_exp, Real.coe_toNNReal _ hp', Real.exp_add, hK]
        ring
    _ ≤ K * (|M.y 0| + |M.y 1|) := mul_le_mul_of_nonneg_left hy hK0
    _ = ‖C * Real.exp (-(M.r * p.1) + (M.μ - M.σ ^ 2 / 2) * p.1) *
          Real.exp (M.σ * W p.1.toNNReal p.2)‖ := by
        rw [Real.norm_of_nonneg (by positivity), hK, hC, Real.exp_add]
        ring

-- For `μ < r`, the abandonment value is the expectation of an integrable random variable.
theorem integrable_integral_discountedProfit {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ} (hS : IsShocks P W ξ M.rate)
    (hW : Measurable (Function.uncurry W)) (hr : M.μ < M.r) (i : Fin 2) (x : ℝ) :
    Integrable (fun ω ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(M.r * t)) *
      ((1 - M.τ) * M.operatingProfit W ξ i x t.toNNReal ω)) P := by
  have := hS.isProbabilityMeasure
  exact (M.integrable_discountedProfit hS hW hr i x).integral_prod_right

end Model

/-! ### Finite-maturity debt -/

/-- **Finite-maturity debt in the regime-switching cash-flow model.** A debt structure is a triple
$(c, m, p)$: a total coupon $c$ paid per unit of time, a retirement rate $m$ and a principal $p$.
Principal is retired continuously at the rate $m p$ and refinanced by issuing debt on the same
terms (coupon, principal and seniority); all three numbers are arbitrary reals.

Source: introduced here, for the debt structure of [D. Hackbarth, J. Miao and E. Morellec,
*Capital structure, credit risk, and macroeconomic conditions* (§2.1)][hackbarth2006capital]. -/
structure Debt where
  /-- The total coupon $c$ paid per unit of time. -/
  coupon : ℝ
  /-- The rate $m$ at which principal is retired. -/
  retirementRate : ℝ
  /-- The principal $p$. -/
  principal : ℝ

namespace Debt

variable (D : Debt)

/-- **Outstanding fraction of a debt issue.** For a debt structure with retirement rate $m$ and a
real $t$, the value $e^{-mt}$. For $m \ge 0$ and $t \ge 0$ it is the fraction of an issue still
outstanding a time $t$ after it is issued, when principal is retired at the rate $m$.

Source: introduced here, for the debt structure of [D. Hackbarth, J. Miao and E. Morellec,
*Capital structure, credit risk, and macroeconomic conditions* (§2.1)][hackbarth2006capital]. -/
noncomputable def outstandingFraction (t : ℝ) : ℝ :=
  Real.exp (-(D.retirementRate * t))

/-- **Density of the retirement time of debt.** For a debt structure with retirement rate $m$ and a
real $t$, the value $m e^{-mt}$. For $m > 0$ and $t \ge 0$ it is the density at $t$ of the time at
which a unit of debt is retired, an exponential time with rate $m$.

Source: introduced here, for the debt structure of [D. Hackbarth, J. Miao and E. Morellec,
*Capital structure, credit risk, and macroeconomic conditions* (§2.1)][hackbarth2006capital]. -/
noncomputable def retirementDensity (t : ℝ) : ℝ :=
  D.retirementRate * Real.exp (-(D.retirementRate * t))

theorem outstandingFraction_zero : D.outstandingFraction 0 = 1 := by
  simp [outstandingFraction]

theorem retirementDensity_eq (t : ℝ) :
    D.retirementDensity t = D.retirementRate * D.outstandingFraction t := rfl

-- For `t ≥ 0` the retirement density equals Mathlib's `exponentialPDFReal` with rate `m`.
theorem retirementDensity_eq_exponentialPDFReal {t : ℝ} (ht : 0 ≤ t) :
    D.retirementDensity t = exponentialPDFReal D.retirementRate t := by
  simp [retirementDensity, exponentialPDFReal, gammaPDFReal, ht]

/-- **Rate of decrease of the outstanding fraction of debt.** For a debt structure with retirement
rate $m$ and every real $t$, the function $F(t) = e^{-mt}$ (the outstanding fraction) has
derivative $F'(t) = -m e^{-mt}$, the negative of the value $m e^{-mt}$ of the retirement density at
$t$.

Source: derived here, for the debt structure of [D. Hackbarth, J. Miao and E. Morellec, *Capital
structure, credit risk, and macroeconomic conditions* (§2.1)][hackbarth2006capital]. -/
theorem hasDerivAt_outstandingFraction (t : ℝ) :
    HasDerivAt D.outstandingFraction (-D.retirementDensity t) t := by
  have heq : MathlibExt.Analysis.ODE.ExponentialGrowth.expGrowthPath 1 (-D.retirementRate) =
      D.outstandingFraction := by
    ext s
    simp [MathlibExt.Analysis.ODE.ExponentialGrowth.expGrowthPath, outstandingFraction, neg_mul]
  have h := MathlibExt.Analysis.ODE.ExponentialGrowth.expGrowthPath_hasDerivAt 1
    (-D.retirementRate) t
  rw [heq] at h
  convert h using 1
  rw [retirementDensity_eq]
  ring

/-- **Debt retired at a constant rate.** For a debt structure with retirement rate $m$, let
$F : \mathbb R \to \mathbb R$ satisfy $F(0) = 1$ and $F'(t) = -m F(t)$ for every real $t$. Then
$F(t) = e^{-mt}$ for every real $t$: the fraction still outstanding of an issue retired at the rate
$m$ is $e^{-mt}$.

Source: derived here, for the debt structure of [D. Hackbarth, J. Miao and E. Morellec, *Capital
structure, credit risk, and macroeconomic conditions* (§2.1)][hackbarth2006capital]. -/
theorem eq_outstandingFraction {F : ℝ → ℝ} (h0 : F 0 = 1)
    (hF : ∀ t, HasDerivAt F (-(D.retirementRate * F t)) t) (t : ℝ) :
    F t = D.outstandingFraction t := by
  have h := MathlibExt.Analysis.ODE.ExponentialGrowth.eq_expGrowthPath_of_hasDerivAt
    (r := -D.retirementRate) (fun s ↦ by simpa [neg_mul] using hF s) t
  simpa [MathlibExt.Analysis.ODE.ExponentialGrowth.expGrowthPath, h0, outstandingFraction,
    neg_mul] using h

-- For `m > 0` the retirement density integrates to `1` over `(0, ∞)`.
theorem integral_retirementDensity (hm : 0 < D.retirementRate) :
    ∫ t in Ioi (0 : ℝ), D.retirementDensity t = 1 := by
  have := isProbabilityMeasure_expMeasure hm
  have h := integral_expMeasure_eq_setIntegral hm (fun _ ↦ (1 : ℝ))
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  simp only [mul_one] at h
  exact h.symm

/-- **Average maturity of finite-maturity debt.** For a debt structure with retirement rate
$m > 0$,

$$\int_0^\infty t\, m e^{-mt}\,dt = \frac{1}{m}.$$

Source: derived here, for the average maturity $1/m$ of [D. Hackbarth, J. Miao and E. Morellec,
*Capital structure, credit risk, and macroeconomic conditions* (§2.1)][hackbarth2006capital]. -/
theorem integral_mul_retirementDensity (hm : 0 < D.retirementRate) :
    ∫ t in Ioi (0 : ℝ), t * D.retirementDensity t = 1 / D.retirementRate := by
  have h := integral_expMeasure_eq_setIntegral hm id
  simp only [id] at h
  rw [integral_id_expMeasure hm] at h
  rw [one_div, h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [retirementDensity]
  ring

/-- **Constant principal of finite-maturity debt.** For a debt structure with retirement rate $m$
and principal $p$, and every real $t$,

$$p\, e^{-mt} + \int_0^t m p\, e^{-m(t - s)}\,ds = p:$$

the principal of the debt outstanding at time $0$ that is still outstanding at time $t$, plus the
principal of the new debt issued at the rate $m p$ over $[0, t]$ that is still outstanding at time
$t$, is $p$ (for $t < 0$ the integral is oriented).

Source: derived here, for the debt structure of [D. Hackbarth, J. Miao and E. Morellec, *Capital
structure, credit risk, and macroeconomic conditions* (§2.1)][hackbarth2006capital]. -/
theorem principal_mul_outstandingFraction_add_integral (t : ℝ) :
    D.principal * D.outstandingFraction t +
      ∫ s in (0 : ℝ)..t, D.retirementRate * D.principal * D.outstandingFraction (t - s) =
      D.principal := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s ↦ D.principal * D.outstandingFraction (t - s))
        (D.retirementRate * D.principal * D.outstandingFraction (t - s)) s := by
    intro s _
    have h := (D.hasDerivAt_outstandingFraction (t - s)).comp s
      ((hasDerivAt_id s).const_sub t)
    convert h.const_mul D.principal using 1
    · rfl
    · rw [retirementDensity_eq]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
    apply Continuous.intervalIntegrable
    simp only [outstandingFraction]
    fun_prop)]
  simp only [sub_self, sub_zero, outstandingFraction_zero, mul_one]
  ring

end Debt

end Domains.Economics.Finance.RegimeSwitchingCashFlows
