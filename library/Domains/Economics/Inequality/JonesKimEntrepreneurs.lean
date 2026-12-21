/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Topology.Order.LeftRight
public import MathlibExt.Probability.Distributions.ParetoTail
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Entrepreneurs with geometric Brownian productivity

In the model of Jones and Kim, an entrepreneur with human capital `x > 0` consumes her income
`ψ_t x`, splits her unit of time between effort `e`, leisure `1 - τ - e` and the wasted time `τ`,
and has flow utility `log c + β log ℓ`. Her human capital follows the geometric Brownian motion
`dx = φ e x dt + σ x dB`, and she loses her position at rate `δ + δ̄`, after which she is a worker
with value `V^w(t)`. Her value `V(x, t)` solves the Hamilton–Jacobi–Bellman equation. With a
constant effort `e`, entrepreneurs whose position is destroyed exogenously are replaced at the
minimum human capital `x₀`, and a stationary density of human capital solves the stationary
forward equation on `(x₀, ∞)` with the inflow `δ̄` at `x₀`. The density
`ξ x₀^ξ x^(-ξ - 1)` of the Pareto distribution with the exponent `ξ*` of Jones and Kim is a
stationary density, and power-law inequality is `1 / ξ*`.

## Main definitions

* `Domains.Economics.Inequality.JonesKim.Entrepreneurs`: the model's parameters.
* `Domains.Economics.Inequality.JonesKim.Entrepreneurs.IsHJBSolution`: the HJB equation.
* `Domains.Economics.Inequality.JonesKim.Entrepreneurs.IsStationaryDensity`: stationary densities
  of human capital with a constant effort.
* `Domains.Economics.Inequality.JonesKim.Entrepreneurs.IsPowerLawInequality`: power-law
  inequality of a Pareto distribution.

## Main results

* `Domains.Economics.Inequality.JonesKim.Entrepreneurs.paretoPDFReal_isStationaryDensity`: the
  Pareto density with the exponent `ξ*` is a stationary density, with tail `(y / x₀)^(-ξ*)` and
  power-law inequality `1 / ξ*`.

## Implementation notes

* The geometric Brownian motion and the Poisson destruction processes are not modelled as
  stochastic processes: they enter the HJB equation through the generator
  `φ e x V_x + σ² x² V_xx / 2` and the term `(δ + δ̄)(V^w - V)`, and the distribution through the
  stationary forward equation, as in the source.
* A solution of the HJB equation is a classical pointwise one: at every `x > 0` and every `t`,
  the derivatives `V_x`, `V_xx` and `V_t` exist, and `ρ V(x, t)` is the greatest value of the
  bracket over the efforts `e ∈ [0, Ω)`.
* The Pareto density is Mathlib's `ProbabilityTheory.paretoPDFReal`, which is `0` below the
  scale; a stationary density is only read on `(x₀, ∞)`.

## References

* C. I. Jones and J. Kim, "A Schumpeterian Model of Top Income Inequality", *Journal of Political
  Economy* 126(5) (2018), 1785–1826, Section IV.A–B.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory

namespace Domains.Economics.Inequality.JonesKim

/-- **Entrepreneurs with geometric Brownian productivity.** The model has a discount rate
$\rho > 0$, a weight $\beta > 0$ on leisure, wasted time $\tau \in [0, 1)$, the productivity
$\varphi > 0$ of effort, the volatility $\sigma > 0$, the rate $\delta \ge 0$ of creative
destruction and the rate $\bar\delta > 0$ of exogenous destruction, the minimum human capital
$x_0 > 0$, the income per unit of human capital $\psi_t > 0$, common to all entrepreneurs, and the
value $V^w(t)$ of a worker, at each time $t$. An entrepreneur with human capital $x > 0$ consumes
her income $c_t = \psi_t x_t$, splits her unit of time as $e_t + \ell_t + \tau = 1$, has flow
utility $\log c_t + \beta \log \ell_t$, and her human capital follows
$d x_t = \varphi e_t x_t \, dt + \sigma x_t \, dB_t$; she loses her position at rate
$\delta + \bar\delta$ and then becomes a worker.

Source: introduced here, for the entrepreneurs of C. I. Jones and J. Kim, "A Schumpeterian Model
of Top Income Inequality", *Journal of Political Economy* 126(5) (2018), 1785–1826 (read in the
published article as posted by C. I. Jones), Section IV.A, (8)–(12) (pp. 1798–1799), and
Section IV.B (p. 1800), which is stated there with $\psi_t$ and $\delta$ determined in general
equilibrium. -/
structure Entrepreneurs where
  -- The discount rate `ρ`.
  ρ : ℝ
  -- The weight `β` on leisure.
  β : ℝ
  -- The wasted time `τ`.
  τ : ℝ
  -- The productivity `φ` of effort.
  φ : ℝ
  -- The volatility `σ`.
  σ : ℝ
  -- The rate `δ` of creative destruction.
  δ : ℝ
  -- The rate `δ̄` of exogenous destruction.
  δbar : ℝ
  -- The minimum human capital `x₀`.
  x₀ : ℝ
  -- The income `ψ_t` per unit of human capital.
  ψ : ℝ → ℝ
  -- The value `V^w(t)` of a worker.
  Vw : ℝ → ℝ
  ρ_pos : 0 < ρ
  β_pos : 0 < β
  τ_nonneg : 0 ≤ τ
  τ_lt_one : τ < 1
  φ_pos : 0 < φ
  σ_pos : 0 < σ
  δ_nonneg : 0 ≤ δ
  δbar_pos : 0 < δbar
  x₀_pos : 0 < x₀
  ψ_pos : ∀ t, 0 < ψ t

namespace Entrepreneurs

variable (M : Entrepreneurs)

-- The time `Ω = 1 - τ` that is not wasted.
def Ω : ℝ := 1 - M.τ

/-- **Hamilton–Jacobi–Bellman equation of an entrepreneur.** In the model of entrepreneurs with
geometric Brownian productivity, write $\Omega = 1 - \tau$. A function $V(x, t)$ of the human
capital $x > 0$ and the time $t$ solves the entrepreneur's Hamilton–Jacobi–Bellman equation if, at
every $x > 0$ and every $t$, the partial derivatives $V_x$, $V_{xx}$ and $V_t$ exist and
$$\rho V = \max_{0 \le e < \Omega} \Bigl[ \log \psi_t + \log x + \beta \log(\Omega - e)
  + \varphi e\, x V_x + \tfrac12 \sigma^2 x^2 V_{xx} + V_t
  + (\delta + \bar\delta)\bigl(V^w(t) - V\bigr) \Bigr],$$
the maximum being attained.

Source: introduced here, for the Bellman equation of C. I. Jones and J. Kim, "A Schumpeterian
Model of Top Income Inequality", *Journal of Political Economy* 126(5) (2018), 1785–1826 (read in
the published article as posted by C. I. Jones), Section IV.A, (12) (p. 1799), which is stated
there with the generator of the geometric Brownian motion (10) as its Itô terms. -/
def IsHJBSolution (V : ℝ → ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → ∀ t,
    DifferentiableAt ℝ (fun y => V y t) x ∧ DifferentiableAt ℝ (deriv fun y => V y t) x ∧
      DifferentiableAt ℝ (fun s => V x s) t ∧
      IsGreatest ((fun e => Real.log (M.ψ t) + Real.log x + M.β * Real.log (M.Ω - e) +
          M.φ * e * x * deriv (fun y => V y t) x +
          1 / 2 * M.σ ^ 2 * x ^ 2 * deriv (deriv fun y => V y t) x +
          deriv (fun s => V x s) t + (M.δ + M.δbar) * (M.Vw t - V x t)) '' Ico 0 M.Ω)
        (M.ρ * V x t)

/-- **Stationary density of entrepreneurial human capital.** In the model of entrepreneurs with
geometric Brownian productivity, take a constant effort $e$ and write $\mu = \varphi e$. Creative
destruction passes the human capital to the successor, and exogenous destruction replaces the
entrepreneur by one with the minimum human capital $x_0$, which is also a reflecting barrier. A
*stationary density* of human capital is a nonnegative function $f$ on $(x_0, \infty)$ that is
twice continuously differentiable there, is integrable with total mass $1$, satisfies the
stationary forward equation
$$0 = -\bar\delta f(x) - \frac{d}{dx}\bigl[\mu x f(x)\bigr]
  + \frac12 \frac{d^2}{dx^2}\bigl[\sigma^2 x^2 f(x)\bigr] \qquad (x > x_0),$$
and whose probability flux $J(x) = \mu x f(x) - \tfrac12 \frac{d}{dx}[\sigma^2 x^2 f(x)]$ tends
to $\bar\delta$ as $x \to x_0^+$.

Source: introduced here, for the stationary distribution of C. I. Jones and J. Kim, "A
Schumpeterian Model of Top Income Inequality", *Journal of Political Economy* 126(5) (2018),
1785–1826 (read in the published article as posted by C. I. Jones), Section IV.B, (15)
(p. 1800), which is stated there as the limit of the solution of the forward equation (14),
without the flux condition at $x_0$. -/
def IsStationaryDensity (e : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioi M.x₀, 0 ≤ f x) ∧ ContDiffOn ℝ 2 f (Ioi M.x₀) ∧ IntegrableOn f (Ioi M.x₀) ∧
    ∫ x in Ioi M.x₀, f x = 1 ∧
    (∀ x ∈ Ioi M.x₀, 0 = -M.δbar * f x - deriv (fun y => M.φ * e * y * f y) x +
      1 / 2 * deriv (deriv fun y => M.σ ^ 2 * y ^ 2 * f y) x) ∧
    Tendsto (fun x => M.φ * e * x * f x - 1 / 2 * deriv (fun y => M.σ ^ 2 * y ^ 2 * f y) x)
      (𝓝[>] M.x₀) (𝓝 M.δbar)

/-- **Power-law inequality.** In the model of entrepreneurs with geometric Brownian productivity,
a density $f$ of human capital on $(x_0, \infty)$ has *power-law inequality* $\eta = 1/\xi$ when
its tail is Pareto with exponent $\xi$:
$$\mathbb P(x > y) = \int_y^\infty f(x)\, dx = \Bigl(\frac{y}{x_0}\Bigr)^{-\xi}
  \qquad (y \ge x_0).$$

Source: C. I. Jones and J. Kim, "A Schumpeterian Model of Top Income Inequality", *Journal of
Political Economy* 126(5) (2018), 1785–1826 (read in the published article as posted by
C. I. Jones), Section II.A, (1) (p. 1791), and Section II.B, (2) (p. 1793), with Section IV.B,
Proposition 2 (p. 1801), for the income distribution of the model. -/
def IsPowerLawInequality (f : ℝ → ℝ) (η : ℝ) : Prop :=
  ∃ ξ : ℝ, (∀ y, M.x₀ ≤ y → ∫ x in Ioi y, f x = (y / M.x₀) ^ (-ξ)) ∧ η = 1 / ξ

-- The drift `μ̃ = φ e - σ²/2` of the logarithm of human capital with constant effort `e`.
noncomputable def logDrift (e : ℝ) : ℝ := M.φ * e - M.σ ^ 2 / 2

-- The Pareto exponent `ξ* = -μ̃/σ² + √(μ̃²/σ⁴ + 2δ̄/σ²)`.
noncomputable def paretoExponent (e : ℝ) : ℝ :=
  -(M.logDrift e / M.σ ^ 2) + Real.sqrt ((M.logDrift e) ^ 2 / M.σ ^ 4 + 2 * M.δbar / M.σ ^ 2)

-- The exponent solves `σ² ξ² / 2 + μ̃ ξ - δ̄ = 0`.
theorem paretoExponent_quadratic (e : ℝ) :
    M.σ ^ 2 / 2 * M.paretoExponent e ^ 2 + M.logDrift e * M.paretoExponent e = M.δbar := by
  have hσ : M.σ ≠ 0 := M.σ_pos.ne'
  set a := M.logDrift e / M.σ ^ 2 with ha
  have hδ := M.δbar_pos
  have harg : 0 ≤ a ^ 2 + 2 * M.δbar / M.σ ^ 2 := by positivity
  have hs := Real.sq_sqrt harg
  have key : M.paretoExponent e = -a + Real.sqrt (a ^ 2 + 2 * M.δbar / M.σ ^ 2) := by
    rw [paretoExponent, ha, div_pow, show M.σ ^ 4 = (M.σ ^ 2) ^ 2 by ring]
  have hμ : M.logDrift e = a * M.σ ^ 2 := by
    rw [ha]
    field_simp
  have hc : M.σ ^ 2 / 2 * (2 * M.δbar / M.σ ^ 2) = M.δbar := by
    field_simp
  rw [key, hμ]
  linear_combination (M.σ ^ 2 / 2) * hs + hc

-- The exponent is positive.
theorem paretoExponent_pos (e : ℝ) : 0 < M.paretoExponent e := by
  have hσ : 0 < M.σ ^ 2 := pow_pos M.σ_pos 2
  have hlt : M.logDrift e / M.σ ^ 2 <
      Real.sqrt ((M.logDrift e) ^ 2 / M.σ ^ 4 + 2 * M.δbar / M.σ ^ 2) := by
    have h4 : M.σ ^ 4 = (M.σ ^ 2) ^ 2 := by ring
    calc M.logDrift e / M.σ ^ 2 ≤ |M.logDrift e / M.σ ^ 2| := le_abs_self _
      _ = Real.sqrt ((M.logDrift e / M.σ ^ 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ < Real.sqrt ((M.logDrift e) ^ 2 / M.σ ^ 4 + 2 * M.δbar / M.σ ^ 2) := by
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        rw [div_pow, h4]
        have := M.δbar_pos
        have : 0 < 2 * M.δbar / M.σ ^ 2 := by positivity
        linarith
  unfold paretoExponent
  linarith


/-! ### The Pareto density is stationary -/

section Pareto

variable {ξ : ℝ}

-- Beyond `x₀`, `a y f(y)` is `a C y^(-ξ)` for the Pareto density `f` and `C = ξ x₀^ξ`.
private theorem mul_paretoPDFReal_eventuallyEq (a : ℝ) {z : ℝ} (hz : M.x₀ < z) :
    (fun y => a * y * paretoPDFReal M.x₀ ξ y) =ᶠ[𝓝 z]
      fun y => a * (ξ * M.x₀ ^ ξ) * y ^ (-ξ) := by
  filter_upwards [Ioi_mem_nhds hz] with y hy
  have hy0 : 0 < y := M.x₀_pos.trans hy
  have h : y ^ (-ξ) = y * y ^ (-(ξ + 1)) := by
    rw [show -ξ = 1 + -(ξ + 1) by ring, Real.rpow_add hy0, Real.rpow_one]
  simp only [paretoPDFReal, le_of_lt hy, ite_true, h]
  ring

-- Beyond `x₀`, `b y² f(y)` is `b C y^(1 - ξ)` for the Pareto density `f` and `C = ξ x₀^ξ`.
private theorem sq_mul_paretoPDFReal_eventuallyEq (b : ℝ) {z : ℝ} (hz : M.x₀ < z) :
    (fun y => b * y ^ 2 * paretoPDFReal M.x₀ ξ y) =ᶠ[𝓝 z]
      fun y => b * (ξ * M.x₀ ^ ξ) * y ^ (1 - ξ) := by
  filter_upwards [Ioi_mem_nhds hz] with y hy
  have hy0 : 0 < y := M.x₀_pos.trans hy
  have h : y ^ (1 - ξ) = y ^ 2 * y ^ (-(ξ + 1)) := by
    rw [show 1 - ξ = 2 + -(ξ + 1) by ring, Real.rpow_add hy0, Real.rpow_two]
  simp only [paretoPDFReal, le_of_lt hy, ite_true, h]
  ring

private theorem deriv_mul_paretoPDFReal (a : ℝ) {z : ℝ} (hz : M.x₀ < z) :
    deriv (fun y => a * y * paretoPDFReal M.x₀ ξ y) z =
      a * (ξ * M.x₀ ^ ξ) * (-ξ * z ^ (-ξ - 1)) := by
  rw [(M.mul_paretoPDFReal_eventuallyEq a hz).deriv_eq]
  exact ((Real.hasDerivAt_rpow_const (Or.inl (M.x₀_pos.trans hz).ne')).const_mul _).deriv

private theorem deriv_sq_mul_paretoPDFReal (b : ℝ) {z : ℝ} (hz : M.x₀ < z) :
    deriv (fun y => b * y ^ 2 * paretoPDFReal M.x₀ ξ y) z =
      b * (ξ * M.x₀ ^ ξ) * ((1 - ξ) * z ^ (-ξ)) := by
  rw [(M.sq_mul_paretoPDFReal_eventuallyEq b hz).deriv_eq,
    ((Real.hasDerivAt_rpow_const (Or.inl (M.x₀_pos.trans hz).ne')).const_mul _).deriv,
    show 1 - ξ - 1 = -ξ by ring]

private theorem deriv_deriv_sq_mul_paretoPDFReal (b : ℝ) {z : ℝ} (hz : M.x₀ < z) :
    deriv (deriv fun y => b * y ^ 2 * paretoPDFReal M.x₀ ξ y) z =
      b * (ξ * M.x₀ ^ ξ) * ((1 - ξ) * (-ξ * z ^ (-ξ - 1))) := by
  have hev : (deriv fun y => b * y ^ 2 * paretoPDFReal M.x₀ ξ y) =ᶠ[𝓝 z]
      fun y => b * (ξ * M.x₀ ^ ξ) * (1 - ξ) * y ^ (-ξ) := by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    rw [M.deriv_sq_mul_paretoPDFReal b hy]
    ring
  rw [hev.deriv_eq,
    ((Real.hasDerivAt_rpow_const (Or.inl (M.x₀_pos.trans hz).ne')).const_mul _).deriv]
  ring

end Pareto

/-- **The stationary income distribution is Pareto.** In the model of entrepreneurs with geometric
Brownian productivity, take a constant effort $e$, write $\mu = \varphi e$ and
$\tilde\mu = \mu - \tfrac12 \sigma^2$, and let
$$\xi^* = -\frac{\tilde\mu}{\sigma^2} + \sqrt{\frac{\tilde\mu^2}{\sigma^4}
  + \frac{2 \bar\delta}{\sigma^2}}.$$
Then $\xi^* > 0$; the density $f(x) = \xi^* x_0^{\xi^*} x^{-\xi^* - 1}$ on $(x_0, \infty)$ is a
stationary density of human capital; its tail is
$$\mathbb P(x > y) = \int_y^\infty f(x)\, dx = \Bigl(\frac{y}{x_0}\Bigr)^{-\xi^*}
  \qquad (y \ge x_0);$$
and its power-law inequality is $\eta^* = 1/\xi^*$.

Source: derived here, for Proposition 2 of C. I. Jones and J. Kim, "A Schumpeterian Model of Top
Income Inequality", *Journal of Political Economy* 126(5) (2018), 1785–1826 (read in the published
article as posted by C. I. Jones), Section IV.B, (16) and (17) (p. 1801), which is stated there for
the stationary distribution of (15), without the flux condition at $x_0$. -/
theorem paretoPDFReal_isStationaryDensity (e : ℝ) :
    0 < M.paretoExponent e ∧
      M.IsStationaryDensity e (paretoPDFReal M.x₀ (M.paretoExponent e)) ∧
      (∀ y, M.x₀ ≤ y → ∫ x in Ioi y, paretoPDFReal M.x₀ (M.paretoExponent e) x =
        (y / M.x₀) ^ (-M.paretoExponent e)) ∧
      M.IsPowerLawInequality (paretoPDFReal M.x₀ (M.paretoExponent e))
        (1 / M.paretoExponent e) := by
  set ξ := M.paretoExponent e with hξdef
  have hξ : 0 < ξ := M.paretoExponent_pos e
  have hx₀ := M.x₀_pos
  have hquad := M.paretoExponent_quadratic e
  rw [← hξdef] at hquad
  have htail : ∀ y, M.x₀ ≤ y → ∫ x in Ioi y, paretoPDFReal M.x₀ ξ x = (y / M.x₀) ^ (-ξ) :=
    fun y hy => integral_Ioi_paretoPDFReal hx₀ hξ hy
  refine ⟨hξ, ⟨fun x _ => paretoPDFReal_nonneg hx₀.le hξ.le x, ?_,
    (integrable_paretoPDFReal hx₀ hξ).integrableOn, ?_, fun x hx => ?_, ?_⟩, htail,
    ⟨ξ, htail, rfl⟩⟩
  · intro x hx
    have hx0 : x ≠ 0 := (hx₀.trans hx).ne'
    have hev : paretoPDFReal M.x₀ ξ =ᶠ[𝓝 x] fun y => ξ * M.x₀ ^ ξ * y ^ (-(ξ + 1)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [paretoPDFReal, le_of_lt hy]
    exact ((contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx0)).congr_of_eventuallyEq
      hev).contDiffWithinAt
  · rw [htail M.x₀ le_rfl, div_self hx₀.ne', Real.one_rpow]
  · have hx' : M.x₀ < x := hx
    rw [M.deriv_mul_paretoPDFReal _ hx', M.deriv_deriv_sq_mul_paretoPDFReal _ hx']
    simp only [paretoPDFReal, le_of_lt hx', ite_true]
    rw [show -(ξ + 1) = -ξ - 1 by ring]
    have hl : M.logDrift e = M.φ * e - M.σ ^ 2 / 2 := rfl
    rw [hl] at hquad
    linear_combination (-(ξ * M.x₀ ^ ξ * x ^ (-ξ - 1))) * hquad
  · have hev : (fun x => M.φ * e * x * paretoPDFReal M.x₀ ξ x -
        1 / 2 * deriv (fun y => M.σ ^ 2 * y ^ 2 * paretoPDFReal M.x₀ ξ y) x) =ᶠ[𝓝[>] M.x₀]
        fun x => ξ * M.x₀ ^ ξ * (M.logDrift e + M.σ ^ 2 / 2 * ξ) * x ^ (-ξ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : M.x₀ < x := hx
      have h1 := (M.mul_paretoPDFReal_eventuallyEq (ξ := ξ) (M.φ * e) hx').eq_of_nhds
      rw [h1, M.deriv_sq_mul_paretoPDFReal _ hx', logDrift]
      ring
    refine Tendsto.congr' hev.symm ?_
    have hcont : ContinuousAt
        (fun x => ξ * M.x₀ ^ ξ * (M.logDrift e + M.σ ^ 2 / 2 * ξ) * x ^ (-ξ)) M.x₀ :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hx₀.ne'))
    have hval : ξ * M.x₀ ^ ξ * (M.logDrift e + M.σ ^ 2 / 2 * ξ) * M.x₀ ^ (-ξ) = M.δbar := by
      have h1 : M.x₀ ^ ξ * M.x₀ ^ (-ξ) = 1 := by
        rw [Real.rpow_neg hx₀.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx₀ ξ).ne']
      linear_combination (ξ * (M.logDrift e + M.σ ^ 2 / 2 * ξ)) * h1 + hquad
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

end Entrepreneurs

end Domains.Economics.Inequality.JonesKim
