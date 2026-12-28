/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Continuous-time portfolio choice, forward rates and insider trading

Merton's portfolio rules, the Heath–Jarrow–Morton drift condition and Kyle's linear equilibrium.
-/

set_option autoImplicit false

namespace WantedExt.Economics.ContinuousTimePortfolioMicrostructureWanted

open MeasureTheory

-- Bookkeeping for this module: `∫_[a,b] g(s) ds` for Lebesgue measure.
private noncomputable def timeInt (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ s, g s ∂((volume : Measure ℝ).restrict (Set.Icc a b))

-- `W` is a `d`-dimensional standard `F`-Brownian motion on `[0, τ]` under `P`: `W 0 = 0`,
-- continuous adapted paths, increments `v · (W t - W s) ~ N(0, (t - s)|v|²)` independent of
-- `F s` for `0 ≤ s ≤ t ≤ τ`.
private def IsBrownianMotionOn {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (F : Filtration ℝ mΩ) (W : ℝ → Ω → Fin d → ℝ) (tau : ℝ) : Prop :=
  (∀ ω, W 0 ω = 0) ∧ (∀ ω, Continuous fun t => W t ω) ∧
  (∀ t, @Measurable Ω (Fin d → ℝ) (F t) _ (W t)) ∧
  (∀ s t, 0 ≤ s → s ≤ t → t ≤ tau → ∀ v : Fin d → ℝ,
    P.map (fun ω => ∑ i, v i * (W t ω i - W s ω i)) =
      ProbabilityTheory.gaussianReal 0 ((t - s) * ∑ i, v i ^ 2).toNNReal) ∧
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ tau → ∀ A, @MeasurableSet Ω (F s) A →
    ∀ B : Set (Fin d → ℝ), MeasurableSet B → P (A ∩ (fun ω => W t ω - W s ω) ⁻¹' B) =
      P A * P ((fun ω => W t ω - W s ω) ⁻¹' B)

-- `W` is a standard `F`-Brownian motion on `[0, ∞)`.
private def IsBrownianMotion {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (F : Filtration ℝ mΩ) (W : ℝ → Ω → Fin d → ℝ) : Prop :=
  ∀ tau : ℝ, IsBrownianMotionOn P F W tau

-- Progressive measurability with respect to `F`: for every `t ≥ 0`, `(s, ω) ↦ X s ω` is
-- `ℬ([0, t]) ⊗ F t`-measurable on `[0, t] × Ω`.
private def ProgMeasurable {Ω β : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace β]
    (F : Filtration ℝ mΩ) (X : ℝ → Ω → β) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    @Measurable (Set.Icc (0 : ℝ) t × Ω) β (@Prod.instMeasurableSpace _ _ _ (F t)) _
      (fun p => X p.1.1 p.2)

-- A filtered probability space with Brownian motion `W` and a stochastic integral
-- `stochInt H t = ∫_0^t H dW`, fixed by its value on simple integrands, the isometry,
-- continuity in probability, adaptedness and path continuity.
private structure ItoSetup (Ω : Type*) [mΩ : MeasurableSpace Ω] (d : ℕ) where
  P : Measure Ω
  isProb : IsProbabilityMeasure P
  F : Filtration ℝ mΩ
  W : ℝ → Ω → Fin d → ℝ
  isBM : IsBrownianMotion P F W
  stochInt : (ℝ → Ω → Fin d → ℝ) → ℝ → Ω → ℝ
  simple : ∀ (n : ℕ) (τ : ℕ → ℝ) (ξ : ℕ → Ω → Fin d → ℝ), 0 ≤ τ 0 → Monotone τ →
    (∀ k, @Measurable Ω (Fin d → ℝ) (F (τ k)) _ (ξ k)) → (∀ k, ∃ C, ∀ ω i, |ξ k ω i| ≤ C) →
    ∀ t ω, stochInt (fun s ω' i => ∑ k ∈ Finset.range n,
        (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ => ξ k ω' i) s) t ω =
      ∑ k ∈ Finset.range n, ∑ i, ξ k ω i * (W (min (τ (k + 1)) t) ω i - W (min (τ k) t) ω i)
  isometry : ∀ H K : ℝ → Ω → Fin d → ℝ, ProgMeasurable F H → ProgMeasurable F K →
    ∀ t, 0 ≤ t →
    (∀ᵐ ω ∂P, Integrable (fun s => ∑ i, H s ω i ^ 2)
      ((volume : Measure ℝ).restrict (Set.Icc 0 t))) →
    (∀ᵐ ω ∂P, Integrable (fun s => ∑ i, K s ω i ^ 2)
      ((volume : Measure ℝ).restrict (Set.Icc 0 t))) →
    Integrable (fun ω => timeInt 0 t fun s => ∑ i, H s ω i ^ 2) P →
    Integrable (fun ω => timeInt 0 t fun s => ∑ i, K s ω i ^ 2) P →
    ∫ ω, (stochInt H t ω - stochInt K t ω) ^ 2 ∂P =
      ∫ ω, timeInt 0 t (fun s => ∑ i, (H s ω i - K s ω i) ^ 2) ∂P
  probCont : ∀ (Hs : ℕ → ℝ → Ω → Fin d → ℝ) (H : ℝ → Ω → Fin d → ℝ),
    (∀ n, ProgMeasurable F (Hs n)) → ProgMeasurable F H → ∀ t, 0 ≤ t →
    (∀ n, ∀ᵐ ω ∂P, Integrable (fun s => ∑ i, Hs n s ω i ^ 2)
      ((volume : Measure ℝ).restrict (Set.Icc 0 t))) →
    (∀ᵐ ω ∂P, Integrable (fun s => ∑ i, H s ω i ^ 2)
      ((volume : Measure ℝ).restrict (Set.Icc 0 t))) →
    (∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤
      ∫⁻ s, ENNReal.ofReal (∑ i, (Hs n s ω i - H s ω i) ^ 2)
        ∂((volume : Measure ℝ).restrict (Set.Icc 0 t))}) Filter.atTop (nhds 0)) →
    ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n => P {ω | ε ≤
      |stochInt (Hs n) t ω - stochInt H t ω|}) Filter.atTop (nhds 0)

  stochInt_cont : ∀ H : ℝ → Ω → Fin d → ℝ, ProgMeasurable F H →
    (∀ t, 0 ≤ t → ∀ᵐ ω ∂P, Integrable (fun s => ∑ i, H s ω i ^ 2)
      ((volume : Measure ℝ).restrict (Set.Icc 0 t))) →
    (∀ t, 0 ≤ t → @Measurable Ω ℝ (F t) _ (stochInt H t)) ∧
      ∀ᵐ ω ∂P, ContinuousOn (fun t => stochInt H t ω) (Set.Ici 0)

-- Merton market: rate `r`, drifts `μ`, invertible volatility `σ`.
private structure MertonMarket (d : ℕ) where
  r : ℝ
  mu : Fin d → ℝ
  sigma : Matrix (Fin d) (Fin d) ℝ
  sigma_inv : IsUnit sigma.det

-- `v = Σ⁻¹ (μ - r 1)`, stated as `Σ v = μ - r 1` with `Σ i j = ∑ k, σ i k σ j k`.
private def IsMertonDirection {d : ℕ} (M : MertonMarket d) (v : Fin d → ℝ) : Prop :=
  ∀ i, ∑ j, (∑ k, M.sigma i k * M.sigma j k) * v j = M.mu i - M.r

-- `ν = (δ - (1 - γ)(r + θ²/(2γ)))/γ` with `θ² = (μ - r1) · v`.
private noncomputable def mertonRate {d : ℕ} (M : MertonMarket d) (v : Fin d → ℝ)
    (γ δ : ℝ) : ℝ :=
  (δ - (1 - γ) * (M.r + (∑ i, (M.mu i - M.r) * v i) / (2 * γ))) / γ

-- Value `ν^(-γ) x^(1-γ)/(1-γ)` for `γ ≠ 1` and `log(δx)/δ + (r + θ²/2 - δ)/δ²` for `γ = 1`.
private noncomputable def mertonValue {d : ℕ} (M : MertonMarket d) (v : Fin d → ℝ)
    (γ δ x : ℝ) : ℝ :=
  if γ = 1 then Real.log (δ * x) / δ + (M.r + (∑ i, (M.mu i - M.r) * v i) / 2 - δ) / δ ^ 2
  else mertonRate M v γ δ ^ (-γ) * x ^ (1 - γ) / (1 - γ)

-- CRRA utility: `c^(1-γ)/(1-γ)` for `γ ≠ 1`, `log c` for `γ = 1`.
private noncomputable def crra (γ c : ℝ) : ℝ :=
  if γ = 1 then Real.log c else c ^ (1 - γ) / (1 - γ)

-- Admissible policy on `[0, T]` from wealth `x`: progressive `c`, `π`, `X`, continuous wealth,
-- `c > 0` and `X > 0` on `[0, T)`, `X T ≥ 0`, `∫_0^T (c + |π|²) < ∞` a.s., and a.s.
-- simultaneously for `t ∈ [0, T]` the self-financing equation.
private def IsAdmissibleOn {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (B : ItoSetup Ω d)
    (M : MertonMarket d) (x T : ℝ) (c : ℝ → Ω → ℝ) (π : ℝ → Ω → Fin d → ℝ)
    (X : ℝ → Ω → ℝ) : Prop :=
  ProgMeasurable B.F c ∧ ProgMeasurable B.F π ∧ ProgMeasurable B.F X ∧
  (∀ ω, ContinuousOn (fun t => X t ω) (Set.Icc 0 T)) ∧
  (∀ t, 0 ≤ t → t < T → ∀ ω, 0 < c t ω ∧ 0 < X t ω) ∧ (∀ ω, 0 ≤ X T ω) ∧
  (∀ᵐ ω ∂B.P, Integrable (fun s => c s ω + ∑ i, π s ω i ^ 2)
    ((volume : Measure ℝ).restrict (Set.Icc 0 T))) ∧
  ∀ᵐ ω ∂B.P, ∀ t ∈ Set.Icc 0 T, X t ω = x +
    timeInt 0 t (fun s => M.r * X s ω + ∑ i, π s ω i * (M.mu i - M.r) - c s ω) +
    B.stochInt (fun s ω' j => ∑ i, π s ω' i * M.sigma i j) t ω

-- Path utility `∫_0^∞ e^(-δt) U(c t) dt`.
private noncomputable def pathUtilityInf (γ δ : ℝ) (c : ℝ → ℝ) : ℝ :=
  ∫ t, Real.exp (-δ * t) * crra γ (c t) ∂((volume : Measure ℝ).restrict (Set.Ici 0))

-- Finite expected infinite-horizon utility: the path integrand is integrable a.s. and
-- `ω ↦ ∫_0^∞ e^(-δt) U(c t ω) dt` is integrable.
private def HasFiniteUtilityInf {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (B : ItoSetup Ω d)
    (γ δ : ℝ) (c : ℝ → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂B.P, Integrable (fun t => Real.exp (-δ * t) * crra γ (c t ω))
    ((volume : Measure ℝ).restrict (Set.Ici 0))) ∧
  Integrable (fun ω => pathUtilityInf γ δ (fun t => c t ω)) B.P

-- Finite-horizon path utility `∫_0^T e^(-δt) U(c t) dt + e^(-δT) U_T(X T)` with bequest
-- `ε^γ x^(1-γ)/(1-γ)` (`γ ≠ 1`) or `ε log x` (`γ = 1`).
private noncomputable def pathUtilityFin (γ δ ε T : ℝ) (c X : ℝ → ℝ) : ℝ :=
  timeInt 0 T (fun t => Real.exp (-δ * t) * crra γ (c t)) + Real.exp (-δ * T) *
    (if γ = 1 then ε * Real.log (X T) else ε ^ γ * crra γ (X T))

/-- **Merton optimal consumption and portfolio rules.** Merton (1969, Sections IV and VI; not read;
unverified) states the optimal consumption and portfolio rules for one risky asset under constant
relative risk aversion, over a finite horizon with a bequest and over an infinite horizon, and
Merton (1971, Sections 5 and 6; not read; unverified) states the separation theorem for several
log-normal assets and explicit rules for utility in the HARA family. The statement to prove here:
let $(\Omega,\mathcal{F},P)$ be a probability space with a filtration
$(\mathcal{F}_t)_{t\in\mathbb{R}}$ and an $\mathbb{R}^d$-valued
process $W$ that is a standard Brownian motion for $(\mathcal{F}_t)$: $W_0=0$, every path
$t\mapsto W_t(\omega)$ is continuous, every $W_t$ is $\mathcal{F}_t$-measurable, and for
$0\le s\le t$ and $u\in\mathbb{R}^d$ the variable $u\cdot(W_t-W_s)$ has the normal law
$N\bigl(0,(t-s)|u|^2\bigr)$ and $W_t-W_s$ is independent of every event in $\mathcal{F}_s$. An
$\mathbb{R}^k$-valued process $H$ is progressively measurable if, for every $t\ge 0$,
$(s,\omega)\mapsto H_s(\omega)$ is $\mathcal{B}([0,t])\otimes\mathcal{F}_t$-measurable on
$[0,t]\times\Omega$. Let $H\mapsto\int_0^t H\cdot dW$ be a stochastic integral, an assignment of a
random variable to every $\mathbb{R}^d$-valued process $H$ and every time $t$, such that:

- for times $0\le\tau_0\le\tau_1\le\cdots$ and bounded $\mathcal{F}_{\tau_k}$-measurable
  $\xi_k\colon\Omega\to\mathbb{R}^d$, the integrand
  $H_s=\sum_{k\lt n}\xi_k\mathbf{1}_{(\tau_k,\tau_{k+1}]}(s)$ has
  $\int_0^t H\cdot dW=\sum_{k\lt n}\xi_k\cdot(W_{\tau_{k+1}\wedge t}-W_{\tau_k\wedge t})$ for every
  $t$ and every $\omega$;
- for progressively measurable $H,K$ and $t\ge 0$ with $\int_0^t|H_s|^2\,ds$ and
  $\int_0^t|K_s|^2\,ds$ finite almost surely and $P$-integrable,
  $E\bigl[\bigl(\int_0^t H\cdot dW-\int_0^t K\cdot dW\bigr)^2\bigr]=E\int_0^t|H_s-K_s|^2\,ds$;
- for progressively measurable $H^1,H^2,\dots,H$ and $t\ge 0$ with every $\int_0^t|H^n_s|^2\,ds$
  and $\int_0^t|H_s|^2\,ds$ finite almost surely, if $\int_0^t|H^n_s-H_s|^2\,ds\to 0$ in
  probability then $\int_0^t H^n\cdot dW\to\int_0^t H\cdot dW$ in probability;
- for progressively measurable $H$ with $\int_0^t|H_s|^2\,ds\lt\infty$ almost surely for every
  $t\ge 0$, every $\int_0^t H\cdot dW$ with $t\ge 0$ is $\mathcal{F}_t$-measurable, and almost
  surely $t\mapsto\int_0^t H\cdot dW$ is continuous on $[0,\infty)$.

Let $r\in\mathbb{R}$, $\mu\in\mathbb{R}^d$, let $\sigma$ be an invertible real $d\times d$ matrix,
$\Sigma=\sigma\sigma^{\top}$ and $\mathbf{1}=(1,\dots,1)$, and let $v\in\mathbb{R}^d$ satisfy
$\Sigma v=\mu-r\mathbf{1}$. Write $\theta^2=(\mu-r\mathbf{1})\cdot v$. Let $\gamma\gt 0$,
$\delta\gt 0$ and $x\gt 0$, and let $U(c)=c^{1-\gamma}/(1-\gamma)$ for $\gamma\ne 1$ and
$U(c)=\log c$ for $\gamma=1$. For $T\ge 0$, a triple $(c,\pi,X)$ of a real process $c$, an
$\mathbb{R}^d$-valued process $\pi$ and a real process $X$ is admissible on $[0,T]$ from $x$ if
$c$, $\pi$ and $X$ are progressively measurable; every path of $X$ is continuous on $[0,T]$;
$c_t(\omega)\gt 0$ and $X_t(\omega)\gt 0$ for all $t\in[0,T)$ and all $\omega$;
$X_T(\omega)\ge 0$ for all $\omega$; almost surely $\int_0^T(c_s+|\pi_s|^2)\,ds$ exists and is
finite; and almost surely, for all $t\in[0,T]$,

$$
X_t=x+\int_0^t\bigl(rX_s+\pi_s\cdot(\mu-r\mathbf{1})-c_s\bigr)\,ds
+\int_0^t(\sigma^{\top}\pi)\cdot dW.
$$

1. (Infinite horizon.) Let $\nu=\bigl(\delta-(1-\gamma)(r+\theta^2/(2\gamma))\bigr)/\gamma$ and
   suppose $\nu\gt 0$. Let $V(x)=\nu^{-\gamma}x^{1-\gamma}/(1-\gamma)$ for $\gamma\ne 1$ and
   $V(x)=\log(\delta x)/\delta+(r+\theta^2/2-\delta)/\delta^2$ for $\gamma=1$. Call $c$ of finite
   expected utility if almost surely $t\mapsto e^{-\delta t}U(c_t)$ is integrable on
   $[0,\infty)$ and $\omega\mapsto\int_0^\infty e^{-\delta t}U(c_t(\omega))\,dt$ is
   $P$-integrable. Then every $(c,\pi,X)$ admissible on $[0,T]$ from $x$ for every $T\ge 0$, with
   $c$ of finite expected utility, satisfies
   $E\int_0^\infty e^{-\delta t}U(c_t)\,dt\le V(x)$; and there is a process $X$ such that
   $(\nu X,\ Xv/\gamma,\ X)$ is admissible on $[0,T]$ from $x$ for every $T\ge 0$, $\nu X$ has
   finite expected utility, and $E\int_0^\infty e^{-\delta t}U(\nu X_t)\,dt=V(x)$.
2. (Finite horizon.) Let $\varepsilon\ge 0$ and $T\gt 0$, let $U_T(y)=\varepsilon^\gamma U(y)$ for
   $\gamma\ne 1$ and $U_T(y)=\varepsilon\log y$ for $\gamma=1$, and let
   $J(c,X)=\int_0^T e^{-\delta t}U(c_t)\,dt+e^{-\delta T}U_T(X_T)$. Then there are a function
   $a\colon\mathbb{R}\to\mathbb{R}$ and a process $X$ such that $(aX,\ Xv/\gamma,\ X)$, with
   consumption $a(t)X_t$, is admissible on $[0,T]$ from $x$; $X_T\gt 0$ everywhere if
   $\varepsilon\gt 0$; almost surely $t\mapsto e^{-\delta t}U(a(t)X_t)$ is integrable on $[0,T]$;
   $J(aX,X)$ is $P$-integrable; and every $(c,\pi,Y)$ admissible on $[0,T]$ from $x$ with
   $Y_T\gt 0$ everywhere if $\varepsilon\gt 0$, with $t\mapsto e^{-\delta t}U(c_t)$ integrable on
   $[0,T]$ almost surely and with $J(c,Y)$ $P$-integrable, satisfies
   $E[J(c,Y)]\le E[J(aX,X)]$.

In both parts the risky holdings are $\pi_t=X_t\,v/\gamma$, the fractions
$\Sigma^{-1}(\mu-r\mathbf{1})/\gamma$ of wealth, in the same direction for every $\gamma$; for $d=1$
the fraction is $(\mu-r)/(\gamma\sigma^2)$.

Sources:
- Robert C. Merton, *Lifetime portfolio selection under uncertainty: the continuous-time case*,
  The Review of Economics and Statistics 51(3):247–257, 1969, https://doi.org/10.2307/1926560,
  with one risky asset: Section VI (Infinite Time Horizon), eqs. (42) and (43), for part 1, and
  Section IV (Constant Relative Risk Aversion), eqs. (28) and (29), for part 2
  (not read; unverified).
- Robert C. Merton, *Optimum consumption and portfolio rules in a continuous-time model*,
  Journal of Economic Theory 3(4):373–413, 1971, https://doi.org/10.1016/0022-0531(71)90038-x,
  Section 5, eq. (30) and Theorem II, for several log-normal risky assets, and Section 6,
  eqs. (48) and (49), for the explicit rules under HARA utility, which includes constant
  relative risk aversion (not read; unverified).
-/
public theorem_wanted merton_continuous_time_portfolio_optimization {Ω : Type*}
    [MeasurableSpace Ω] {d : ℕ} (B : ItoSetup Ω d) (M : MertonMarket d) (γ δ x : ℝ)
    (v : Fin d → ℝ) (hγ : 0 < γ) (hδ : 0 < δ) (hx : 0 < x) (hv : IsMertonDirection M v) :
    (0 < mertonRate M v γ δ →
      (∀ c π X, (∀ T, 0 ≤ T → IsAdmissibleOn B M x T c π X) → HasFiniteUtilityInf B γ δ c →
        ∫ ω, pathUtilityInf γ δ (fun t => c t ω) ∂B.P ≤ mertonValue M v γ δ x) ∧
      ∃ X, (∀ T, 0 ≤ T → IsAdmissibleOn B M x T (fun t ω => mertonRate M v γ δ * X t ω)
          (fun t ω i => v i / γ * X t ω) X) ∧
        HasFiniteUtilityInf B γ δ (fun t ω => mertonRate M v γ δ * X t ω) ∧
        ∫ ω, pathUtilityInf γ δ (fun t => mertonRate M v γ δ * X t ω) ∂B.P =
          mertonValue M v γ δ x) ∧
    ∀ ε T : ℝ, 0 ≤ ε → 0 < T →
      ∃ (a : ℝ → ℝ) (X : ℝ → Ω → ℝ),
        IsAdmissibleOn B M x T (fun t ω => a t * X t ω) (fun t ω i => v i / γ * X t ω) X ∧
        (0 < ε → ∀ ω, 0 < X T ω) ∧
        (∀ᵐ ω ∂B.P, Integrable (fun t => Real.exp (-δ * t) * crra γ (a t * X t ω))
          ((volume : Measure ℝ).restrict (Set.Icc 0 T))) ∧
        Integrable (fun ω => pathUtilityFin γ δ ε T (fun t => a t * X t ω) (fun t => X t ω))
          B.P ∧
        ∀ c π Y, IsAdmissibleOn B M x T c π Y → (0 < ε → ∀ ω, 0 < Y T ω) →
          (∀ᵐ ω ∂B.P, Integrable (fun t => Real.exp (-δ * t) * crra γ (c t ω))
            ((volume : Measure ℝ).restrict (Set.Icc 0 T))) →
          Integrable (fun ω => pathUtilityFin γ δ ε T (fun t => c t ω) (fun t => Y t ω)) B.P →
          ∫ ω, pathUtilityFin γ δ ε T (fun t => c t ω) (fun t => Y t ω) ∂B.P ≤
            ∫ ω, pathUtilityFin γ δ ε T (fun t => a t * X t ω) (fun t => X t ω) ∂B.P

-- Forward-rate model `f t T = f(0,T) + ∫_0^t α(s,T) ds + ∫_0^t σ_f(s,T) dW` on `[0, τ]`, with
-- `f` jointly measurable and adapted, `α`, `σ_f` bounded, progressive and continuous in `T`.
private structure ForwardRateModel {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ItoSetup Ω d) where
  tau : ℝ
  tau_nonneg : 0 ≤ tau
  f0 : ℝ → ℝ
  f0_cont : Continuous f0
  alpha : ℝ → ℝ → Ω → ℝ
  sigmaF : ℝ → ℝ → Ω → Fin d → ℝ
  f : ℝ → ℝ → Ω → ℝ
  f_meas : Measurable (fun p : ℝ × ℝ × Ω => f p.1 p.2.1 p.2.2)
  f_adapted : ∀ t T, @Measurable Ω ℝ (B.F t) _ (f t T)
  alpha_bdd : ∃ C, ∀ t T ω, |alpha t T ω| ≤ C
  sigmaF_bdd : ∃ C, ∀ t T ω i, |sigmaF t T ω i| ≤ C
  alpha_cont : ∀ t ω, Continuous fun T => alpha t T ω
  sigmaF_cont : ∀ t ω, Continuous fun T => sigmaF t T ω
  alpha_prog : ∀ T, ProgMeasurable B.F (fun t => alpha t T)
  sigmaF_prog : ∀ T, ProgMeasurable B.F (fun t => sigmaF t T)
  f_eq : ∀ T ∈ Set.Icc 0 tau, ∀ᵐ ω ∂B.P, ∀ t ∈ Set.Icc 0 T, f t T ω =
    f0 T + timeInt 0 t (fun s => alpha s T ω) + B.stochInt (fun s => sigmaF s T) t ω

-- Discounted bond price `p(t,T)/B(t)` with `p(t,T) = exp(-∫_t^T f(t,u) du)` and
-- `B(t) = exp(∫_0^t f(s,s) ds)`.
private noncomputable def discBond {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {B : ItoSetup Ω d}
    (m : ForwardRateModel B) (t T : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-timeInt t T (fun u => m.f t u ω)) / Real.exp (timeInt 0 t (fun s => m.f s s ω))

-- `Q` with `dQ/dP = exp(∫_0^τ φ·dW - ½∫_0^τ|φ|²)`.
private noncomputable def girsanovMeasure {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ItoSetup Ω d) (φ : ℝ → Ω → Fin d → ℝ) (tau : ℝ) : Measure Ω :=
  B.P.withDensity fun ω => ENNReal.ofReal (Real.exp
    (B.stochInt φ tau ω - timeInt 0 tau (fun u => ∑ i, φ u ω i ^ 2) / 2))

/-- **Heath–Jarrow–Morton drift condition.** Heath, Jarrow and Morton (1992, Proposition 1; not
read; unverified) state that, under an equivalent martingale measure, the drifts of the forward
rates are determined by their volatilities. The statement to prove here: let
$(\Omega,\mathcal{F},P)$, the filtration $(\mathcal{F}_t)_{t\in\mathbb{R}}$, the
$\mathbb{R}^d$-valued standard Brownian motion $W$ and the
stochastic integral $H\mapsto\int_0^t H\cdot dW$ be as follows. $W_0=0$, every path of $W$ is
continuous, every $W_t$ is $\mathcal{F}_t$-measurable, and for $0\le s\le t$ and
$u\in\mathbb{R}^d$ the variable $u\cdot(W_t-W_s)$ has law $N\bigl(0,(t-s)|u|^2\bigr)$ and
$W_t-W_s$ is independent of $\mathcal{F}_s$. A process $H$ is progressively measurable if for
every $t\ge 0$ the map $(s,\omega)\mapsto H_s(\omega)$ is
$\mathcal{B}([0,t])\otimes\mathcal{F}_t$-measurable on $[0,t]\times\Omega$. The stochastic integral
assigns a random variable to every $\mathbb{R}^d$-valued process and every time and satisfies:
on simple integrands $\sum_{k\lt n}\xi_k\mathbf{1}_{(\tau_k,\tau_{k+1}]}$ with
$0\le\tau_0\le\tau_1\le\cdots$ and bounded $\mathcal{F}_{\tau_k}$-measurable $\xi_k$ it equals
$\sum_{k\lt n}\xi_k\cdot(W_{\tau_{k+1}\wedge t}-W_{\tau_k\wedge t})$ for every $t$ and $\omega$;
for progressively measurable $H,K$ and $t\ge 0$ with $\int_0^t|H|^2$ and $\int_0^t|K|^2$ finite
almost surely and $P$-integrable,
$E\bigl[\bigl(\int_0^tH\cdot dW-\int_0^tK\cdot dW\bigr)^2\bigr]=E\int_0^t|H_s-K_s|^2\,ds$; for
progressively measurable $H^n,H$ with almost surely finite $\int_0^t|H^n|^2$ and
$\int_0^t|H|^2$, convergence of $\int_0^t|H^n_s-H_s|^2\,ds$ to $0$ in probability implies
convergence of $\int_0^tH^n\cdot dW$ to $\int_0^tH\cdot dW$ in probability; and for
progressively measurable $H$ with $\int_0^t|H|^2\lt\infty$ almost surely for all $t\ge 0$, each
$\int_0^tH\cdot dW$ with $t\ge 0$ is $\mathcal{F}_t$-measurable and almost surely
$t\mapsto\int_0^tH\cdot dW$ is continuous on $[0,\infty)$.

A forward-rate model on $[0,\tau]$, $\tau\ge 0$, consists of a continuous initial curve
$f_0\colon\mathbb{R}\to\mathbb{R}$, a real drift $\alpha(t,T,\omega)$, an $\mathbb{R}^d$-valued
volatility $\sigma_f(t,T,\omega)$ and forward rates $f(t,T,\omega)$ such that $f$ is jointly
measurable in $(t,T,\omega)$ and every $f(t,T)$ is $\mathcal{F}_t$-measurable; $\alpha$ and every
component of $\sigma_f$ are bounded by a constant; $T\mapsto\alpha(t,T,\omega)$ and
$T\mapsto\sigma_f(t,T,\omega)$ are continuous; for each $T$ the processes $t\mapsto\alpha(t,T)$
and $t\mapsto\sigma_f(t,T)$ are progressively measurable; and for every $T\in[0,\tau]$, almost
surely for all $t\in[0,T]$,
$f(t,T)=f_0(T)+\int_0^t\alpha(s,T)\,ds+\int_0^t\sigma_f(s,T)\cdot dW_s$. The discounted bond price
is $D(t,T)=\exp\bigl(-\int_t^Tf(t,u)\,du\bigr)/\exp\bigl(\int_0^tf(s,s)\,ds\bigr)$, and
$\sigma^*(t,T)=\int_t^T\sigma_f(t,u)\,du$.

Let $\varphi$ be a progressively measurable $\mathbb{R}^d$-valued process with every component
bounded by a constant, and let $Q$ be the measure with
$dQ/dP=\exp\bigl(\int_0^\tau\varphi\cdot dW-\frac{1}{2}\int_0^\tau|\varphi_u|^2\,du\bigr)$. Then:

1. $Q$ is a probability measure, $Q\ll P$ and $P\ll Q$;
2. the following are equivalent: (a) for every $T\in[0,\tau]$ and all $0\le s\le t\le T$,
   $D(t,T)$ is $Q$-integrable and $E_Q[D(t,T)\mid\mathcal{F}_s]=D(s,T)$ $Q$-almost surely;
   (b) the drift condition
   $\alpha(t,T)=\sigma_f(t,T)\cdot\bigl(\sigma^*(t,T)-\varphi_t\bigr)$ for all $T\in[t,\tau]$
   holds $P$-almost surely, for Lebesgue-almost every $t\in[0,\tau]$;
3. if the drift condition holds, then $W^Q_t=W_t-\int_0^t\varphi_s\,ds$ is a standard Brownian
   motion for $(\mathcal{F}_t)$ under $Q$ on $[0,\tau]$ ($W^Q_0=0$, continuous paths,
   $\mathcal{F}_t$-measurable, and for $0\le s\le t\le\tau$ Gaussian increments
   $u\cdot(W^Q_t-W^Q_s)\sim N\bigl(0,(t-s)|u|^2\bigr)$ under $Q$, independent of $\mathcal{F}_s$),
   and for every $T\in[0,\tau]$, almost surely for all $t\in[0,T]$,
   $f(t,T)=f_0(T)+\int_0^t\sigma_f(s,T)\cdot\sigma^*(s,T)\,ds+\int_0^t\sigma_f(s,T)\cdot dW_s
   -\int_0^t\sigma_f(s,T)\cdot\varphi_s\,ds$.

Source: David Heath, Robert Jarrow and Andrew Morton, *Bond pricing and the term structure of
interest rates: a new methodology for contingent claims valuation*, Econometrica 60(1):77–105,
1992, https://doi.org/10.2307/2951677, Proposition 1, for the drift condition and the dynamics
under $Q$ in clauses 2 and 3 (not read; unverified).
-/
public theorem_wanted heathJarrowMorton_drift {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ItoSetup Ω d) (m : ForwardRateModel B) (φ : ℝ → Ω → Fin d → ℝ)
    (hφ : ProgMeasurable B.F φ) (hφb : ∃ C, ∀ t ω i, |φ t ω i| ≤ C) :
    (IsProbabilityMeasure (girsanovMeasure B φ m.tau) ∧
      (girsanovMeasure B φ m.tau).AbsolutelyContinuous B.P ∧
      B.P.AbsolutelyContinuous (girsanovMeasure B φ m.tau)) ∧
    ((∀ T ∈ Set.Icc 0 m.tau, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        Integrable (discBond m t T) (girsanovMeasure B φ m.tau) ∧
        condExp (B.F s) (girsanovMeasure B φ m.tau) (discBond m t T)
          =ᵐ[girsanovMeasure B φ m.tau] discBond m s T) ↔
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Icc 0 m.tau)), ∀ᵐ ω ∂B.P,
        ∀ T ∈ Set.Icc t m.tau, m.alpha t T ω =
          ∑ i, m.sigmaF t T ω i * (timeInt t T (fun u => m.sigmaF t u ω i) - φ t ω i)) ∧
    ((∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Icc 0 m.tau)), ∀ᵐ ω ∂B.P,
        ∀ T ∈ Set.Icc t m.tau, m.alpha t T ω =
          ∑ i, m.sigmaF t T ω i * (timeInt t T (fun u => m.sigmaF t u ω i) - φ t ω i)) →
      IsBrownianMotionOn (girsanovMeasure B φ m.tau) B.F
        (fun t ω i => B.W t ω i - timeInt 0 t (fun s => φ s ω i)) m.tau ∧
      ∀ T ∈ Set.Icc 0 m.tau, ∀ᵐ ω ∂B.P, ∀ t ∈ Set.Icc 0 T, m.f t T ω = m.f0 T +
        timeInt 0 t (fun s => ∑ i, m.sigmaF s T ω i *
          timeInt s T (fun u => m.sigmaF s u ω i)) +
        B.stochInt (fun s => m.sigmaF s T) t ω -
        timeInt 0 t (fun s => ∑ i, m.sigmaF s T ω i * φ s ω i))

-- Expected insider profit `E[(v - P(x + u)) x]` for order `x` given value `v`,
-- `u ~ N(0, σ_u²)`.
private noncomputable def kyleProfit (su2 : ℝ) (P : ℝ → ℝ) (v x : ℝ) : ℝ :=
  ∫ z, (v - P (x + z)) * x ∂ProbabilityTheory.gaussianReal 0 su2.toNNReal

-- Kyle single-auction equilibrium for `v ~ N(p₀, Σ₀)` and independent `u ~ N(0, σ_u²)`:
-- integrable payoffs, `X` maximizes conditional expected profit for every `v`, and
-- `P(y) = E[v | y]`, tested against bounded measurable `h(y)`, `y = X v + u`.
private def IsKyleEquilibrium (p0 S0 su2 : ℝ) (X P : ℝ → ℝ) : Prop :=
  Measurable X ∧ Measurable P ∧
  (∀ x : ℝ, Integrable (fun z => P (x + z)) (ProbabilityTheory.gaussianReal 0 su2.toNNReal)) ∧
  Integrable (fun v : ℝ => ∫ z, |v - P (X v + z)| ∂ProbabilityTheory.gaussianReal 0 su2.toNNReal)
    (ProbabilityTheory.gaussianReal p0 S0.toNNReal) ∧
  (∀ v x, kyleProfit su2 P v x ≤ kyleProfit su2 P v (X v)) ∧
  ∀ h : ℝ → ℝ, Measurable h → (∃ C, ∀ y, |h y| ≤ C) →
    ∫ v, ∫ z, (v - P (X v + z)) * h (X v + z) ∂ProbabilityTheory.gaussianReal 0 su2.toNNReal
      ∂ProbabilityTheory.gaussianReal p0 S0.toNNReal = 0

/-- **Linear equilibrium of the Kyle single-auction model.** Kyle (1985, Section 2; not read;
unverified) states the linear equilibrium of the single-auction model with an insider, noise traders
and competitive market makers, with its price impact, the insider's expected profit and the residual
variance of the value. The statement to prove here: let $p_0\in\mathbb{R}$, $\Sigma_0\gt 0$ and
$\sigma_u^2\gt 0$. Let the liquidation value $v$ have law $N(p_0,\Sigma_0)$ and the noise order $z$
have law $N(0,\sigma_u^2)$, independent of $v$. For functions $X,P\colon\mathbb{R}\to\mathbb{R}$
(the insider's order as a function of $v$ and the price as a function of the total order flow $y$),
let $\pi(v,x)=\int(v-P(x+z))\,x\,N(0,\sigma_u^2)(dz)$ be the insider's expected profit from the
order $x$ given $v$. Call $(X,P)$ an equilibrium if $X$ and $P$ are measurable; $z\mapsto P(x+z)$ is
integrable under $N(0,\sigma_u^2)$ for every $x$;
$v\mapsto\int|v-P(X(v)+z)|\,N(0,\sigma_u^2)(dz)$ is integrable under $N(p_0,\Sigma_0)$;
$\pi(v,x)\le\pi(v,X(v))$ for all $v$ and $x$ (profit maximization); and
$\iint(v-P(X(v)+z))\,h(X(v)+z)\,N(0,\sigma_u^2)(dz)\,N(p_0,\Sigma_0)(dv)=0$ for every bounded
measurable $h\colon\mathbb{R}\to\mathbb{R}$, that is, $P(y)=E[v\mid y]$ with $y=X(v)+z$ (market
efficiency). Let $\beta=(\sigma_u^2/\Sigma_0)^{1/2}$ and
$\lambda=\frac{1}{2}(\Sigma_0/\sigma_u^2)^{1/2}$. Then:

1. for all real $a,b,m,l$, the affine pair $X(v)=a+bv$, $P(y)=m+ly$ is an equilibrium if and only
   if $b=\beta$, $l=\lambda$, $a=-\beta p_0$ and $m=p_0$;
2. for $X(v)=\beta(v-p_0)$ and $P(y)=p_0+\lambda y$, the insider's unconditional expected profit
   $\int\pi(v,X(v))\,N(p_0,\Sigma_0)(dv)$ equals $\frac{1}{2}(\Sigma_0\sigma_u^2)^{1/2}$;
3. for the same pair and every bounded measurable $h$, with $y=\beta(v-p_0)+z$,

   $$
   \iint\bigl((v-p_0-\lambda y)^2-\Sigma_0/2\bigr)\,h(y)
   \,N(0,\sigma_u^2)(dz)\,N(p_0,\Sigma_0)(dv)=0,
   $$

   that is, $\operatorname{var}(v\mid y)=\Sigma_0/2$;
4. the market depth is $1/\lambda=2(\sigma_u^2/\Sigma_0)^{1/2}$.

Source: Albert S. Kyle, *Continuous auctions and insider trading*, Econometrica
53(6):1315–1335, 1985, https://doi.org/10.2307/1913210, Section 2, for the whole statement
(not read; unverified).
-/
public theorem_wanted kyle_linear_equilibrium (p0 S0 su2 : ℝ) (hS : 0 < S0) (hs : 0 < su2) :
    (∀ a b m l : ℝ, IsKyleEquilibrium p0 S0 su2 (fun v => a + b * v) (fun y => m + l * y) ↔
      b = Real.sqrt (su2 / S0) ∧ l = Real.sqrt (S0 / su2) / 2 ∧ a = -(b * p0) ∧ m = p0) ∧
    ∫ v, kyleProfit su2 (fun y => p0 + Real.sqrt (S0 / su2) / 2 * y) v
        (Real.sqrt (su2 / S0) * (v - p0)) ∂ProbabilityTheory.gaussianReal p0 S0.toNNReal =
      Real.sqrt (S0 * su2) / 2 ∧
    (∀ h : ℝ → ℝ, Measurable h → (∃ C, ∀ y, |h y| ≤ C) →
      ∫ v, ∫ z, ((v - (p0 + Real.sqrt (S0 / su2) / 2 *
          (Real.sqrt (su2 / S0) * (v - p0) + z))) ^ 2 - S0 / 2) *
          h (Real.sqrt (su2 / S0) * (v - p0) + z)
        ∂ProbabilityTheory.gaussianReal 0 su2.toNNReal
        ∂ProbabilityTheory.gaussianReal p0 S0.toNNReal = 0) ∧
    1 / (Real.sqrt (S0 / su2) / 2) = 2 * Real.sqrt (su2 / S0)

end WantedExt.Economics.ContinuousTimePortfolioMicrostructureWanted
