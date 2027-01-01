/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.AbsorbedDiffusionUniqueQSDAbsorbedDiffusionUniqueQSDOfComingDownFromInfinity
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

@[expose] public section

namespace WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction

noncomputable section

/-- Existence and sharp exponential convergence to a quasi-stationary distribution
for the multidimensional absorbed diffusion under H1--H3. The dimension is positive;
the measurable family of laws is specified by its global continuous absorbed martingale
problem, with covariance $\operatorname{diag}(a_i(z_i))$ and independent Brownian
driving coordinates. The global-path convention encodes the nonexplosion of
Proposition 2.1. Initial laws are probabilities on the open orthant, and "a.e."
means Lebesgue-a.e. there.

Extinction is almost surely finite from every interior point. There are a QSD $\mu_1$,
positive rates $\lambda_1,r_1$, and $0<\varepsilon_0\le r_1$, with survival probability
$e^{-\lambda_1t}$ under $\mu_1$ at every $t\ge0$. For every compactly supported initial
probability law $\mu$, survival has positive probability at every finite time, and for
every bounded continuous $f$ and $0<\varepsilon<\varepsilon_0$,
$e^{(r_1-\varepsilon)t}|\mathbb E^\mu[f(Z_t)\mid t<T_\Gamma]-\int f\,d\mu_1|\to0$.
This per-function convergence is presented as a consequence of Theorem A of the
published article, which gives convergence in total variation (hence for each bounded
continuous $f$) and also $\int e^{\beta V}\,d\mu_1<\infty$ for some $\beta>0$.

Sharpness is stated in the supplied time-set formulation: there is one bounded continuous
$f$ such that for Lebesgue-a.e. $x$ there are measurable, unbounded sets
$K_{x,\varepsilon}\subset(0,\infty)$ for $0<\varepsilon<\varepsilon_0$,
with $K_{x,\varepsilon_2}\subset K_{x,\varepsilon_1}$ whenever
$0<\varepsilon_1<\varepsilon_2<\varepsilon_0$, and
$\lim_{\varepsilon\to0^+}\inf_{T>0}|K_{x,\varepsilon}\cap(T,T+1)|=1$.
For each such $\varepsilon$, along $K_{x,\varepsilon}$ as $t\to\infty$,
$e^{(r_1+\varepsilon)t}|\mathbb E^x[f(Z_t)\mid t<T_\Gamma]-\int f\,d\mu_1|\to\infty$.

Source: Alexandru Hening, Weiwei Qi, Zhongwei Shen and Yingfei Yi,
"Quasi-stationary distributions of multi-dimensional diffusion processes",
J. Dyn. Differ. Equ. 38 (2026), 377--435, Theorem A; arXiv:2102.05785,
Theorem A, Proposition 2.1 and Sections 3--5,
https://doi.org/10.48550/arXiv.2102.05785. -/
theorem_wanted absorbedDiffusion_quasiStationary_sharpConvergence
    (d : ℕ) (hd : 0 < d) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (hH1 : DiffusionHypotheses d a) (hH2 : DriftHypotheses d b)
    (hH3 : LyapunovHypotheses d a b V)
    (P : orthant d → Measure (Path d)) (hPmeas : Measurable P)
    (hmodel : ∀ x, IsAbsorbedDiffusionLaw d a b x (P x)) :
    (∀ x, ∀ᵐ ω ∂P x, extinctionTime d ω < ⊤) ∧
    ∃ (μ₁ : Measure (orthant d)) (lambda₁ r₁ ε₀ : ℝ),
      IsQSD d P μ₁ ∧ 0 < lambda₁ ∧ 0 < r₁ ∧ 0 < ε₀ ∧ ε₀ ≤ r₁ ∧
      (∀ t : ℝ≥0, killedLaw d P μ₁ t univ = ENNReal.ofReal (Real.exp (-lambda₁ * t))) ∧
      (∀ (μ : Measure (orthant d)), IsProbabilityMeasure μ →
        HasCompactlySupportedLaw d μ →
        (∀ t : ℝ≥0, 0 < killedLaw d P μ t univ) ∧
        ∀ f : orthant d →ᵇ ℝ,
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          Tendsto (fun t : ℝ≥0 => Real.exp ((r₁ - ε) * t) *
            |survivalExpectation d P μ f t - ∫ y, f y ∂μ₁|) atTop (𝓝 0)) ∧
      (∃ f : orthant d →ᵇ ℝ, ∀ᵐ x ∂orthantVolume d,
        ∃ K : ℝ → Set ℝ,
          (∀ ε : ℝ, 0 < ε → ε < ε₀ → MeasurableSet (K ε) ∧ K ε ⊆ Ioi 0) ∧
          (∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ < ε₂ → ε₂ < ε₀ → K ε₂ ⊆ K ε₁) ∧
          Tendsto (fun ε : ℝ => unitIntervalDensity (K ε)) (𝓝[>] 0) (𝓝 1) ∧
          (∀ ε : ℝ, 0 < ε → ε < ε₀ →
            (∀ T : ℝ, ∃ t ∈ K ε, T < t) ∧
            Tendsto (fun t : ℝ => Real.exp ((r₁ + ε) * t) *
              |survivalExpectation d P (Measure.dirac x) f t.toNNReal -
                ∫ y, f y ∂μ₁|) (atTop ⊓ Filter.principal (K ε)) atTop))

end

end WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted
