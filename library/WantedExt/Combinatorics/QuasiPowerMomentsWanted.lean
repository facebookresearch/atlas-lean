/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Moments.ComplexMGF
public import MathlibExt.Combinatorics.Enumerative.AnalyticMeanVariance

/-!
# Moment estimates for quasi-powers

The two parts of `mean_variance_of_quasi_power` use different transforms of a random variable:
the moment generating function near zero and the probability generating series near one.
-/

namespace MetaMathlibExt

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics

/-- **Mean and variance of quasi-powers.** Let $X_n$ be measurable on probability spaces
$(\Omega_n,\mu_n)$ and let the real sequences $\beta_n$ and $\kappa_n$ both tend to $+\infty$.
In each transform approximation, $1+O(\kappa_n^{-1})$ means a factor $1+\delta$ with
$|\delta|\le C/|\kappa_n|$ for all sufficiently large $n$, uniformly over the stated domain.

* For real $X_n$, assume $e^{tX_n}$ is integrable for every $-r<t<r$ with a common $r>0$.
  Write $M_n(s)=\mathbb E[e^{sX_n}]$ for the resulting holomorphic extension to $|s|<r$.
  Suppose $U,V$ are holomorphic on a neighbourhood of $|s|\le r$ and
  $M_n(s)=\exp(\beta_n U(s)+V(s))(1+O(\kappa_n^{-1}))$ on $|s|<r$. Then the mean is
  $\beta_n U'(0)+V'(0)+O(\kappa_n^{-1})$ and the variance is
  $\beta_n U''(0)+V''(0)+O(\kappa_n^{-1})$.
* For $X_n$ taking values in the nonnegative integers, suppose $\sum_{k\ge 0} \mu_n(X_n=k)u^k$
  converges to $p_n(u)$ on a fixed open complex neighbourhood $D$ of $1$. Suppose $A,B,L$
  are holomorphic on $D$ with $A(1)=B(1)=1$, $\exp L=B$ on $D$ and $L(1)=0$. If
  $p_n(u)=A(u)\exp(\beta_n L(u))(1+O(\kappa_n^{-1}))$ on $D$, the mean is
  $\beta_n m(B)+m(A)+O(\kappa_n^{-1})$ and the variance is
  $\beta_n v(B)+v(A)+O(\kappa_n^{-1})$, where $m(f)=f'(1)/f(1)$ and
  $v(f)=(f''(1)+f'(1))/f(1)-m(f)^2$.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.4.2, p. 639; §IX.5,
(27) and Theorem IX.8, (28)–(29), p. 645; Lemma IX.1, (31)–(32), p. 646;
Note IX.21, p. 647)][flajolet2009analytic] (not read; unverified). -/
theorem_wanted mean_variance_of_quasi_power
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [hμ : ∀ n, IsProbabilityMeasure (μ n)]
    (β κ : ℕ → ℝ) (hβ : Tendsto β atTop atTop) (hκ : Tendsto κ atTop atTop) :
    (∀ (X : ∀ n, Ω n → ℝ) (r : ℝ) (U V : ℂ → ℂ),
      (∀ n, Measurable (X n)) → 0 < r →
      (∀ n, Set.Ioo (-r) r ⊆ integrableExpSet (X n) (μ n)) →
      AnalyticOnNhd ℂ U (Metric.closedBall 0 r) → AnalyticOnNhd ℂ V (Metric.closedBall 0 r) →
      (∃ C : ℝ, ∀ᶠ n in atTop, ∀ s ∈ Metric.ball (0 : ℂ) r,
        ∃ δ : ℂ, ‖δ‖ ≤ C * |(κ n)⁻¹| ∧
          complexMGF (X n) (μ n) s = Complex.exp ((β n : ℂ) * U s + V s) * (1 + δ)) →
      (fun n => ((∫ ω, X n ω ∂μ n : ℝ) : ℂ) - ((β n : ℂ) * deriv U 0 + deriv V 0))
        =O[atTop] (fun n => (κ n)⁻¹) ∧
      (fun n => (variance (X n) (μ n) : ℂ) -
        ((β n : ℂ) * deriv (deriv U) 0 + deriv (deriv V) 0)) =O[atTop] (fun n => (κ n)⁻¹)) ∧
    (∀ (X : ∀ n, Ω n → ℕ) (p : ℕ → ℂ → ℂ) (D : Set ℂ) (A B L : ℂ → ℂ),
      (∀ n, Measurable (X n)) → IsOpen D → 1 ∈ D →
      (∀ n, ∀ u ∈ D, HasSum (fun k => ((μ n).real (X n ⁻¹' {k}) : ℂ) * u ^ k) (p n u)) →
      AnalyticOnNhd ℂ A D → AnalyticOnNhd ℂ B D → A 1 = 1 → B 1 = 1 →
      AnalyticOnNhd ℂ L D → L 1 = 0 → (∀ u ∈ D, Complex.exp (L u) = B u) →
      (∃ C : ℝ, ∀ᶠ n in atTop, ∀ u ∈ D,
        ∃ δ : ℂ, ‖δ‖ ≤ C * |(κ n)⁻¹| ∧
          p n u = A u * Complex.exp ((β n : ℂ) * L u) * (1 + δ)) →
      (fun n => ((∫ ω, (X n ω : ℝ) ∂μ n : ℝ) : ℂ) - ((β n : ℂ) * analyticMean B + analyticMean A))
        =O[atTop] (fun n => (κ n)⁻¹) ∧
      (fun n => (variance (fun ω => (X n ω : ℝ)) (μ n) : ℂ) -
        ((β n : ℂ) * analyticVariance B + analyticVariance A)) =O[atTop] (fun n => (κ n)⁻¹))

end MetaMathlibExt
