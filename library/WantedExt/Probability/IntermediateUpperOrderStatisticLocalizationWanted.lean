/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Quantile
public import MathlibExt.Probability.RegularVariation
public import MathlibExt.Probability.Statistics.Measurement.Scales
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.HasLaw

/-!
# Relative localization of an intermediate upper order statistic

A wanted statement. Take independent observations from a law on `ℝ` that has a density and whose
upper tail is regularly varying with index `-α`, `α > 0`, and satisfies the von Mises condition.
Along an intermediate sequence `k_n` (`k_n → ∞`, `k_n / n → 0`), the `(n - k_n)`-th smallest of
the first `n` observations, divided by the quantile `U(n / k_n)`, tends to `1` in probability.

The observations are the first `n` terms of one independent sequence `Y 0, Y 1, …`, so the sample
of size `n` is indexed by `Fin n`. The density hypothesis `f = F'` is read as: the law is
absolutely continuous, and the distribution function has derivative `f` at every sufficiently
large point, which is where the von Mises condition reads `f`.

## References

* [N. Gnecco, N. Meinshausen, J. Peters and S. Engelke, *Causal discovery in heavy-tailed models*
  (arXiv:1908.05097v3, Appendix B.3, (17)–(19))][gnecco2020causal]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open MathlibExt.Probability.Statistics.Measurement

namespace MathlibExt.Probability.RegularVariation

/-- **Relative localization of an intermediate upper order statistic.** Let $(\Omega, P)$ be a
probability space, let $\mu$ be a probability measure on $\mathbb{R}$ with cumulative distribution
function $F(x) = \mu((-\infty, x])$, and let $Y_0, Y_1, Y_2, \ldots$ be independent real random
variables on $\Omega$, each with law $\mu$. Assume that $\mu$ has a density, that is, $\mu$ is
absolutely continuous with respect to Lebesgue measure, and let $f : \mathbb{R} \to \mathbb{R}$ be a
function such that $F$ is differentiable at every sufficiently large $x$ with $F'(x) = f(x)$. Assume
that $F(x) < 1$ for every real $x$; that for a real number $\alpha > 0$ the function
$x \mapsto 1 - F(x)$ is regularly varying at infinity with index $-\alpha$, that is,
$1 - F(x) = x^{-\alpha} L(x)$ for all sufficiently large $x$, where $L : \mathbb{R} \to \mathbb{R}$
satisfies $L(x) > 0$ for all sufficiently large $x$ and $L(cx) / L(x) \to 1$ as $x \to \infty$ for
every real $c > 0$; and that the von Mises condition

$$\lim_{x \to \infty} \frac{x f(x)}{1 - F(x)} = \alpha$$

holds. For $0 < u < 1$ let $F^{\leftarrow}(u) = \inf \{y \in \mathbb{R} : F(y) \ge u\}$, and for
$t > 1$ let $U(t) = F^{\leftarrow}(1 - 1/t)$. Let $k_0, k_1, k_2, \ldots$ be natural numbers with
$1 \le k_n < n$ for every $n \ge 2$, $k_n \to \infty$ and $k_n / n \to 0$ as $n \to \infty$. For
$n \ge 2$ let $Y_{(n - k_n)}$ be the $(n - k_n)$-th smallest of $Y_0, \ldots, Y_{n - 1}$, counted
with multiplicity. Then, for every real $\varepsilon > 0$,

$$P\left(\left|\frac{Y_{(n - k_n)}}{U(n / k_n)} - 1\right| < \varepsilon\right) \to 1
\quad \text{as } n \to \infty.$$

Source: [N. Gnecco, N. Meinshausen, J. Peters and S. Engelke, *Causal discovery in heavy-tailed
models* (arXiv:1908.05097v3, Appendix B.3, (17)–(19), p. 25, with the assumptions (A1) and (9) of
Theorem 2 and the generalised inverse and the order statistics of §2.3, p. 7)][gnecco2020causal].
In Appendix B.3 (p. 25), the source states the asymptotic normality (18) of the intermediate order
statistic under the von Mises condition (9), citing de Haan and Ferreira, Theorem 2.2.1, for it,
and deduces from (18) the convergence in probability stated here. Its Theorem 2 (p. 7) assumes in
(A1) that the density $f = F'$ exists. -/
public theorem_wanted tendsto_measure_abs_orderStatistic_div_cdfQuantile_sub_one_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) (hac : μ ≪ volume)
    {f : ℝ → ℝ} (hf : ∀ᶠ x in atTop, HasDerivAt (cdf μ) (f x) x) (htail : ∀ x, cdf μ x < 1)
    {α : ℝ} (hα : 0 < α) (hRV : IsRegularlyVarying (fun x ↦ 1 - cdf μ x) (-α))
    (hvonMises : Tendsto (fun x ↦ x * f x / (1 - cdf μ x)) atTop (𝓝 α))
    {k : ℕ → ℕ} (hk : ∀ n ≥ 2, 1 ≤ k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hk_zero : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P {ω | ∃ h : k n < n,
      |orderStatistic (fun i : Fin n ↦ Y i ω) (Fin.rev ⟨k n, h⟩) /
        cdfQuantile μ (1 - 1 / ((n : ℝ) / k n)) - 1| < ε}) atTop (𝓝 1)

end MathlibExt.Probability.RegularVariation
