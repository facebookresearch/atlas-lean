/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fisher's log-series as the maximum relative entropy abundance distribution
-/

@[expose] public section

namespace WantedExt.Biology.LogSeriesWanted

/-- **Species abundance distribution.** A real sequence $(p_k)_{k \ge 0}$, with $p_k$ the
probability of abundance $k + 1$, is a species abundance distribution with mean abundance
$\bar n \in \mathbb R$ when $p_k \ge 0$ for every $k$, $\sum_{k \ge 0} p_k = 1$ and
$\sum_{k \ge 0} (k + 1)\, p_k = \bar n$, both series converging. -/
def IsAbundanceDistribution (mean : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ HasSum p 1 ∧ HasSum (fun k : ℕ => (k + 1 : ℝ) * p k) mean

/-- **Fisher's log-series probabilities.** For $0<\omega<1$ and $k \ge 0$, the log-series
probability of abundance $k + 1$ is $\phi\, \omega^{k+1} / (k + 1)$, where
$\phi = -1 / \log(1 - \omega)$, with the conventions $\log 0 = 0$, $\log x = \log \lvert x \rvert$
for $x < 0$ and $x / 0 = 0$, which give only a totalized extension
outside this range. -/
noncomputable def logSeriesProb (ω : ℝ) (k : ℕ) : ℝ :=
  (-1 / Real.log (1 - ω)) * ω ^ (k + 1) / (k + 1 : ℝ)

/-- **Relative entropy against the Jeffreys reference.** For real $c$ and a real sequence
$(p_k)_{k \ge 0}$, with $p_k$ the probability of abundance $k + 1$,

$$\Delta H_c[p] = -\sum_{k \ge 0} p_k \log \frac{p_k}{c / (k + 1)},$$

in nats: for $c > 0$, the source's $\Delta H$ of Eq. (10) with the reference weights
$P_\pi(n) = c / n$. The conventions $\log 0 = 0$, $\log x = \log \lvert x \rvert$ for $x < 0$ and
$x / 0 = 0$ apply, so a term with $p_k = 0$ is $0$, and the sum is taken to be $0$ when the
series does not converge absolutely. -/
noncomputable def jeffreysRelativeEntropy (c : ℝ) (p : ℕ → ℝ) : ℝ :=
  -∑' k : ℕ, p k * Real.log (p k / (c / (k + 1 : ℝ)))

/-- **Fisher's log-series maximum relative entropy distribution.** For every
fixed mean abundance `mean > 1`, there is a unique `ω ∈ (0, 1)` satisfying
`mean = -ω / ((1 - ω) * log (1 - ω))`, with `ω = exp (-λ₁)` for a positive
Lagrange multiplier `λ₁`. The distribution
`P(k + 1) = φ * ω^(k + 1) / (k + 1)`, `φ = -1 / log (1 - ω)`, is normalized
and has that mean. For every positive scale `c` of the improper Jeffreys
reference `c / (k + 1)`, it uniquely maximizes relative entropy among all
nonnegative normalized abundance distributions with this mean.
Finite mean also ensures absolute summability of the relative entropy series;
this is asserted as a conclusion rather than imposed on competitors.

The source writes Eq. (14) as `P(n) = φ e^(-ωn) / n`, with the multipliers of Eq. (13) in
`exp (∑ λⱼ hⱼ - 1)`: the `ω` here is its `e^(-ω)`, `λ₁` here is its `ω`, and the mean equation
rewrites its parameter equations after Eq. (14).

The source does not prove that `ω` is unique, that the log-series is the global and only
maximizer, or that the relative entropy series converges absolutely for every abundance
distribution with finite mean.

Source: S. Pueyo, F. He and T. Zillio, "The maximum entropy formalism and the
idiosyncratic theory of biodiversity", Ecology Letters 10(11) (2007), 1017–1028,
Eqs. (7) and (10)–(14) and the parameter equations after Eq. (14),
https://doi.org/10.1111/j.1461-0248.2007.01096.x; the parametrization is due to
R. A. Fisher, A. S. Corbet and C. B. Williams, "The relation between the number of species and
the number of individuals in a random sample of an animal population", J. Anim. Ecol. 12
(1943), 42–58. -/
theorem_wanted logSeries_maximizes_relativeEntropy (mean : ℝ) (hmean : 1 < mean) :
    ∃ ω lambda₁ : ℝ,
      0 < ω ∧ ω < 1 ∧ 0 < lambda₁ ∧ ω = Real.exp (-lambda₁) ∧
      mean = -ω / ((1 - ω) * Real.log (1 - ω)) ∧
      (∀ ω' : ℝ, 0 < ω' → ω' < 1 →
        mean = -ω' / ((1 - ω') * Real.log (1 - ω')) → ω' = ω) ∧
      IsAbundanceDistribution mean (logSeriesProb ω) ∧
      (∀ c : ℝ, 0 < c → ∀ p : ℕ → ℝ, IsAbundanceDistribution mean p →
        Summable (fun k => p k * Real.log (p k / (c / (k + 1 : ℝ)))) ∧
        jeffreysRelativeEntropy c p ≤ jeffreysRelativeEntropy c (logSeriesProb ω) ∧
        (jeffreysRelativeEntropy c p = jeffreysRelativeEntropy c (logSeriesProb ω) ↔
          p = logSeriesProb ω))

end WantedExt.Biology.LogSeriesWanted
