/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Robust confidence bounds for mean estimation

The bounds used in Robust UCB concern the two tails separately. We evaluate each event
under the product law of the observations, without choosing an ambient probability space.
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Probability.Statistics

/-- **Mean estimator.** A mean estimator is a family of measurable functions
$\hat\mu(n, \delta) : \mathbb{R}^n \to \mathbb{R}$, one for each sample size $n \ge 1$ and each
confidence level $\delta \in (0, 1)$, which gives a real estimate from $n$ real samples.

Source: [S. Bubeck, N. Cesa-Bianchi and G. Lugosi, *Bandits With Heavy Tail*
(§II, Assumption 1, p. 7712)][bubeck2013heavy] (not read; unverified) -/
structure MeanEstimator where
  /-- The estimate $\hat\mu(n, \delta)$ from $n$ samples at confidence level $\delta$. -/
  estimate : (n : ℕ+) → Set.Ioo (0 : ℝ) 1 → (Fin n → ℝ) → ℝ
  /-- Each estimate is measurable in the samples. -/
  measurable_estimate : ∀ n δ, Measurable (estimate n δ)

/-- **Robust confidence bound for a mean estimator.** Let $\hat\mu$ be a mean estimator, that is,
a family of measurable functions $\hat\mu(n, \delta) : \mathbb{R}^n \to \mathbb{R}$, one for each
$n \ge 1$ and each $\delta \in (0, 1)$. Let $P$ be a measure on $\mathbb{R}$ and $\varepsilon$, $c$,
$v$ real numbers. The estimator satisfies the
robust confidence bound with parameters $(\varepsilon, c, v)$ for $P$ if $P$ is a probability
measure with finite mean $\mu = \int x \, dP(x)$, if $\varepsilon \in (0, 1]$, $c > 0$ and
$v > 0$, and if, for every $n \ge 1$ and every $\delta \in (0, 1)$, when $X_1, \dots, X_n$ are
independent random variables with law $P$ and $\hat\mu = \hat\mu(n, \delta)(X_1, \dots, X_n)$,
$\hat\mu \le \mu + r$ with probability at least $1 - \delta$ and $\mu \le \hat\mu + r$ with
probability at least $1 - \delta$, where

$$r = v^{1/(1+\varepsilon)} \Big(\frac{c \log(1/\delta)}{n}\Big)^{\varepsilon/(1+\varepsilon)}.$$

Here $\log$ is the natural logarithm, $y^a$ is the real power of $y > 0$, and the probability of
an event about $(X_1, \dots, X_n)$ is its measure under the product law $P^{\otimes n}$ on
$\mathbb{R}^n$. The ranges of $\varepsilon$, $c$ and $v$, and the requirement that $P$ be a
probability measure with finite mean, are part of the condition, which fails otherwise.

Source: [S. Bubeck, N. Cesa-Bianchi and G. Lugosi, *Bandits With Heavy Tail*
(§II, Assumption 1, p. 7712)][bubeck2013heavy] (not read; unverified) -/
def MeanEstimator.HasRobustConfidenceBound (est : MeanEstimator) (P : Measure ℝ)
    (ε c v : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Integrable id P ∧ ε ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < c ∧ 0 < v ∧
    ∀ (n : ℕ+) (δ : Set.Ioo (0 : ℝ) 1),
      let μ := ∫ x, x ∂P
      let r := v ^ (1 / (1 + ε)) *
        (c * Real.log (1 / δ.val) / (n.val : ℝ)) ^ (ε / (1 + ε))
      let sample := Measure.pi fun _ : Fin n => P
      1 - δ.val ≤ sample.real {x | est.estimate n δ x ≤ μ + r} ∧
      1 - δ.val ≤ sample.real {x | μ ≤ est.estimate n δ x + r}

end MathlibExt.Probability.Statistics
