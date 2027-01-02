/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.PopulationSynchrony
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Approximation of synchrony and synchrony on circles

Target statements on the synchrony `F(π) = 1 - Var(π)^{1/2} / ν` of a population distribution:
its stability when states are observed only approximately, and the maximally asynchronous
distributions on the circle of phases and on its discretizations.

The circle of circumference one is `UnitAddCircle`, the quotient `ℝ / ℤ` with the quotient
metric, which is the arc-length metric `min(|x - y|, 1 - |x - y|)` on representatives in
`[0, 1)` (Mathlib's `UnitAddCircle.norm_eq`: `‖x‖ = |x - round x|`); its uniform distribution is
`AddCircle.haarAddCircle`. The discrete circle with `p` states is the set of the `p` points
`i / p`, `0 ≤ i < p`, of the circle with the restricted metric, as in the source (§4, p. 10): the
map `i ↦ i / p` is an isometry from `{0, …, p - 1}` with the metric
`d_p(i, j) = min(|i - j| / p, 1 - |i - j| / p)` onto it.

## References

* [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
  Synchrony* (§3.4 and §4)][motta2024synchrony]
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

open MathlibExt.MeasureTheory.OptimalTransport.FrechetVariance

namespace Domains.Biology.PopulationDynamics.PopulationSynchrony

/-- **Approximability of synchrony.** Let $(M, d)$ be a compact metric space with at least two
points, with its Borel σ-algebra, let $X \subseteq M$ be compact, with the restricted metric and
its Borel σ-algebra, let $g : M \to X$ be a measurable map, and let $\varepsilon$ be a real
number with $d(x, g(x)) \le \varepsilon$ for all $x \in M$. Then for every probability measure
$\pi$ on $M$,
$|F_{(M,d)}(\pi) - F_{(X,d)}(g_*\pi)| \le 3 \varepsilon / \nu_{(M,d)}$. Here $g_*\pi$ is the image
of $\pi$ on $X$; for a space $Y$, $F_Y(\mu) = 1 - \operatorname{Var}_Y(\mu)^{1/2} / \nu_Y$ is the
synchrony, $\operatorname{Var}_Y(\mu) = \inf_{\alpha \in Y} \int_Y d(y, \alpha)^2 \, d\mu(y)$ the
Fréchet variance and $\nu_Y = \sup_{\mu} \operatorname{Var}_Y(\mu)^{1/2}$ the synchrony normalizer,
the supremum running over the probability measures on $Y$, with a quotient by $0$ read as $0$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§3.4, Proposition 4, p. 8)][motta2024synchrony], which also assumes
$\varepsilon \ge 0$. -/
theorem_wanted abs_synchrony_sub_synchrony_map_le {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nontrivial M] [MeasurableSpace M] [BorelSpace M] {X : Set M} (hX : IsCompact X)
    {g : M → X} (hg : Measurable g) {ε : ℝ} (hgε : ∀ x, dist x (g x : M) ≤ ε)
    (π : ProbabilityMeasure M) :
    |synchrony π - synchrony (π.map g)| ≤ 3 * ε / (synchronyNormalizer M).toReal

/-- **The uniform distribution is the most asynchronous on the circle.** Let $S^1$ be the circle
of circumference one, $\mathbb{R}/\mathbb{Z}$, with the arc-length metric
$d(x, y) = \min(|x - y|, 1 - |x - y|)$ for representatives $x, y \in [0, 1)$, and let $\pi^*$ be
the uniform distribution on $S^1$, the image of Lebesgue measure on $[0, 1)$. Then every
probability measure $\pi$ on $S^1$ satisfies
$\operatorname{Var}(\pi) \le \operatorname{Var}(\pi^*)$, with equality only for $\pi = \pi^*$.
Moreover $\operatorname{Var}(\pi^*) = 1/12$ and the synchrony normalizer of $S^1$ is
$\nu = \sqrt{3}/6$. Here
$\operatorname{Var}(\pi) = \inf_{\alpha \in S^1} \int_{S^1} d(x, \alpha)^2 \, d\pi(x)$ is the
Fréchet variance and $\nu = \sup_{\pi} \operatorname{Var}(\pi)^{1/2}$ the supremum over all
probability measures on $S^1$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§4, Example 3 and Proposition 5, p. 10)][motta2024synchrony]. -/
theorem_wanted frechetVariance_le_frechetVariance_haarAddCircle
    (πu : ProbabilityMeasure UnitAddCircle)
    (hπu : (πu : Measure UnitAddCircle) = AddCircle.haarAddCircle) :
    (∀ π : ProbabilityMeasure UnitAddCircle, frechetVariance π ≤ frechetVariance πu ∧
      (frechetVariance π = frechetVariance πu → π = πu)) ∧
    frechetVariance πu = (12 : ℝ≥0∞)⁻¹ ∧
    synchronyNormalizer UnitAddCircle = ENNReal.ofReal (√3 / 6)

-- The discrete circle with `p` states: the points `i / p`, `0 ≤ i < p`, of the circle.
local notation "circlePoints" p =>
  (Set.range fun i : Fin p => ((((i : ℕ) : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle))

/-- **The uniform distribution is the most asynchronous on a discrete circle.** For a natural
number $p \ge 1$, let $S^1_p = \{i/p : 0 \le i < p\}$ be the discrete circle with $p$ states,
with the restricted arc-length metric $d_p(i/p, j/p) = \min(|i - j|/p, 1 - |i - j|/p)$ of the
circle of circumference one, and let $\pi^*$ be a probability measure on $S^1_p$ giving mass
$1/p$ to each point. Then every probability measure $\pi$ on $S^1_p$ satisfies
$\operatorname{Var}(\pi) \le \operatorname{Var}(\pi^*)$, and the synchrony normalizer of $S^1_p$
satisfies $\nu_p^2 = \frac{1}{p} \sum_{i=0}^{p-1} \min(i/p, 1 - i/p)^2$. Here
$\operatorname{Var}(\pi) = \inf_{\alpha \in S^1_p} \int_{S^1_p} d_p(x, \alpha)^2 \, d\pi(x)$ is
the Fréchet variance and $\nu_p = \sup_{\pi} \operatorname{Var}(\pi)^{1/2}$ the supremum over
all probability measures on $S^1_p$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§4, Example 4 and Proposition 6, p. 10)][motta2024synchrony]. -/
theorem_wanted frechetVariance_le_frechetVariance_uniform_circlePoints (p : ℕ) [NeZero p]
    (πu : ProbabilityMeasure (circlePoints p))
    (hπu : ∀ x, (πu : Measure (circlePoints p)) {x} = (p : ℝ≥0∞)⁻¹) :
    (∀ π : ProbabilityMeasure (circlePoints p), frechetVariance π ≤ frechetVariance πu) ∧
    synchronyNormalizer (circlePoints p) ^ 2 =
      ENNReal.ofReal ((p : ℝ)⁻¹ * ∑ i ∈ Finset.range p, min ((i : ℝ) / p) (1 - (i : ℝ) / p) ^ 2)

/-- **Binning phases into finitely many stages.** For a natural number $p \ge 1$, let
$S^1_p = \{i/p : 0 \le i < p\}$ be the discrete circle with $p$ states inside the circle $S^1$ of
circumference one, both with the arc-length metric $d$, and let $g : S^1 \to S^1_p$ be a
measurable map sending each phase to a nearest of the $p$ points: $d(x, g(x)) \le d(x, y)$ for
all $x \in S^1$ and $y \in S^1_p$, so that the open arc of length $1/p$ centred at $i/p$ goes to
$i/p$. Then for every probability measure $\pi$ on $S^1$,
$|F_{S^1}(\pi) - F_{S^1_p}(g_*\pi)| < 3\sqrt{3}/p$. Here $g_*\pi$ is the image of $\pi$; for a
space $Y$, $F_Y(\mu) = 1 - \operatorname{Var}_Y(\mu)^{1/2} / \nu_Y$ is the synchrony,
$\operatorname{Var}_Y(\mu) = \inf_{\alpha \in Y} \int_Y d(y, \alpha)^2 \, d\mu(y)$ the Fréchet
variance and $\nu_Y = \sup_{\mu} \operatorname{Var}_Y(\mu)^{1/2}$ over the probability measures on
$Y$, with a quotient by $0$ read as $0$.

Source: [F. C. Motta, K. McGoff, B. Cummins and S. B. Haase, *Generalized Measures of Population
Synchrony* (§4, Example 4, p. 10, and §3.4, p. 9)][motta2024synchrony]. -/
theorem_wanted abs_synchrony_sub_synchrony_map_circlePoints_lt (p : ℕ) [NeZero p]
    {g : UnitAddCircle → circlePoints p} (hg : Measurable g)
    (hgnear : ∀ x (y : circlePoints p), dist x (g x : UnitAddCircle) ≤ dist x (y : UnitAddCircle))
    (π : ProbabilityMeasure UnitAddCircle) :
    |synchrony π - synchrony (π.map g)| < 3 * √3 / p

end Domains.Biology.PopulationDynamics.PopulationSynchrony
