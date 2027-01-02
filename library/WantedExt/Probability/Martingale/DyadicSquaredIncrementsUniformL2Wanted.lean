/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Filter.AtTopBot.Prod
public import Mathlib.Probability.Process.Filtration
public import MathlibExt.Probability.Martingale.DyadicQuadraticVariation

/-!
# Uniform $L^2$ convergence of dyadic squared-increment sums

The repository page states that for a bounded real martingale with continuous paths, for a
filtration satisfying the usual conditions, the dyadic sums of squared increments
`MathlibExt.Probability.Martingale.dyadicQuadVar` form a Cauchy family in $L^2$ uniformly on
$[0, T]$, and that they therefore converge in $L^2(\Omega; C([0, T]))$. This module states the
result; its proof is wanted.

## Main statement

* `MathlibExt.Probability.DyadicSquaredIncrementsUniformL2.uniform_l2_convergence`: the
  uniform $L^2$ Cauchy property of the dyadic squared-increment sums and their uniform $L^2$
  limit.

## References

* Dexter Chua, *Part III — Stochastic Calculus and Applications*, §2.4, Quadratic variation
  (https://dec41.user.srcf.net/h/III_L/stochastic_calculus_and_applications/2_4),
  bounded-martingale case, including the dyadic martingale transform and its $L^2$ supremum
  convergence (not read; unverified)
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion* (quadratic variation of
  continuous martingales)][revuz1999continuous] (general context) (not read; unverified)
-/

public section

open MeasureTheory Filter Topology MathlibExt.Probability.Martingale
open scoped ENNReal NNReal

namespace MathlibExt.Probability.DyadicSquaredIncrementsUniformL2

/-- **Uniform $L^2$ convergence of dyadic squared-increment sums.** Let $M$ be a real martingale
with continuous paths for a filtration satisfying the usual conditions, and suppose
$|M_t| \le K$ for every $t \ge 0$ outside a single null set, with $K > 0$. For $n \ge 0$ and
$t \ge 0$, put

$$
Q_t^n = \sum_{j \ge 0} \bigl(M_{t \wedge (j+1) 2^{-n}} - M_{t \wedge j 2^{-n}}\bigr)^2.
$$

Only finitely many terms are nonzero, and the final interval is truncated at $t$. The
repository page states that for every $T > 0$,

$$
\lim_{n, m \to \infty} \mathbb{E}\Bigl[\sup_{0 \le t \le T} |Q_t^n - Q_t^m|^2\Bigr] = 0,
$$

and that the sums therefore converge in $L^2(\Omega; C([0, T]))$, with the supremum norm on
$C([0, T])$, the limits on nested horizons agreeing on their common interval.

In the statement below, $Q_t^n$ is `dyadicQuadVar M t n`, the usual conditions are completeness
`ℱ.IsComplete μ` and right-continuity `ℱ.IsRightContinuous`, each expectation is the lower
integral of the supremum, and the double limit is along `atTop` on pairs $(n, m)$. The second
conjunct states the page's closing claims with one limit process $Q$ whose time sections
$Q_t$ are almost everywhere strongly measurable and whose paths are almost surely continuous:
$\mathbb{E}[\sup_{0 \le t \le T'} |Q_t^n - Q_t|^2] \to 0$ for every horizon $T' > 0$, which is
the convergence in $L^2(\Omega; C([0, T']))$; taking one $Q$ for all horizons expresses the
page's agreement of the limits on nested horizons.

Source: as stated on the repository page
`graph/roadmap/Probability/martingales/quadratic-variation-of-continuous-local-martingales/`
`dyadic-quadratic-variation-of-bounded-continuous/`
`uniform-l2-convergence-of-dyadic-squared-increment-sums.md`, which gives no full reference for its
first source and credits Dexter Chua, *Part III — Stochastic Calculus and Applications*, §2.4,
Quadratic variation
(https://dec41.user.srcf.net/h/III_L/stochastic_calculus_and_applications/2_4), bounded-martingale
case, including the dyadic martingale transform and its $L^2$ supremum convergence
(not read; unverified), and [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*
(quadratic variation of continuous martingales)][revuz1999continuous] (general context)
(not read; unverified). -/
theorem_wanted uniform_l2_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {M : ℝ≥0 → Ω → ℝ}
    (K : ℝ) (T : ℝ≥0) (hM : Martingale M ℱ μ) (hcomplete : ℱ.IsComplete μ)
    (hright : ℱ.IsRightContinuous) (hcont : ∀ ω, Continuous fun t ↦ M t ω) (hK : 0 < K)
    (hbound : ∀ᵐ ω ∂μ, ∀ t, |M t ω| ≤ K) (hT : 0 < T) :
    Tendsto (fun nm : ℕ × ℕ ↦ ∫⁻ ω, ⨆ t ∈ Set.Icc (0 : ℝ≥0) T,
        ‖dyadicQuadVar M t nm.1 ω - dyadicQuadVar M t nm.2 ω‖ₑ ^ 2 ∂μ) atTop (𝓝 0) ∧
    ∃ Q : ℝ≥0 → Ω → ℝ, (∀ t, AEStronglyMeasurable (Q t) μ) ∧ (∀ᵐ ω ∂μ, Continuous fun t ↦ Q t ω) ∧
      ∀ T' : ℝ≥0, 0 < T' → Tendsto (fun n : ℕ ↦ ∫⁻ ω, ⨆ t ∈ Set.Icc (0 : ℝ≥0) T',
        ‖dyadicQuadVar M t n ω - Q t ω‖ₑ ^ 2 ∂μ) atTop (𝓝 0)

end MathlibExt.Probability.DyadicSquaredIncrementsUniformL2
