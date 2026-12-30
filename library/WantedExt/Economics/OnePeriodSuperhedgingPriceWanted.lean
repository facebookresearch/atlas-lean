/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# One-period superhedging price of a return distribution

The almost sure superhedging price of a payoff of the gross returns of `d` risky assets in a
one-period market with zero riskless rate, the martingale measures, no arbitrage, the pointwise
and almost sure concave envelopes of a payoff, and the plugin estimator built from the empirical
measure of observed returns, in the setting of Obłój and Wiesel.

## References

* [J. Obłój and J. Wiesel, *Robust estimation of superhedging prices*][obloj2021robust]
* [J. Obłój and J. Wiesel, *Robust estimation of superhedging prices* (arXiv
  version 3)][obloj2020robustarxiv]
-/

@[expose] public section

namespace WantedExt.Economics.OnePeriodSuperhedgingPriceWanted

open MeasureTheory
open scoped NNReal ENNReal

/-- **One-period superhedging price of a return distribution.** Fix `d : ℕ`. A vector of gross
returns `r` of `d` risky assets is a point of $\mathbb R_+^d$, the type `Fin d → ℝ≥0` with the
product topology and the Borel σ-algebra, and the riskless rate is `0`. The portfolio
`H : Fin d → ℝ` has gain $H(r - \mathbf 1) = \sum_j H_j (r_j - 1)$. This declaration
specifies five objects, for every measure `P` on $\mathbb R_+^d$, every payoff
`g : (Fin d → ℝ≥0) → ℝ` and every set `A` of returns.

- The superhedging price $\pi_P(g)$ is the extended-real infimum of the real initial capitals
  `x` for which some portfolio `H` makes $x + H(r - \mathbf 1) \ge g(r)$ for `P`-almost every
  `r`; the empty infimum is `⊤`.
- The pointwise concave envelope $\hat g_A(x)$, at every point `x` of $\mathbb R_+^d$, is the
  extended-real infimum of `u x` over the functions `u : (Fin d → ℝ≥0) → ℝ` that are concave
  and upper semicontinuous (closed) on $\mathbb R_+^d$ and satisfy `g y ≤ u y` for every
  `y ∈ A`.
- The almost sure concave envelope $\hat g_P(x)$ is defined in the same way, with
  `g y ≤ u y` for `P`-almost every `y`.
- The martingale measures $\mathcal M$ are the probability measures `Q` on $\mathbb R_+^d$
  under which every coordinate `r j` is integrable with mean `1`.
- No arbitrage $\mathrm{NA}(P)$ holds if some $Q \in \mathcal M$ is equivalent to `P` (each is
  absolutely continuous with respect to the other).

For every probability measure `P` and every Borel measurable `g`, $\pi_P(g) = \hat g_P(\mathbf 1)$.
For every `N ≥ 1` and observed returns `r : Fin N → (Fin d → ℝ≥0)` with empirical measure
$\hat P_N = \frac1N \sum_i \delta_{r_i}$ and every Borel measurable `g`, the plugin estimator
$\hat\pi_N(g) = \pi_{\hat P_N}(g)$ equals $\hat g_{\hat P_N}(\mathbf 1)$ and
$\hat g_A(\mathbf 1)$ for `A` the range of `r`. For `d = 0` the space of returns is a single
point. The identities for the plugin estimator are stated only for `N ≥ 1`.

This declaration's conventions: "closed concave" is read as concave and upper semicontinuous
on $\mathbb R_+^d$; the envelopes are defined at every point of $\mathbb R_+^d$ (the source
defines $\hat g_A(x)$ for `x ∈ A` and evaluates it at $\mathbf 1$); the price, the envelopes
and no arbitrage are defined for every measure, and the price and the envelopes for every
payoff, Borel or not (the source takes `P` a probability measure and `g` Borel); the two
identities are stated for probability measures and Borel `g`. The source does not prove the
identities: it says that they follow from the definition of the superhedging price (§2.1, p. 5).

Sources: [J. Obłój and J. Wiesel, *Robust estimation of superhedging prices* (arXiv version 3:
§1, (1.1) and the definition of no arbitrage, p. 2; the Notation paragraph, p. 4, for
martingale measures and no arbitrage; §2, (2.1), p. 4; §2.1, Definition 2.3 and (2.3),
p. 5)][obloj2020robustarxiv], for the definitions and the two identities; its refereed version,
[J. Obłój and J. Wiesel, *Robust estimation of superhedging prices* (The Annals of Statistics
49(1) (2021), 508–530)][obloj2021robust] (not read; unverified). -/
def_wanted superhedgingPriceOfReturns (d : ℕ) :
    {V : (Measure (Fin d → ℝ≥0) → ((Fin d → ℝ≥0) → ℝ) → EReal) ×
        (Set (Fin d → ℝ≥0) → ((Fin d → ℝ≥0) → ℝ) → (Fin d → ℝ≥0) → EReal) ×
        (Measure (Fin d → ℝ≥0) → ((Fin d → ℝ≥0) → ℝ) → (Fin d → ℝ≥0) → EReal) ×
        Set (ProbabilityMeasure (Fin d → ℝ≥0)) ×
        (Measure (Fin d → ℝ≥0) → Prop) //
      let price := V.1
      let envelopeOn := V.2.1
      let envelopeAE := V.2.2.1
      let martingaleMeasures := V.2.2.2.1
      let noArbitrage := V.2.2.2.2
      let gain (H : Fin d → ℝ) (r : Fin d → ℝ≥0) : ℝ := ∑ j, H j * ((r j : ℝ) - 1)
      let closedConcave (u : (Fin d → ℝ≥0) → ℝ) : Prop :=
        ConcaveOn ℝ≥0 Set.univ u ∧ UpperSemicontinuous u
      let empirical (N : ℕ) (r : Fin N → (Fin d → ℝ≥0)) : Measure (Fin d → ℝ≥0) :=
        (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (r i)
      (∀ P g, price P g = sInf ((fun x : ℝ ↦ (x : EReal)) ''
        {x | ∃ H : Fin d → ℝ, ∀ᵐ r ∂P, g r ≤ x + gain H r})) ∧
      (∀ A g x, envelopeOn A g x = sInf ((fun u : (Fin d → ℝ≥0) → ℝ ↦ (u x : EReal)) ''
        {u | closedConcave u ∧ ∀ y ∈ A, g y ≤ u y})) ∧
      (∀ P g x, envelopeAE P g x = sInf ((fun u : (Fin d → ℝ≥0) → ℝ ↦ (u x : EReal)) ''
        {u | closedConcave u ∧ ∀ᵐ y ∂P, g y ≤ u y})) ∧
      (∀ Q, Q ∈ martingaleMeasures ↔ ∀ j : Fin d,
        Integrable (fun r : Fin d → ℝ≥0 ↦ (r j : ℝ)) (Q : Measure (Fin d → ℝ≥0)) ∧
          ∫ r, (r j : ℝ) ∂(Q : Measure (Fin d → ℝ≥0)) = 1) ∧
      (∀ P, noArbitrage P ↔ ∃ Q ∈ martingaleMeasures,
        (Q : Measure (Fin d → ℝ≥0)) ≪ P ∧ P ≪ (Q : Measure (Fin d → ℝ≥0))) ∧
      (∀ P : Measure (Fin d → ℝ≥0), IsProbabilityMeasure P → ∀ g, Measurable g →
        price P g = envelopeAE P g 1) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ r : Fin N → (Fin d → ℝ≥0), ∀ g, Measurable g →
        price (empirical N r) g = envelopeAE (empirical N r) g 1 ∧
          envelopeAE (empirical N r) g 1 = envelopeOn (Set.range r) g 1)}

end WantedExt.Economics.OnePeriodSuperhedgingPriceWanted
