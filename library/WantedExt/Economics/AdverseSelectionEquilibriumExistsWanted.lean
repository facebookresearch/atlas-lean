/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Economics.PerfectCompetitionWithAdverseSelectionWanted
import all WantedExt.Economics.PerfectCompetitionWithAdverseSelectionWanted

/-!
# Equilibria exist in markets with adverse selection

The wanted existence theorem for the equilibria of perfect competition with adverse selection,
`WantedExt.Economics.PerfectCompetitionWithAdverseSelection.equilibrium`, for economies with a
nonempty set of contracts. The statement refers to that wanted set of equilibria as
`❰equilibrium❱`, through `import all`.
-/

@[expose] public section

open MeasureTheory TopologicalSpace

namespace WantedExt.Economics.AdverseSelectionEquilibriumExists

open WantedExt.Economics.PerfectCompetitionWithAdverseSelection

/-- **Equilibria exist in markets with adverse selection.** Let $E = [\Theta, X, \mu]$ be an
economy satisfying the assumptions of perfect competition with adverse selection, with a
nonempty set of contracts $X$. That is, $\Theta$ and $X$ are compact separable metric spaces,
with their Borel $\sigma$-algebras and the product $\sigma$-algebra on $\Theta \times X$, $d$ is
the metric of $X$, and $X$ is nonempty; $\mu$ is a nonzero finite measure on $\Theta$; a
consumer of type $\theta$ who buys contract $x$ at price $p$ gets real-valued utility
$U(x, p, \theta)$, strictly decreasing in $p$, and a firm serving them bears the cost
$c(x, \theta) \ge 0$; $U$ is continuous in $(x, p, \theta)$ and $c$ in $(x, \theta)$; and the
marginal rates of substitution have a bound: there is a constant $L$ such that for all
$p \le p'$ in the image of $c$, all $x, x' \in X$ and all $\theta \in \Theta$, if
$U(x, p, \theta) \le U(x', p', \theta)$ then $p' - p \le L\, d(x, x')$. Then $E$ has an
equilibrium: the set of equilibria of $E$, as perfect competition with adverse selection defines
them, is nonempty. An equilibrium is a pair
$(p^\ast, \alpha^\ast)$ of a measurable price vector $p^\ast : X \to \mathbb{R}$ and an
allocation $\alpha^\ast$, a finite measure on $\Theta \times X$ whose marginal on $\Theta$ is
$\mu$, such that some sequence of perturbations converging to $E$ has weak equilibria
converging to $(p^\ast, \alpha^\ast)$.

The source does not state that $X$ is nonempty, but its model presupposes it: every consumer
buys exactly one contract and the consumers have positive total mass (Section 2.1), and the
proof of its Lemma 1 takes, for every type, a maximum over the finitely many contracts of a
perturbation.

Source: [E. M. Azevedo and D. Gottlieb, *Perfect competition in markets with adverse
selection* (Section 3.3, Theorem 1, with its proof in the Appendix, Lemmas 1, 2 and
3)][azevedo2016perfect], the authors' accepted version of August 31, 2016, whose numbering this
follows; the article was published in *Econometrica* 85(1) (2017), 67–105. -/
public theorem_wanted equilibrium_nonempty (Θ X : Type*)
    [MetricSpace Θ] [CompactSpace Θ] [SeparableSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (μ : FiniteMeasure Θ) (hμ : (μ : Measure Θ) ≠ 0)
    (U : X → ℝ → Θ → ℝ) (c : X → Θ → ℝ)
    (hprice : ∀ (x : X) (θ : Θ), StrictAnti (fun p => U x p θ))
    (hcost : ∀ (x : X) (θ : Θ), 0 ≤ c x θ)
    (hU : Continuous (fun z : (X × ℝ) × Θ => U z.1.1 z.1.2 z.2))
    (hc : Continuous (fun z : X × Θ => c z.1 z.2))
    (L : ℝ)
    (hL : ∀ (p p' : ℝ), p ≤ p' →
      p ∈ Set.range (fun z : X × Θ => c z.1 z.2) →
      p' ∈ Set.range (fun z : X × Θ => c z.1 z.2) →
      ∀ (x x' : X) (θ : Θ), U x p θ ≤ U x' p' θ → p' - p ≤ L * dist x x') :
    (❰equilibrium❱ Θ X μ hμ U c hprice hcost hU hc L hL).1.Nonempty

end WantedExt.Economics.AdverseSelectionEquilibriumExists
