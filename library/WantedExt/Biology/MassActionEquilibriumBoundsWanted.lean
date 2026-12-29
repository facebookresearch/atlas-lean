/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MassActionEquilibriumBounds
public import Mathlib.Data.Set.Card

/-!
# Equilibrium bounds for full-rank mass-action networks with few sources

Banaji and Feliu bound the positive equilibria of a mass-action network of full rank, whose
stoichiometric matrix has rank equal to its number $n$ of species, by its number of distinct
sources. With at most $n + 1$ sources, for every choice of rate constants there are no positive
equilibria, exactly one, which is nondegenerate, or a continuum of degenerate ones. With at most
$n + 2$ sources and a positive flux in the kernel of the stoichiometric matrix, there are at most
$n + 1$ positive nondegenerate equilibria. The networks, sources and positive equilibria are those
of `Domains.Biology.Dynamics.MassActionEquilibriumBounds`, and an equilibrium is nondegenerate when
it is not a degenerate steady state (`MassActionInjectivity.IsDegenerateSteadyState`). A full-rank
network has a single positive stoichiometric class, the whole positive orthant
(`positiveClass_eq_of_stoichiometricRank_eq`), and its positive equilibria are counted in
$\mathbb R^n_{>0}$.

## References

* M. Banaji and E. Feliu, *Positive equilibria in mass action networks: geometry and bounds*,
  arXiv:2409.06877v5: Proposition 2.2 (Section 2), Theorem 4.24, Corollary 4.25 and Theorem 4.30
  (Section 4).
-/

public section

namespace WantedExt.Biology.MassActionEquilibriumBoundsWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Dynamics.MassActionEquilibriumBounds
open Domains.Biology.Dynamics.MassActionInjectivity (IsDegenerateSteadyState)
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted (IsConsistent)

/-- **Equilibrium bounds for full-rank mass-action networks with few sources** (Banaji and Feliu,
Corollary 4.25 and Theorem 4.30). Let a reaction network have $n$ species, finitely many reactions
$a_j \to b_j$ and full rank: its stoichiometric matrix $\Gamma$, with columns $b_j - a_j$, has rank
$n$. For rate constants $\kappa$ with positive entries, let $E_\kappa$ be the set of positive
equilibria of the mass-action system $\dot x = \Gamma(\kappa \circ x^A)$, where $x^A$ is the vector
of the monomials $x^{a_j} = \prod_s x_s^{a_{j s}}$ of the sources and $\circ$ is the entrywise
product, and call $x \in E_\kappa$ nondegenerate when the Jacobian of the right-hand side at $x$ is
injective (on $\operatorname{im} \Gamma = \mathbb R^n$). Then:

1. if the network has at most $n + 1$ distinct sources (reactant complexes $a_j$), then for every
   such $\kappa$, either $E_\kappa$ is empty, or $E_\kappa$ consists of exactly one point, which is
   nondegenerate, or $E_\kappa$ is uncountable and all its points are degenerate;
2. if the network is dynamically nontrivial ($\Gamma v = 0$ for some vector $v$ with positive
   entries) and has at most $n + 2$ distinct sources, then for every such $\kappa$ at most $n + 1$
   points of $E_\kappa$ are nondegenerate.

Source: M. Banaji and E. Feliu, *Positive equilibria in mass action networks: geometry and bounds*,
arXiv:2409.06877v5: Corollary 4.25 (item 1), the case of the trivial partition of Theorem 4.24,
which state the third case as a continuum of positive degenerate equilibria; and Theorem 4.30 for
the trivial partition (item 2), whose last sentence states it for full-rank networks with $n + 2$
distinct sources; the paragraph after Remark 4.31 states it for at most $n + 2$ distinct sources,
and the paragraph before Lemma 4.28 derives it from Proposition 2.2. -/
theorem_wanted positiveEquilibria_of_stoichiometricRank_eq {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ)
    (hN : stoichiometricRank N = Fintype.card S) :
    ((sources N).card ≤ Fintype.card S + 1 → ∀ κ : ρ → ℝ, (∀ r, 0 < κ r) →
      positiveEquilibria N κ = ∅ ∨
        (∃ x, positiveEquilibria N κ = {x} ∧ ¬ IsDegenerateSteadyState N κ x) ∨
        (¬ (positiveEquilibria N κ).Countable ∧
          ∀ x ∈ positiveEquilibria N κ, IsDegenerateSteadyState N κ x)) ∧
    (IsConsistent N → (sources N).card ≤ Fintype.card S + 2 → ∀ κ : ρ → ℝ, (∀ r, 0 < κ r) →
      {x | x ∈ positiveEquilibria N κ ∧ ¬ IsDegenerateSteadyState N κ x}.encard ≤
        Fintype.card S + 1)

end WantedExt.Biology.MassActionEquilibriumBoundsWanted
