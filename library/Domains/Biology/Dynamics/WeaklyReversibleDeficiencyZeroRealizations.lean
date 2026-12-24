/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalancedGLV
public import Domains.Biology.Dynamics.DeficiencyZero.StabilityComposition
public import Mathlib.Geometry.Convex.Cone.Pointed
import Domains.Biology.Dynamics.DeficiencyZero.RankIdentities
import MathlibExt.Analysis.Convex.LinearProgrammingDuality

/-!
# Weakly reversible deficiency-zero realizations

This module states and proves results of Buxton, Craciun, Deshpande and Pantea on realizations of
mass-action systems with complexes in `ℝⁿ`: a weakly reversible deficiency-zero (`WR₀`)
realization of a mass-action system is unique in its reactions and their rate sums (the edges
and their rates), not as a whole E-graph, which may also carry isolated vertices; and a network
with a `WR₀` realization at every positive rate vector has one `WR₀` realizing network for all
rate vectors, unique up to its reactions.

A reaction network with complexes in `ℝ^S` is a `RealExponentNetwork S ρ` (`N.src r` and
`N.prod r` are the source and product complexes of the reaction `r`); with rate constants
`κ : ρ → ℝ` its mass-action field is `f(x) = ∑_r κ r x^{src r} (prod r - src r)` with real
exponents (`massActionField`), used on the positive orthant. The `WR₀` networks are E-graphs
(`EGraph n V` of `ComplexBalancedGLV`): finite directed graphs without self-loops whose vertices
are distinct points of `ℝⁿ`, with deficiency `EGraph.deficiency`.

## Main definitions

* `IsRealization N κ N' κ'`: the mass-action systems `(N, κ)` and `(N', κ')` have the same
  field on the positive orthant; `N` and `N'` may have different complexes and reactions.
* `IsRealizableBy N N'`: for all positive rate constants `κ` on `N` there are positive rate
  constants `κ'` on `N'` with `IsRealization N κ N' κ'`.
* `reactionCone N y`: the cone of nonnegative combinations of the reaction vectors of `N` with
  source `y`.
* `IsWR0 G`: the E-graph `G` is weakly reversible and has deficiency zero.
* `IsWR0Realizable N`: for all positive rate constants `κ` on `N`, the system `(N, κ)` has a
  realization by a `WR₀` E-graph with positive rate constants.
* `isRealization_iff`, `isRealizableBy_iff`, `reactionCone_def`, `isWR0_iff` and
  `isWR0Realizable_iff`, and their `NatComplexes` versions: these definitions unfolded.

## Main results

* `wr0Realization_unique`: two `WR₀` E-graphs with positive rate constants and the same field on
  the positive orthant have the same edges and the same rate constants on them.
* `wr0Realization_reacts_iff_of_isWR0Realizable`: the edges of the `WR₀` realizations of a
  `WR₀`-realizable network do not depend on the rate constants.
* `existsUnique_isRealizableBy_of_isWR0Realizable`: a `WR₀`-realizable network is realizable by
  a `WR₀` E-graph, and all such E-graphs have the same edges.
* `existsUnique_equilibrium_of_isRealizableBy`: if `N` is realizable by a `WR₀` E-graph `G`,
  then for all positive rate constants on `N` each positive class `(x₀ + 𝒮_G) ∩ ℝ_{>0}ⁿ`
  contains exactly one zero of the field. The local asymptotic stability of this zero is the
  theorem wanted `localAsymptoticStability_of_isRealizableBy` of
  `WantedExt.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizationsWanted`.
* `reactionCone_le_of_isRealizableBy`: realizability by `N'` puts the reaction cone of `N` at
  each point inside that of `N'`.
* `isRealization_refl`, `IsRealization.trans`, `isRealizableBy_refl`, `IsRealizableBy.trans` and
  `isWR0Realizable_of_isWR0`: basic facts about realizations.

## Natural-number complexes

The namespace `NatComplexes` states the same notions and results for the networks
`ReactionNetwork S ρ` of `ComplexBalanced`, whose complexes have natural-number coordinates,
with their deficiency `ReactionNetwork.deficiency`. For them it also states that realizations
have the same field on all of `ℝ^S` (`NatComplexes.massActionField_eq_of_isRealization`) and the
local asymptotic stability of the equilibria
(`NatComplexes.localAsymptoticStability_of_isRealizableBy`).

## Implementation notes

The realized networks may have parallel reactions (several reactions `y → y'`) and
self-reactions `y → y`; the uniqueness statements compare the reactions `y → y'` with `y ≠ y'`,
and the sums of their rate constants. E-graphs have neither.

## References

* [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
  realizations of reaction networks*][buxton2025realizations] (not read; unverified)
-/

public section

open Finset MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics (RealExponentNetwork)
open Domains.Biology.Dynamics.ComplexBalancedGLV (EGraph)

namespace Domains.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizations

universe u v w

section Definitions

variable {S : Type*} {ρ : Type u} {ρ' : Type v}

/-- **Realization of a mass-action system.** For mass-action systems $(N, \kappa)$ and
$(N', \kappa')$ on the same finite species set $S$, whose networks have finitely many reactions and
complexes in $\mathbb{R}^S$, and real rate constants, $(N', \kappa')$ is a realization of
$(N, \kappa)$ when the two mass-action fields agree on the positive orthant:
$f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ for every $x \in \mathbb{R}^S$ with $x_s > 0$ for all $s$,
where $f_{N, \kappa}(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$ sums over the reactions
$y_r \to y'_r$ of $N$ and $x^y = \prod_s x_s^{y_s}$ with real exponents. The networks may have
different complexes and reactions.

Source: introduced here, for the realizations of mass-action systems of [N. Buxton, G. Craciun, A.
Deshpande and C. Pantea, *Weakly reversible deficiency zero realizations of reaction networks*
(Definition 2.6, pp. 6–7)][buxton2025realizations] (not read; unverified), which are defined there
for positive rate constants (Section 2.2, p. 4) (not read; unverified). -/
def IsRealization [Fintype S] [Fintype ρ] [Fintype ρ'] (N : RealExponentNetwork S ρ)
    (k : ρ → ℝ) (N' : RealExponentNetwork S ρ') (k' : ρ' → ℝ) : Prop :=
  ∀ x : S → ℝ, (∀ s, 0 < x s) → N'.massActionField k' x = N.massActionField k x

/-- **Realizability of a reaction network.** For reaction networks $N$ and $N'$ with complexes in
$\mathbb{R}^S$, on the same finite species set $S$ with finitely many reactions each, $N$ is
realizable by $N'$ when for every choice of positive rate constants $\kappa$ on the reactions of
$N$ there are positive rate constants $\kappa'$ on the reactions of $N'$ with
$f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ for every $x \in \mathbb{R}^S$ with all coordinates
positive. Here $f_{N, \kappa}(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$ is the mass-action field of
$(N, \kappa)$, summed over the reactions $y_r \to y'_r$ of $N$, with $x^y = \prod_s x_s^{y_s}$ (real
exponents).

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks*
(Definition 2.7, p. 7)][buxton2025realizations] (not read; unverified). -/
def IsRealizableBy [Fintype S] [Fintype ρ] [Fintype ρ'] (N : RealExponentNetwork S ρ)
    (N' : RealExponentNetwork S ρ') : Prop :=
  ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∃ k' : ρ' → ℝ, (∀ r, 0 < k' r) ∧ IsRealization N k N' k'

/-- **Reaction cone of a reaction network.** The reaction cone $\mathrm{Cone}_N(y)$ of a reaction
network $N$ with complexes in $\mathbb{R}^S$ at a point $y \in \mathbb{R}^S$: the set of nonnegative
linear combinations of the reaction vectors $y' - y$ of the reactions $y \to y'$ of $N$ with source
$y$, a cone in $\mathbb{R}^S$. It is $\{0\}$ when $y$ is the source of no reaction.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Section 2.2, eq. (3), p. 4)][buxton2025realizations] (not read;
unverified). -/
def reactionCone (N : RealExponentNetwork S ρ) (y : S → ℝ) : PointedCone ℝ (S → ℝ) :=
  PointedCone.hull ℝ (Set.range fun r : {r // N.src r = y} => N.reactionVector r.1)

/-- **Weakly reversible deficiency-zero E-graph.** An E-graph $G$ on $n$ species with finitely many
vertices (a finite directed graph without self-loops whose vertices are distinct points of
$\mathbb{R}^n$, the complexes) is weakly reversible of deficiency zero ($\mathrm{WR}_0$) when two
conditions hold. First, $G$ is weakly reversible: for every edge $y \to y'$ there is a directed path
of edges of $G$ from $y'$ back to $y$. Second, $G$ has deficiency
$\delta = |V| - \ell - \dim S_G = 0$, where $V$ is the vertex set, $\ell$ counts the connected
components of the underlying undirected graph on $V$ and $S_G$ is the stoichiometric subspace of
$\mathbb{R}^n$ (the span of the edge vectors $y' - y$).

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Definitions 2.2 and 2.3 and Section 2.3, p.
5)][buxton2025realizations] (not read; unverified). -/
def IsWR0 {n : ℕ} {V : Type*} [Fintype V] (G : EGraph n V) : Prop :=
  G.network.IsWeaklyReversible ∧ G.deficiency = 0

/-- **WR₀-realizable reaction network.** A network $N$ of finitely many reactions between complexes
in $\mathbb{R}^n$, for $n$ species, is $\mathrm{WR}_0$-realizable when for every choice of positive
rate constants $\kappa$ on its reactions there are an E-graph $G$ with finitely many vertices that
is weakly reversible and of deficiency zero and positive rate constants $\kappa'$ on the edges of
$G$ such that $(G, \kappa')$ realizes $(N, \kappa)$. Here an E-graph is a finite directed graph
without self-loops whose vertices are distinct points of $\mathbb{R}^n$, read as a reaction network
with one reaction per edge; it is weakly reversible when every edge $y \to y'$ has a directed path
of edges back from $y'$ to $y$, and of deficiency zero when $|V| - \ell - \dim S = 0$ for its vertex
set $V$, the number $\ell$ of connected components of its underlying undirected graph and its
stoichiometric subspace $S$ (the span of its edge vectors $y' - y$). The mass-action field of rate
constants $\kappa$ on a network is $f(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$, summed over its
reactions $y_r \to y'_r$, with $x^y = \prod_s x_s^{y_s}$ (real exponents); one system realizes
another when their fields agree at every $x$ with all coordinates positive.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Question 2 and Section 4.1, p. 11)][buxton2025realizations] (not
read; unverified), whose Definition 4.1 (p. 11) (not read; unverified) names only weak reversibility
of the realizing network. -/
def IsWR0Realizable {n : ℕ} [Fintype ρ] (N : RealExponentNetwork (Fin n) ρ) : Prop :=
  ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∃ (V : Type u) (_ : Fintype V) (G : EGraph n V)
    (l : G.edges → ℝ), IsWR0 G ∧ (∀ e, 0 < l e) ∧ IsRealization N k G.network l

end Definitions

/-! ### Unfolding the definitions -/

section Unfolding

variable {S : Type*} {ρ : Type u} {ρ' : Type v}

/-- **Unfolding realizations.** For mass-action systems $(N, \kappa)$ and $(N', \kappa')$ on the
same finite species set $S$, whose networks have finitely many reactions and complexes in
$\mathbb{R}^S$, $(N', \kappa')$ is a realization of $(N, \kappa)$ exactly when
$f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ for every $x \in \mathbb{R}^S$ with all coordinates
positive, where $f_{N, \kappa}(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$ is the mass-action field
of $(N, \kappa)$, summed over the reactions $y_r \to y'_r$ of $N$, with $x^y = \prod_s x_s^{y_s}$
(real exponents).

Source: derived here. -/
theorem isRealization_iff [Fintype S] [Fintype ρ] [Fintype ρ'] {N : RealExponentNetwork S ρ}
    {k : ρ → ℝ} {N' : RealExponentNetwork S ρ'} {k' : ρ' → ℝ} :
    IsRealization N k N' k' ↔
      ∀ x : S → ℝ, (∀ s, 0 < x s) → N'.massActionField k' x = N.massActionField k x :=
  Iff.rfl

/-- **Unfolding realizability.** For reaction networks $N$ and $N'$ with complexes in
$\mathbb{R}^S$, on the same finite species set $S$ with finitely many reactions each, $N$ is
realizable by $N'$ exactly when for every positive rate vector $\kappa$ on $N$ there is a positive
rate vector $\kappa'$ on $N'$ such that $(N', \kappa')$ is a realization of $(N, \kappa)$: their
mass-action fields agree at every $x$ with all coordinates positive.

Source: derived here. -/
theorem isRealizableBy_iff [Fintype S] [Fintype ρ] [Fintype ρ'] {N : RealExponentNetwork S ρ}
    {N' : RealExponentNetwork S ρ'} :
    IsRealizableBy N N' ↔
      ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∃ k' : ρ' → ℝ, (∀ r, 0 < k' r) ∧ IsRealization N k N' k' :=
  Iff.rfl

/-- **Unfolding the reaction cone.** For a reaction network $N$ with complexes in $\mathbb{R}^S$
and a point $y \in \mathbb{R}^S$, the reaction cone of $N$ at $y$ is the pointed cone generated by
the reaction vectors $y' - y$ of the reactions $y \to y'$ of $N$ with source $y$.

Source: derived here. -/
theorem reactionCone_def (N : RealExponentNetwork S ρ) (y : S → ℝ) :
    reactionCone N y =
      PointedCone.hull ℝ (Set.range fun r : {r // N.src r = y} => N.reactionVector r.1) := by
  rfl

/-- **Unfolding weakly reversible deficiency zero.** An E-graph $G$ on $n$ species with finitely
many vertices (a finite directed graph without self-loops whose vertices are distinct points of
$\mathbb{R}^n$) is weakly reversible of deficiency zero exactly when its reaction network, with
one reaction per edge, is weakly reversible (every edge $y \to y'$ has a directed path of edges
back from $y'$ to $y$) and its deficiency $|V| - \ell - \dim S_G$ is $0$, for its vertex set $V$,
the number $\ell$ of connected components of its underlying undirected graph and its
stoichiometric subspace $S_G$.

Source: derived here. -/
theorem isWR0_iff {n : ℕ} {V : Type*} [Fintype V] {G : EGraph n V} :
    IsWR0 G ↔ G.network.IsWeaklyReversible ∧ G.deficiency = 0 :=
  Iff.rfl

/-- **Unfolding WR₀-realizability.** A network $N$ of finitely many reactions between complexes
in $\mathbb{R}^n$, for $n$ species, is $\mathrm{WR}_0$-realizable exactly when for every positive
rate vector $\kappa$ on $N$ there are an E-graph $G$ (a finite directed graph without self-loops
whose vertices are distinct points of $\mathbb{R}^n$) with finitely many vertices that is weakly
reversible of deficiency zero and positive rate constants $\kappa'$ on its edges such that the
system of $G$ with rates $\kappa'$ is a realization of $(N, \kappa)$: their mass-action fields
agree at every $x$ with all coordinates positive.

Source: derived here. -/
theorem isWR0Realizable_iff {n : ℕ} [Fintype ρ] {N : RealExponentNetwork (Fin n) ρ} :
    IsWR0Realizable N ↔
      ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∃ (V : Type u) (_ : Fintype V) (G : EGraph n V)
        (l : G.edges → ℝ), IsWR0 G ∧ (∀ e, 0 < l e) ∧ IsRealization N k G.network l :=
  Iff.rfl

end Unfolding

/-! ### Networks with natural-number complexes -/

namespace NatComplexes

variable {S : Type*} {ρ : Type u} {ρ' : Type v}

/-- **Weakly reversible deficiency-zero network (natural-number complexes).** A reaction network $N$
with finitely many reactions, on the species $S$, is weakly reversible of deficiency zero
($\mathrm{WR}_0$) when two conditions hold. First, $N$ is weakly reversible: for every reaction
$y \to y'$ there is a directed path of reactions of $N$ from $y'$ back to $y$. Second, $N$ has
deficiency $\delta = |V| - \ell - \dim S_N = 0$, where $V$ is the set of complexes (sources and
products of the reactions), $\ell$ counts the linkage classes (connected components of the graph on
$V$ joining two distinct complexes when one reacts to the other) and $S_N$ is the stoichiometric
subspace of $\mathbb{R}^S$ (the span of the reaction vectors $y' - y$). Complexes have
natural-number coordinates.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Definitions 2.2 and 2.3 and Section 2.3, p.
5)][buxton2025realizations] (not read; unverified), stated there for networks whose complexes are
points of $\mathbb{R}^n$ (Definition 2.1, p. 4) (not read; unverified). -/
def IsWR0 [Finite ρ] (N : ReactionNetwork S ρ) : Prop :=
  N.IsWeaklyReversible ∧ N.deficiency = 0

/-- **Realization of a mass-action system (natural-number complexes).** For mass-action systems
$(N, \kappa)$ and $(N', \kappa')$ on the same finite species set $S$, with finitely many reactions
and real rate constants, $(N', \kappa')$ is a realization of $(N, \kappa)$ when the two mass-action
fields agree on the positive orthant: $f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ for every
$x \in \mathbb{R}^S$ with $x_s > 0$ for all $s$, where
$f_{N, \kappa}(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$ sums over the reactions $y_r \to y'_r$ of
$N$ and $x^y = \prod_s x_s^{y_s}$. The networks may have different complexes and reactions;
complexes have natural-number coordinates.

Source: introduced here, for the realizations of mass-action systems of [N. Buxton, G. Craciun, A.
Deshpande and C. Pantea, *Weakly reversible deficiency zero realizations of reaction networks*
(Definition 2.6, pp. 6–7)][buxton2025realizations] (not read; unverified), which are defined there
for positive rate constants and complexes in $\mathbb{R}^n$ (Section 2.2 and Definition 2.1, p. 4)
(not read; unverified). -/
def IsRealization [Fintype S] [Fintype ρ] [Fintype ρ'] (N : ReactionNetwork S ρ) (k : ρ → ℝ)
    (N' : ReactionNetwork S ρ') (k' : ρ' → ℝ) : Prop :=
  ∀ x : S → ℝ, (∀ s, 0 < x s) → N'.massActionField k' x = N.massActionField k x

/-- **Realizability of a reaction network (natural-number complexes).** For reaction networks $N$
and $N'$ on the same finite species set $S$, with finitely many reactions, $N$ is realizable by $N'$
when for every choice of positive rate constants $\kappa$ on the reactions of $N$ there are positive
rate constants $\kappa'$ on the reactions of $N'$ with $f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ for
every $x \in \mathbb{R}^S$ with all coordinates positive, where $f$ denotes the mass-action field.
Complexes have natural-number coordinates.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Definition 2.7, p. 7)][buxton2025realizations] (not read;
unverified), stated there for networks whose complexes are points of $\mathbb{R}^n$. -/
def IsRealizableBy [Fintype S] [Fintype ρ] [Fintype ρ'] (N : ReactionNetwork S ρ)
    (N' : ReactionNetwork S ρ') : Prop :=
  ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∃ k' : ρ' → ℝ, (∀ r, 0 < k' r) ∧ IsRealization N k N' k'

/-- **WR₀-realizable reaction network (natural-number complexes).** A reaction network $N$ on a
finite species set $S$, with finitely many reactions, is $\mathrm{WR}_0$-realizable when for every
choice of positive rate constants $\kappa$ on its reactions there are a reaction network $N'$ on $S$
with finitely many reactions and positive rate constants $\kappa'$ on the reactions of $N'$ such
that $N'$ is weakly reversible (every reaction $y \to y'$ of $N'$ has a directed path of reactions
of $N'$ from $y'$ back to $y$), $N'$ has deficiency zero ($|V'| - \ell' - \dim S_{N'} = 0$, where
$V'$ is the set of complexes of $N'$, $\ell'$ is the number of its linkage classes and $S_{N'}$ is
its stoichiometric subspace), and $f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ for every
$x \in \mathbb{R}^S$ with all coordinates positive, where $f$ denotes the mass-action field.
Complexes have natural-number coordinates.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Question 2 and Section 4.1, p. 11)][buxton2025realizations] (not
read; unverified), whose Definition 4.1 (p. 11) (not read; unverified) names only weak reversibility
of $N'$; stated there for networks whose complexes are points of $\mathbb{R}^n$. -/
def IsWR0Realizable [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) : Prop :=
  ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∃ (ρ' : Type u) (_ : Fintype ρ') (N' : ReactionNetwork S ρ')
    (k' : ρ' → ℝ), IsWR0 N' ∧ (∀ r, 0 < k' r) ∧ IsRealization N k N' k'

/-- **Reaction cone of a reaction network (natural-number complexes).** The reaction cone
$\mathrm{Cone}_N(y)$ of a reaction network $N$ on the species $S$ at a complex $y$: the set of
nonnegative linear combinations of the reaction vectors $y' - y$ of the reactions $y \to y'$ of $N$
with source $y$, a cone in $\mathbb{R}^S$. It is $\{0\}$ when $y$ is the source of no reaction.
Complexes have natural-number coordinates.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Section 2.2, eq. (3), p. 4)][buxton2025realizations] (not read;
unverified), stated there for networks whose complexes are points of $\mathbb{R}^n$. -/
def reactionCone (N : ReactionNetwork S ρ) (y : S → ℕ) : PointedCone ℝ (S → ℝ) :=
  PointedCone.hull ℝ (Set.range fun r : {r // N.src r = y} =>
    fun s => (N.prod r.1 s : ℝ) - N.src r.1 s)


/-- **Unfolding realizations (natural-number complexes).** For mass-action systems $(N, \kappa)$ and
$(N', \kappa')$ on the same finite species set $S$, with finitely many reactions, $(N', \kappa')$
is a realization of $(N, \kappa)$ exactly when $f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ for every
$x \in \mathbb{R}^S$ with all coordinates positive, where
$f_{N, \kappa}(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$ is the mass-action field. Complexes have
natural-number coordinates.

Source: derived here. -/
theorem isRealization_iff [Fintype S] [Fintype ρ] [Fintype ρ'] {N : ReactionNetwork S ρ}
    {k : ρ → ℝ} {N' : ReactionNetwork S ρ'} {k' : ρ' → ℝ} :
    IsRealization N k N' k' ↔
      ∀ x : S → ℝ, (∀ s, 0 < x s) → N'.massActionField k' x = N.massActionField k x :=
  Iff.rfl

/-- **Unfolding realizability (natural-number complexes).** For reaction networks $N$ and $N'$ on
the same finite species set $S$, with finitely many reactions, $N$ is realizable by $N'$ exactly
when for every positive rate vector $\kappa$ on $N$ there is a positive rate vector $\kappa'$ on
$N'$ such that $(N', \kappa')$ is a realization of $(N, \kappa)$: their mass-action fields agree at
every $x$ with all coordinates positive. Complexes have natural-number coordinates.

Source: derived here. -/
theorem isRealizableBy_iff [Fintype S] [Fintype ρ] [Fintype ρ'] {N : ReactionNetwork S ρ}
    {N' : ReactionNetwork S ρ'} :
    IsRealizableBy N N' ↔
      ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∃ k' : ρ' → ℝ, (∀ r, 0 < k' r) ∧ IsRealization N k N' k' :=
  Iff.rfl

/-- **Unfolding the reaction cone (natural-number complexes).** For a reaction network $N$ on the
species $S$ and a complex $y$, the reaction cone of $N$ at $y$ is the pointed cone generated by the
reaction vectors $y' - y$ of the reactions $y \to y'$ of $N$ with source $y$. Complexes have
natural-number coordinates.

Source: derived here. -/
theorem reactionCone_def (N : ReactionNetwork S ρ) (y : S → ℕ) :
    reactionCone N y = PointedCone.hull ℝ (Set.range fun r : {r // N.src r = y} =>
      fun s => (N.prod r.1 s : ℝ) - N.src r.1 s) := by
  rfl

/-- **Unfolding weakly reversible deficiency zero (natural-number complexes).** A reaction network
$N$ with finitely many reactions is weakly reversible of deficiency zero exactly when it is weakly
reversible (every reaction $y \to y'$ has a directed path of reactions back from $y'$ to $y$) and
its deficiency $|V| - \ell - \dim S_N$ is $0$, for the number $|V|$ of complexes, the number $\ell$
of linkage classes and the stoichiometric subspace $S_N$. Complexes have natural-number coordinates.

Source: derived here. -/
theorem isWR0_iff [Finite ρ] {N : ReactionNetwork S ρ} :
    IsWR0 N ↔ N.IsWeaklyReversible ∧ N.deficiency = 0 :=
  Iff.rfl

/-- **Unfolding WR₀-realizability (natural-number complexes).** A reaction network $N$ on a finite
species set $S$, with finitely many reactions, is $\mathrm{WR}_0$-realizable exactly when for every
positive rate vector $\kappa$ on $N$ there are a reaction network $N'$ on $S$ with finitely many
reactions that is weakly reversible of deficiency zero and positive rate constants $\kappa'$ on $N'$
such that $(N', \kappa')$ is a realization of $(N, \kappa)$: their mass-action fields agree at every
$x$ with all coordinates positive. Complexes have natural-number coordinates.

Source: derived here. -/
theorem isWR0Realizable_iff [Fintype S] [Fintype ρ] {N : ReactionNetwork S ρ} :
    IsWR0Realizable N ↔
      ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∃ (ρ' : Type u) (_ : Fintype ρ') (N' : ReactionNetwork S ρ')
        (k' : ρ' → ℝ), IsWR0 N' ∧ (∀ r, 0 < k' r) ∧ IsRealization N k N' k' :=
  Iff.rfl

end NatComplexes

section Machinery

variable {S : Type*} [Fintype S] {ρ : Type u} [Fintype ρ]

/-- The monomial `x^y = ∏_s x_s ^ y_s` (real powers). -/
private noncomputable def mono (x y : S → ℝ) : ℝ := ∏ s, x s ^ y s

private theorem mono_pos {x : S → ℝ} (hx : ∀ s, 0 < x s) (y : S → ℝ) : 0 < mono x y :=
  Finset.prod_pos fun s _ => Real.rpow_pos_of_pos (hx s) _

/-- The weighted field `∑_r k r u(src r) (prod r - src r)`, for weights `u` on complexes. -/
private noncomputable def wField {σ : Type*} [Fintype σ] (N : RealExponentNetwork S σ)
    (k : σ → ℝ) (u : (S → ℝ) → ℝ) : S → ℝ :=
  ∑ r, (k r * u (N.src r)) • N.reactionVector r

omit [Fintype ρ] in
private theorem massActionField_eq_wField {σ : Type*} [Fintype σ] (N : RealExponentNetwork S σ)
    (k : σ → ℝ) (x : S → ℝ) : N.massActionField k x = wField N k (mono x) := rfl

omit [Fintype S] [Fintype ρ] in
private theorem wField_apply {σ : Type*} [Fintype σ] (N : RealExponentNetwork S σ) (k : σ → ℝ)
    (u : (S → ℝ) → ℝ) (s : S) :
    wField N k u s = ∑ r, k r * u (N.src r) * (N.prod r s - N.src r s) := by
  simp [wField, Finset.sum_apply, RealExponentNetwork.reactionVector]

omit [Fintype ρ] in
private theorem wField_eq_sum_indicator {σ : Type*} [Fintype σ] (N : RealExponentNetwork S σ)
    (k : σ → ℝ) (u : (S → ℝ) → ℝ) (T : Finset (S → ℝ)) (hT : ∀ r, N.src r ∈ T) :
    wField N k u = ∑ y ∈ T, u y • wField N k (fun z => if z = y then 1 else 0) := by
  simp only [wField, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (N.src r) (fun y _ hy => by simp [Ne.symm hy])
    (fun h => absurd (hT r) h)]
  simp [mul_comm]

/-- The character `t ↦ exp ⟨y, t⟩` of the additive group `S → ℝ`, written multiplicatively. -/
private noncomputable def expChar (y : S → ℝ) : Multiplicative (S → ℝ) →* ℝ where
  toFun t := Real.exp (∑ s, y s * Multiplicative.toAdd t s)
  map_one' := by simp
  map_mul' a b := by
    rw [← Real.exp_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [toAdd_mul, Pi.add_apply]
    ring

private theorem expChar_injective : Function.Injective (expChar (S := S)) := by
  classical
  intro y y' h
  funext s
  have := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single s 1))
  simpa [expChar, Pi.single_apply] using this

private theorem mono_exp (t : Multiplicative (S → ℝ)) (y : S → ℝ) :
    mono (fun s => Real.exp (Multiplicative.toAdd t s)) y = expChar y t := by
  simp only [mono, expChar, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]

omit [Fintype ρ] in
/-- **Equal fields have equal weighted fields.** Two mass-action systems with the same field on
the positive orthant have the same weighted field for every weight function on complexes. -/
private theorem wField_eq_of_isRealization {σ σ' : Type*} [Fintype σ] [Fintype σ']
    {N : RealExponentNetwork S σ} {k : σ → ℝ} {N' : RealExponentNetwork S σ'} {k' : σ' → ℝ}
    (h : ∀ x : S → ℝ, (∀ s, 0 < x s) → N'.massActionField k' x = N.massActionField k x)
    (u : (S → ℝ) → ℝ) : wField N' k' u = wField N k u := by
  let T : Finset (S → ℝ) := univ.image N.src ∪ univ.image N'.src
  have hT : ∀ r, N.src r ∈ T := fun r =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  have hT' : ∀ r, N'.src r ∈ T := fun r =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  have hli := (linearIndependent_monoidHom (Multiplicative (S → ℝ)) ℝ).comp expChar
    expChar_injective
  have hw : ∀ y ∈ T, wField N' k' (fun z => if z = y then 1 else 0) =
      wField N k (fun z => if z = y then 1 else 0) := by
    intro y hy
    funext s
    have hsum : ∑ y ∈ T, (wField N' k' (fun z => if z = y then 1 else 0) s -
        wField N k (fun z => if z = y then 1 else 0) s) • ⇑(expChar y) = 0 := by
      funext t
      have hx := congrFun (h (fun s => Real.exp (Multiplicative.toAdd t s))
        fun s => Real.exp_pos _) s
      rw [massActionField_eq_wField, massActionField_eq_wField,
        wField_eq_sum_indicator N' k' _ T hT', wField_eq_sum_indicator N k _ T hT] at hx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mono_exp] at hx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      simpa only [mul_comm] using hx
    exact sub_eq_zero.1 (linearIndependent_iff'.1 hli T _ hsum y hy)
  rw [wField_eq_sum_indicator N' k' u T hT', wField_eq_sum_indicator N k u T hT]
  exact Finset.sum_congr rfl fun y hy => by rw [hw y hy]

/-- Deficiency zero in linear form: every weighting of the reactions with zero net reaction
vector has zero net change against every function on complexes. -/
private def LF {σ : Type*} [Fintype σ] (M : RealExponentNetwork S σ) : Prop :=
  ∀ α : σ → ℝ, ∑ r, α r • M.reactionVector r = 0 →
    ∀ η : (S → ℝ) → ℝ, ∑ r, α r * (η (M.prod r) - η (M.src r)) = 0

omit [Fintype S] in
/-- A directed reaction path from `y` to `y'` gives weights on the reactions whose reaction
vectors add up to `y' - y` and whose complex differences add up to `η y' - η y` for every `η`. -/
private theorem exists_path_weights (M : RealExponentNetwork S ρ) {y y' : S → ℝ}
    (h : Relation.ReflTransGen M.Reacts y y') :
    ∃ α : ρ → ℝ, ∑ r, α r • M.reactionVector r = y' - y ∧
      ∀ η : (S → ℝ) → ℝ, ∑ r, α r * (η (M.prod r) - η (M.src r)) = η y' - η y := by
  classical
  induction h with
  | refl => exact ⟨0, by simp, fun η => by simp⟩
  | tail _ hbc ih =>
    obtain ⟨α, h₁, h₂⟩ := ih
    obtain ⟨r, hr₁, hr₂⟩ := hbc
    refine ⟨α + Pi.single r 1, ?_, fun η => ?_⟩
    · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, h₁]
      rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
      simp only [Pi.single_eq_same, one_smul, RealExponentNetwork.reactionVector, hr₁, hr₂]
      abel
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₂]
      rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
      simp only [Pi.single_eq_same, one_mul, hr₁, hr₂]
      ring

omit [Fintype S] in
/-- **Independence of the reaction vectors leaving a complex.** Let `M` have deficiency zero in
linear form, and let `a i (p i - y)` be weighted vectors from a complex `y` to complexes `p i`
that `M` reaches from `y`. If they add up to `0`, then so do the weighted differences
`a i (η (p i) - η y)` for every function `η` on complexes. -/
private theorem sum_mul_sub_eq_zero_of_lf {M : RealExponentNetwork S ρ} (hM : LF M)
    {ι : Type*} [Fintype ι] {y : S → ℝ} {p : ι → S → ℝ} {a : ι → ℝ}
    (hp : ∀ i, a i ≠ 0 → Relation.ReflTransGen M.Reacts y (p i))
    (hsum : ∑ i, a i • (p i - y) = 0) (η : (S → ℝ) → ℝ) :
    ∑ i, a i * (η (p i) - η y) = 0 := by
  have hex : ∀ i, ∃ α : ρ → ℝ, a i ≠ 0 →
      ∑ r, α r • M.reactionVector r = p i - y ∧
        ∀ η : (S → ℝ) → ℝ, ∑ r, α r * (η (M.prod r) - η (M.src r)) = η (p i) - η y := by
    intro i
    by_cases hi : a i = 0
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨α, h₁, h₂⟩ := exists_path_weights M (hp i hi)
      exact ⟨α, fun _ => ⟨h₁, h₂⟩⟩
  choose α hα using hex
  let β : ρ → ℝ := fun r => ∑ i, a i * α i r
  have hβ : ∑ r, β r • M.reactionVector r = 0 := by
    have e : ∀ i, a i • ∑ r, α i r • M.reactionVector r = a i • (p i - y) := by
      intro i
      by_cases hi : a i = 0
      · simp [hi]
      · rw [((hα i) hi).1]
    simp only [β, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, e, hsum]
  have hη := hM β hβ η
  have e2 : ∀ i, a i * ∑ r, α i r * (η (M.prod r) - η (M.src r)) = a i * (η (p i) - η y) := by
    intro i
    by_cases hi : a i = 0
    · simp [hi]
    · rw [((hα i) hi).2]
  simp only [β, Finset.sum_mul, mul_assoc] at hη
  rw [Finset.sum_comm] at hη
  simpa only [← Finset.mul_sum, e2] using hη

/-- The indicator form of `sum_mul_sub_eq_zero_of_lf`: for every `y' ≠ y` the weights `a i`
with `p i = y'` add up to `0`. -/
private theorem sum_filter_eq_zero_of_lf {M : RealExponentNetwork S ρ} (hM : LF M)
    {ι : Type*} [Fintype ι] {y : S → ℝ} {p : ι → S → ℝ} {a : ι → ℝ}
    (hp : ∀ i, a i ≠ 0 → Relation.ReflTransGen M.Reacts y (p i))
    (hsum : ∑ i, a i • (p i - y) = 0) {y' : S → ℝ} (hy' : y' ≠ y) :
    ∑ i ∈ univ.filter (fun i => p i = y'), a i = 0 := by
  have h := sum_mul_sub_eq_zero_of_lf hM hp hsum (fun z => if z = y' then 1 else 0)
  simp only [ite_eq_right hy'.symm, sub_zero, mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_filter]
  exact h

/-- Complex balance of `(M, k)` at the point `c`: at every complex the rates of the reactions
leaving it and of those entering it have the same sum. -/
private def IsCB {σ : Type*} [Fintype σ] (M : RealExponentNetwork S σ) (k : σ → ℝ)
    (c : S → ℝ) : Prop :=
  ∀ z : S → ℝ, ∑ r ∈ univ.filter (fun r => M.src r = z), k r * mono c (M.src r) =
    ∑ r ∈ univ.filter (fun r => M.prod r = z), k r * mono c (M.src r)

-- The same fiberwise argument as main's `ReactionNetwork.sum_rate_mul_prod_eq`
-- (`ComplexBalanced`), for complexes in `ℝ^S`.
/-- Under complex balance the rates weight any function of the products and of the sources
equally. -/
private theorem sum_mul_prod_eq_of_isCB {M : RealExponentNetwork S ρ} {k : ρ → ℝ}
    {c : S → ℝ} (h : IsCB M k c) (g : (S → ℝ) → ℝ) :
    ∑ r, k r * mono c (M.src r) * g (M.prod r) = ∑ r, k r * mono c (M.src r) * g (M.src r) := by
  let T : Finset (S → ℝ) := univ.image M.src ∪ univ.image M.prod
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := T) (g := M.prod)
      (fun r _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))),
    ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := T) (g := M.src)
      (fun r _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e₁ : ∑ r ∈ univ.filter (fun r => M.prod r = z), k r * mono c (M.src r) * g (M.prod r) =
      (∑ r ∈ univ.filter (fun r => M.prod r = z), k r * mono c (M.src r)) * g z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2]
  have e₂ : ∑ r ∈ univ.filter (fun r => M.src r = z), k r * mono c (M.src r) * g (M.src r) =
      (∑ r ∈ univ.filter (fun r => M.src r = z), k r * mono c (M.src r)) * g z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2]
  rw [e₁, e₂, h z]

/-- Complex balance at `c` makes the weighted field of `z ↦ c^z` restricted to a set `P` of
complexes vanish, when every reaction has both ends in `P` or both outside. -/
private theorem wField_restrict_eq_zero {M : RealExponentNetwork S ρ} {k : ρ → ℝ}
    {c : S → ℝ} (hcb : IsCB M k c) {P : (S → ℝ) → Prop} [DecidablePred P]
    (hP : ∀ r, P (M.src r) ↔ P (M.prod r)) :
    wField M k (fun z => if P z then mono c z else 0) = 0 := by
  funext s
  have h := sum_mul_prod_eq_of_isCB hcb (fun z => if P z then z s else 0)
  have e : ∀ r, k r * (if P (M.src r) then mono c (M.src r) else 0) *
      (M.prod r s - M.src r s) = k r * mono c (M.src r) * (if P (M.prod r) then
        M.prod r s else 0) - k r * mono c (M.src r) * (if P (M.src r) then M.src r s else 0) := by
    intro r
    by_cases h₁ : P (M.src r)
    · have h₂ : P (M.prod r) := (hP r).1 h₁
      simp only [h₁, h₂, ite_true]
      ring
    · have h₂ : ¬ P (M.prod r) := fun h => h₁ ((hP r).2 h)
      simp [h₁, h₂]
  simp only [wField_apply, e, Finset.sum_sub_distrib, h, sub_self, Pi.zero_apply]

omit [Fintype S] in
/-- **The zero set is closed under predecessors.** For a network of deficiency zero (in linear
form) with positive rate constants and nonnegative weights `u` whose weighted field vanishes, if
the product of a reaction has weight `0` then so does its source. -/
private theorem src_eq_zero_of_wField_eq_zero {M : RealExponentNetwork S ρ} (hM : LF M)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {u : (S → ℝ) → ℝ} (hu : ∀ z, 0 ≤ u z)
    (h0 : wField M k u = 0) {r : ρ} (hr : u (M.prod r) = 0) : u (M.src r) = 0 := by
  classical
  have hη := hM _ h0 (fun z => if z = M.prod r then 1 else 0)
  have e : ∀ q, k q * u (M.src q) * ((if M.prod q = M.prod r then (1 : ℝ) else 0) -
      (if M.src q = M.prod r then 1 else 0)) =
        if M.prod q = M.prod r then k q * u (M.src q) else 0 := by
    intro q
    by_cases h₁ : M.src q = M.prod r
    · simp [h₁, hr]
    · simp [h₁]
  simp only [e] at hη
  rw [Finset.sum_eq_zero_iff_of_nonneg fun q _ => by
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (hk q).le (hu _)] at hη
  have := hη r (Finset.mem_univ r)
  rw [ite_eq_left rfl] at this
  exact (mul_eq_zero.1 this).resolve_left (hk r).ne'

omit [Fintype S] [Fintype ρ] in
/-- In a weakly reversible network the complexes reachable from `y` contain both ends of a
reaction or neither. -/
private theorem reflTransGen_src_iff_prod {M : RealExponentNetwork S ρ}
    (hM : M.IsWeaklyReversible) (y : S → ℝ) (r : ρ) :
    Relation.ReflTransGen M.Reacts y (M.src r) ↔ Relation.ReflTransGen M.Reacts y (M.prod r) :=
  ⟨fun h => h.tail ⟨r, rfl, rfl⟩, fun h => h.trans (hM r)⟩

omit [Fintype S] [Fintype ρ] in
-- The same argument as main's `ReactionNetwork.IsWeaklyReversible.reflTransGen_symm`
-- (`DeficiencyZero/API`), for complexes in `ℝ^S`.
/-- In a weakly reversible network, reachability is symmetric. -/
private theorem reflTransGen_symm {M : RealExponentNetwork S ρ} (hM : M.IsWeaklyReversible)
    {y y' : S → ℝ} (h : Relation.ReflTransGen M.Reacts y y') :
    Relation.ReflTransGen M.Reacts y' y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨r, rfl, rfl⟩ := hbc
    exact (hM r).trans ih

/-- The weighted field of the indicator of `y` is the net reaction vector of `y`. -/
private theorem wField_indicator (N : RealExponentNetwork S ρ) (k : ρ → ℝ) (y : S → ℝ) :
    wField N k (fun z => if z = y then 1 else 0) =
      ∑ r, (if N.src r = y then k r else 0) • (N.prod r - y) := by
  simp only [wField]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : N.src r = y
  · simp [h, RealExponentNetwork.reactionVector]
  · simp [h]

/-- A positive-rate network reacts from `y` to `y'` exactly when the rate constants of its
reactions `y → y'` have a positive sum. -/
private theorem reacts_iff_sum_pos {N : RealExponentNetwork S ρ} {k : ρ → ℝ}
    (hk : ∀ r, 0 < k r) (y y' : S → ℝ) :
    N.Reacts y y' ↔ 0 < ∑ r ∈ univ.filter (fun r => N.src r = y ∧ N.prod r = y'), k r := by
  constructor
  · rintro ⟨r, hr, hr'⟩
    exact Finset.sum_pos (fun i _ => hk i) ⟨r, by simp [hr, hr']⟩
  · intro h
    by_contra hn
    rw [Finset.sum_eq_zero fun r hr => absurd ⟨r, (Finset.mem_filter.1 hr).2⟩ hn] at h
    exact lt_irrefl _ h

/-- Three properties of the networks studied here: weak reversibility,
deficiency zero in linear form, and a positive complex-balanced point for every positive rate
vector. -/
private def Good {σ : Type*} [Fintype σ] (M : RealExponentNetwork S σ) : Prop :=
  M.IsWeaklyReversible ∧ LF M ∧
    ∀ k : σ → ℝ, (∀ r, 0 < k r) → ∃ c : S → ℝ, (∀ s, 0 < c s) ∧ IsCB M k c

/-- **Equal rate sums.** A good system and a deficiency-zero system with the same weighted fields
have the same rate-constant sums on every pair of distinct complexes. -/
private theorem sum_eq_of_good {σ : Type*} [Fintype σ] {M : RealExponentNetwork S ρ}
    {M' : RealExponentNetwork S σ} (hM : Good M) (hM' : LF M') {k : ρ → ℝ} {k' : σ → ℝ}
    (hk : ∀ r, 0 < k r) (hk' : ∀ r, 0 < k' r) (hW : ∀ u, wField M' k' u = wField M k u)
    {y y' : S → ℝ} (hyy' : y ≠ y') :
    ∑ r ∈ univ.filter (fun r => M.src r = y ∧ M.prod r = y'), k r =
      ∑ r ∈ univ.filter (fun r => M'.src r = y ∧ M'.prod r = y'), k' r := by
  classical
  obtain ⟨c, hc, hcb⟩ := hM.2.2 k hk
  let P : (S → ℝ) → Prop := Relation.ReflTransGen M.Reacts y
  let u : (S → ℝ) → ℝ := fun z => if P z then mono c z else 0
  have hu0 : ∀ z, 0 ≤ u z := fun z => by
    simp only [u]
    split_ifs
    · exact (mono_pos hc z).le
    · exact le_rfl
  have hupos : 0 < u y := by
    simp only [u, P, Relation.ReflTransGen.refl, ite_true]
    exact mono_pos hc y
  have hW' : wField M' k' u = 0 := by
    rw [hW]
    exact wField_restrict_eq_zero hcb (reflTransGen_src_iff_prod hM.1 y)
  have hreach : ∀ r', M'.src r' = y → P (M'.prod r') := by
    intro r' hr'
    by_contra hP
    have h0 := src_eq_zero_of_wField_eq_zero hM' hk' hu0 hW' (r := r')
      (by simp only [u, hP, ite_false])
    rw [hr'] at h0
    exact hupos.ne' h0
  have hw := hW (fun z => if z = y then 1 else 0)
  rw [wField_indicator, wField_indicator] at hw
  have key := sum_filter_eq_zero_of_lf hM.2.1 (ι := ρ ⊕ σ) (y := y)
    (p := Sum.elim M.prod M'.prod)
    (a := Sum.elim (fun r => if M.src r = y then k r else 0)
      (fun r => if M'.src r = y then -k' r else 0)) ?_ ?_ hyy'.symm
  · rw [Finset.sum_filter, Fintype.sum_sum_type] at key
    rw [Finset.sum_filter, Finset.sum_filter]
    refine sub_eq_zero.1 (Eq.trans ?_ key)
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ => ?_ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp_all
  · rintro (r | r) hr
    · simp only [Sum.elim_inl, ne_eq, ite_eq_right_iff, Classical.not_imp] at hr
      exact Relation.ReflTransGen.single ⟨r, hr.1, rfl⟩
    · simp only [Sum.elim_inr, ne_eq, ite_eq_right_iff, Classical.not_imp] at hr
      exact hreach r hr.1
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e : ∀ r, (if M'.src r = y then -k' r else 0) • (M'.prod r - y) =
        -((if M'.src r = y then k' r else 0) • (M'.prod r - y)) := fun r => by
      split_ifs <;> simp
    simp only [e, Finset.sum_neg_distrib, hw, add_neg_cancel]

omit [Fintype S] in
/-- The weighted field is linear in the rate constants. -/
private theorem wField_linear (N : RealExponentNetwork S ρ) (a b : ℝ) (κ κ' : ρ → ℝ)
    (u : (S → ℝ) → ℝ) :
    wField N (fun r => a * κ r + b * κ' r) u = a • wField N κ u + b • wField N κ' u := by
  simp only [wField, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  ring

omit [Fintype S] in
/-- The weighted field depends only on the rate constants of the reactions whose sources carry a
nonzero weight. -/
private theorem wField_congr (N : RealExponentNetwork S ρ) {κ κ' : ρ → ℝ}
    {u : (S → ℝ) → ℝ} (h : ∀ r, u (N.src r) ≠ 0 → κ' r = κ r) :
    wField N κ' u = wField N κ u := by
  simp only [wField]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hu : u (N.src r) = 0
  · simp [hu]
  · rw [h r hu]

/-- **One source at a time.** Let `(M, k)` and `(M', k')` be good systems with positive rate
constants and the weighted fields of `(N, κ)` and `(N, κ')`, where `κ` and `κ'` agree on every
reaction whose source is not `y₀`. Then every reaction `z → t` of `M'` joins complexes that `M`
connects by a directed path from `z` to `t`. -/
private theorem reflTransGen_of_reacts_of_eq_off {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂]
    {N : RealExponentNetwork S ρ} {κ κ' : ρ → ℝ} {y₀ : S → ℝ}
    (hκ : ∀ r, N.src r ≠ y₀ → κ' r = κ r) {M : RealExponentNetwork S ρ₁} {k : ρ₁ → ℝ}
    (hM : Good M) (hk : ∀ r, 0 < k r) (hMN : ∀ u, wField M k u = wField N κ u)
    {M' : RealExponentNetwork S ρ₂} {k' : ρ₂ → ℝ} (hM' : Good M') (hk' : ∀ r, 0 < k' r)
    (hM'N : ∀ u, wField M' k' u = wField N κ' u) {z t : S → ℝ} (hzt : M'.Reacts z t) :
    Relation.ReflTransGen M.Reacts z t := by
  classical
  obtain ⟨c, hc, hcb⟩ := hM.2.2 k hk
  -- For a base point `b` whose class avoids `y₀`, `M'` cannot leave the class of `b`.
  have hfwd : ∀ b, ¬ Relation.ReflTransGen M.Reacts b y₀ →
      ∀ r, Relation.ReflTransGen M.Reacts b (M'.src r) →
        Relation.ReflTransGen M.Reacts b (M'.prod r) := by
    intro b hb r hr
    let P : (S → ℝ) → Prop := Relation.ReflTransGen M.Reacts b
    let u : (S → ℝ) → ℝ := fun v => if P v then mono c v else 0
    have hu0 : ∀ v, 0 ≤ u v := fun v => by
      simp only [u]
      split_ifs
      · exact (mono_pos hc v).le
      · exact le_rfl
    have hW : wField M' k' u = 0 := by
      rw [hM'N, wField_congr N fun r' hr' => hκ r' fun h => hr' (by simp [u, P, h, hb]),
        ← hMN]
      exact wField_restrict_eq_zero hcb (reflTransGen_src_iff_prod hM.1 b)
    by_contra hP
    have h0 := src_eq_zero_of_wField_eq_zero hM'.2.1 hk' hu0 hW (r := r)
      (by simp only [u, P, hP, ite_false])
    simp only [u, P, hr, ite_true] at h0
    exact (mono_pos hc _).ne' h0
  obtain ⟨r, rfl, rfl⟩ := hzt
  by_cases hz : Relation.ReflTransGen M.Reacts (M'.src r) y₀
  · by_cases ht : Relation.ReflTransGen M.Reacts (M'.prod r) y₀
    · exact hz.trans (reflTransGen_symm hM.1 ht)
    · -- the return path of `M'` from the product to the source stays in the class of the product
      have hstay : ∀ a, Relation.ReflTransGen M'.Reacts (M'.prod r) a →
          Relation.ReflTransGen M.Reacts (M'.prod r) a := by
        intro a ha
        induction ha with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hbc ih =>
          obtain ⟨r', rfl, rfl⟩ := hbc
          exact hfwd _ ht r' ih
      exact reflTransGen_symm hM.1 (hstay _ (hM'.1 r))
  · exact hfwd _ hz r Relation.ReflTransGen.refl

/-- At every positive rate vector, `(N, κ)` has the weighted field of a good system with positive
rate constants and reactions indexed in the universe of the reactions of `N`. -/
private def GoodRealizable (N : RealExponentNetwork S ρ) : Prop :=
  ∀ κ : ρ → ℝ, (∀ r, 0 < κ r) → ∃ (σ : Type u) (_ : Fintype σ) (M : RealExponentNetwork S σ)
    (l : σ → ℝ), Good M ∧ (∀ r, 0 < l r) ∧ ∀ w, wField M l w = wField N κ w

/-- **Reachability does not depend on the rate constants.** For a good-realizable network `N`,
let `(M, k)` and `(M', k')` be good systems with the weighted fields of `(N, κ)` and `(N, κ')`.
Then every reaction `z → t` of `M'` joins complexes that `M` connects by a directed path. -/
private theorem reflTransGen_of_goodRealizable {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂]
    {N : RealExponentNetwork S ρ} (hN : GoodRealizable N) {κ κ' : ρ → ℝ}
    (hκ : ∀ r, 0 < κ r) (hκ' : ∀ r, 0 < κ' r) {M : RealExponentNetwork S ρ₁} {k : ρ₁ → ℝ}
    (hM : Good M) (hk : ∀ r, 0 < k r) (hMN : ∀ w, wField M k w = wField N κ w)
    {M' : RealExponentNetwork S ρ₂} {k' : ρ₂ → ℝ} (hM' : Good M') (hk' : ∀ r, 0 < k' r)
    (hM'N : ∀ w, wField M' k' w = wField N κ' w) {z t : S → ℝ} (hzt : M'.Reacts z t) :
    Relation.ReflTransGen M.Reacts z t := by
  let κA : Finset (S → ℝ) → ρ → ℝ := fun A r => if N.src r ∈ A then κ' r else κ r
  have hκA : ∀ A r, 0 < κA A r := fun A r => by
    simp only [κA]
    split_ifs
    · exact hκ' r
    · exact hκ r
  have key : ∀ A : Finset (S → ℝ), ∀ (σ : Type u) (_ : Fintype σ)
      (L : RealExponentNetwork S σ) (l : σ → ℝ), Good L → (∀ r, 0 < l r) →
        (∀ w, wField L l w = wField N (κA A) w) →
          ∀ z t, L.Reacts z t → Relation.ReflTransGen M.Reacts z t := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro σ _ L l hL hl hLN z t hzt
      exact reflTransGen_of_reacts_of_eq_off (y₀ := z) (fun r _ => by simp [κA]) hM hk hMN hL
        hl hLN hzt
    | insert a A ha ih =>
      intro σ _ L l hL hl hLN z t hzt
      obtain ⟨σ₁, _, L₁, l₁, hL₁, hl₁, hL₁N⟩ := hN (κA A) (hκA A)
      have h₁ : ∀ z t, L.Reacts z t → Relation.ReflTransGen L₁.Reacts z t := fun z t h =>
        reflTransGen_of_reacts_of_eq_off (y₀ := a) (fun r hr => by
          simp only [κA, Finset.mem_insert, hr, false_or]) hL₁ hl₁ hL₁N hL hl hLN h
      exact Relation.ReflTransGen.lift' id (ih σ₁ inferInstance L₁ l₁ hL₁ hl₁ hL₁N) z t
        (h₁ z t hzt)
  let A : Finset (S → ℝ) := univ.image N.src
  have hA : κA A = κ' := funext fun r => by simp [κA, A]
  obtain ⟨σ₁, _, L₁, l₁, hL₁, hl₁, hL₁N⟩ := hN κ' hκ'
  have h₁ : ∀ z t, M'.Reacts z t → Relation.ReflTransGen L₁.Reacts z t := fun z t h =>
    reflTransGen_of_reacts_of_eq_off (y₀ := z) (fun r _ => rfl) hL₁ hl₁ hL₁N hM' hk' hM'N h
  exact Relation.ReflTransGen.lift' id (key A σ₁ inferInstance L₁ l₁ hL₁ hl₁ (hA ▸ hL₁N)) z t
    (h₁ z t hzt)

/-- Summing `g r (η (prod r) - η y)` over the reactions with source `y`, for the indicator `η`
of `y' ≠ y`, gives the sum of `g` over the reactions `y → y'`. -/
private theorem sum_ite_mul_sub_eq_sum_filter {τ : Type*} [Fintype τ]
    (L : RealExponentNetwork S τ) (g : τ → ℝ) {y y' : S → ℝ} (η : (S → ℝ) → ℝ)
    (hη : ∀ z, η z = if z = y' then 1 else 0) (hyy' : y ≠ y') :
    ∑ r, (if L.src r = y then g r else 0) * (η (L.prod r) - η y) =
      ∑ r ∈ univ.filter (fun r => L.src r = y ∧ L.prod r = y'), g r := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hη, hη, ite_eq_right hyy', sub_zero]
  split_ifs <;> simp_all

omit [Fintype S] [Fintype ρ] in
/-- Two positive rate vectors can be extrapolated a little beyond the first:
`(1 + t) κ - t κ'` stays positive for some `t > 0`. -/
private theorem exists_extrapolation_pos [Finite ρ] {κ κ' : ρ → ℝ} (hκ : ∀ r, 0 < κ r) :
    ∃ t : ℝ, 0 < t ∧ ∀ r, 0 < (1 + t) * κ r - t * κ' r := by
  have h : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ r, 0 < (1 + t) * κ r - t * κ' r := by
    rw [Filter.eventually_all]
    intro r
    have hc : ContinuousAt (fun t : ℝ => (1 + t) * κ r - t * κ' r) 0 := by fun_prop
    have h0 : (0 : ℝ) < (1 + 0) * κ r - 0 * κ' r := by simpa using hκ r
    exact nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds h0))
  obtain ⟨t, ht, ht'⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨t, ht', ht⟩

/-- **The reactions do not depend on the rate constants.** For a good-realizable network `N`,
any two good systems `(M, k)` and `(M', k')` with the weighted fields of `(N, κ)` and `(N, κ')`
have the same reactions between distinct complexes; this is the one-way half. -/
private theorem reacts_of_reacts_of_goodRealizable {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂]
    {N : RealExponentNetwork S ρ} (hN : GoodRealizable N) {κ κ' : ρ → ℝ}
    (hκ : ∀ r, 0 < κ r) (hκ' : ∀ r, 0 < κ' r) {M : RealExponentNetwork S ρ₁} {k : ρ₁ → ℝ}
    (hM : Good M) (hk : ∀ r, 0 < k r) (hMN : ∀ w, wField M k w = wField N κ w)
    {M' : RealExponentNetwork S ρ₂} {k' : ρ₂ → ℝ} (hM' : Good M') (hk' : ∀ r, 0 < k' r)
    (hM'N : ∀ w, wField M' k' w = wField N κ' w) {y y' : S → ℝ} (hyy' : y ≠ y')
    (h' : M'.Reacts y y') : M.Reacts y y' := by
  obtain ⟨t, ht, ht'⟩ := exists_extrapolation_pos (κ' := κ') hκ
  let κ'' : ρ → ℝ := fun r => (1 + t) * κ r + (-t) * κ' r
  have hκ'' : ∀ r, 0 < κ'' r := fun r => by simpa [κ'', sub_eq_add_neg] using ht' r
  obtain ⟨σ, _, M'', k'', hM'', hk'', hM''N⟩ := hN κ'' hκ''
  -- the three net reaction vectors at `y`
  have hw : wField M'' k'' (fun z => if z = y then 1 else 0) =
      (1 + t) • wField M k (fun z => if z = y then 1 else 0) +
        (-t) • wField M' k' (fun z => if z = y then 1 else 0) := by
    rw [hM''N, wField_linear, hMN, hM'N]
  rw [wField_indicator, wField_indicator, wField_indicator] at hw
  let p : σ ⊕ (ρ₁ ⊕ ρ₂) → S → ℝ := Sum.elim M''.prod (Sum.elim M.prod M'.prod)
  let a : σ ⊕ (ρ₁ ⊕ ρ₂) → ℝ := Sum.elim (fun r => if M''.src r = y then k'' r else 0)
    (Sum.elim (fun r => if M.src r = y then -((1 + t) * k r) else 0)
      (fun r => if M'.src r = y then t * k' r else 0))
  have hp : ∀ i, a i ≠ 0 → Relation.ReflTransGen M.Reacts y (p i) := by
    rintro (r | r | r) hr <;> simp only [a, p, Sum.elim_inl, Sum.elim_inr, ne_eq,
      ite_eq_right_iff, Classical.not_imp] at hr ⊢
    · exact reflTransGen_of_goodRealizable hN hκ hκ'' hM hk hMN hM'' hk'' hM''N
        ⟨r, hr.1, rfl⟩
    · exact Relation.ReflTransGen.single ⟨r, hr.1, rfl⟩
    · exact reflTransGen_of_goodRealizable hN hκ hκ' hM hk hMN hM' hk' hM'N ⟨r, hr.1, rfl⟩
  have hsum : ∑ i, a i • (p i - y) = 0 := by
    simp only [Fintype.sum_sum_type, a, p, Sum.elim_inl, Sum.elim_inr]
    have e₁ : ∀ r, (if M.src r = y then -((1 + t) * k r) else 0) • (M.prod r - y) =
        -((1 + t) • ((if M.src r = y then k r else 0) • (M.prod r - y))) :=
      fun r => by split_ifs <;> simp [mul_smul]
    have e₂ : ∀ r, (if M'.src r = y then t * k' r else 0) • (M'.prod r - y) =
        -((-t) • ((if M'.src r = y then k' r else 0) • (M'.prod r - y))) :=
      fun r => by split_ifs <;> simp [mul_smul]
    simp only [e₁, e₂, Finset.sum_neg_distrib, ← Finset.smul_sum, hw]
    abel
  let η : (S → ℝ) → ℝ := fun z => if z = y' then 1 else 0
  have key := sum_mul_sub_eq_zero_of_lf hM.2.1 hp hsum η
  simp only [Fintype.sum_sum_type, a, p, Sum.elim_inl, Sum.elim_inr] at key
  have e₁ : ∀ r, (if M.src r = y then -((1 + t) * k r) else 0) =
      if M.src r = y then (-(1 + t)) * k r else 0 := fun r => by split_ifs <;> ring
  simp only [e₁] at key
  rw [sum_ite_mul_sub_eq_sum_filter M'' k'' η (fun _ => rfl) hyy',
    sum_ite_mul_sub_eq_sum_filter M (fun r => (-(1 + t)) * k r) η (fun _ => rfl) hyy',
    sum_ite_mul_sub_eq_sum_filter M' (fun r => t * k' r) η (fun _ => rfl) hyy',
    ← Finset.mul_sum, ← Finset.mul_sum] at key
  have hpos' : 0 < ∑ r ∈ univ.filter (fun r => M'.src r = y ∧ M'.prod r = y'), k' r :=
    (reacts_iff_sum_pos hk' y y').1 h'
  have hnn'' : 0 ≤ ∑ r ∈ univ.filter (fun r => M''.src r = y ∧ M''.prod r = y'), k'' r :=
    Finset.sum_nonneg fun r _ => (hk'' r).le
  by_contra hn
  have h0 : ∑ r ∈ univ.filter (fun r => M.src r = y ∧ M.prod r = y'), k r = 0 := by
    have := (reacts_iff_sum_pos hk y y').not.1 hn
    exact le_antisymm (not_lt.1 this) (Finset.sum_nonneg fun r _ => (hk r).le)
  rw [h0, mul_zero, zero_add] at key
  nlinarith

/-- The mass-action field regrouped by pairs of complexes `(y, y')`: each pair contributes the
sum of the rate constants of the reactions `y → y'`, over any finite set of pairs containing
every reaction's pair. -/
private theorem massActionField_eq_sum_pairs (N : RealExponentNetwork S ρ) (k : ρ → ℝ)
    (x : S → ℝ) (s : S) (T : Finset ((S → ℝ) × (S → ℝ)))
    (hT : ∀ r, (N.src r, N.prod r) ∈ T) :
    N.massActionField k x s = ∑ q ∈ T,
      (∑ r ∈ univ.filter (fun r => N.src r = q.1 ∧ N.prod r = q.2), k r) * mono x q.1 *
        (q.2 s - q.1 s) := by
  rw [massActionField_eq_wField, wField_apply, ← Finset.sum_fiberwise_of_maps_to
    (s := univ) (t := T) (g := fun r => (N.src r, N.prod r)) fun r _ => hT r]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr (by ext r; simp [Prod.ext_iff]) fun r hr => ?_
  obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hr).2
  rw [h₁, h₂]

/-- Two mass-action systems whose rate constants have the same sums on every pair of distinct
complexes have the same field. -/
private theorem massActionField_eq_of_sum_eq {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂]
    {A : RealExponentNetwork S ρ₁} {B : RealExponentNetwork S ρ₂} {a : ρ₁ → ℝ} {b : ρ₂ → ℝ}
    (h : ∀ y y', y ≠ y' →
      ∑ r ∈ univ.filter (fun r => A.src r = y ∧ A.prod r = y'), a r =
        ∑ r ∈ univ.filter (fun r => B.src r = y ∧ B.prod r = y'), b r) :
    A.massActionField a = B.massActionField b := by
  funext x s
  let T : Finset ((S → ℝ) × (S → ℝ)) :=
    univ.image (fun r => (A.src r, A.prod r)) ∪ univ.image (fun r => (B.src r, B.prod r))
  have hA : ∀ r, (A.src r, A.prod r) ∈ T := fun r =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  have hB : ∀ r, (B.src r, B.prod r) ∈ T := fun r =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  rw [massActionField_eq_sum_pairs A a x s T hA, massActionField_eq_sum_pairs B b x s T hB]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q.1 = q.2
  · simp [hq]
  · rw [h q.1 q.2 hq]

/-- **Moving rate constants to a network with the same reactions.** If `L` and `M` have the same
reactions between distinct complexes and `M` has positive rate constants `k`, then `L` has
positive rate constants with the same mass-action field. -/
private theorem exists_pos_massActionField_eq {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂]
    {M : RealExponentNetwork S ρ₁} {k : ρ₁ → ℝ} (hk : ∀ r, 0 < k r)
    {L : RealExponentNetwork S ρ₂} (h : ∀ y y', y ≠ y' → (L.Reacts y y' ↔ M.Reacts y y')) :
    ∃ l : ρ₂ → ℝ, (∀ r, 0 < l r) ∧ L.massActionField l = M.massActionField k := by
  let K : (S → ℝ) → (S → ℝ) → ℝ := fun y y' =>
    ∑ r ∈ univ.filter (fun r => M.src r = y ∧ M.prod r = y'), k r
  let F : (S → ℝ) → (S → ℝ) → Finset ρ₂ := fun y y' =>
    univ.filter (fun r => L.src r = y ∧ L.prod r = y')
  let l : ρ₂ → ℝ := fun r =>
    if L.src r = L.prod r then 1 else K (L.src r) (L.prod r) / (F (L.src r) (L.prod r)).card
  have hF : ∀ r, r ∈ F (L.src r) (L.prod r) := fun r => by simp [F]
  refine ⟨l, fun r => ?_, massActionField_eq_of_sum_eq fun y y' hyy' => ?_⟩
  · simp only [l]
    split_ifs with hr
    · exact one_pos
    · refine div_pos ((reacts_iff_sum_pos hk _ _).1 ((h _ _ hr).1 ⟨r, rfl, rfl⟩)) ?_
      exact_mod_cast Finset.card_pos.2 ⟨r, hF r⟩
  · change ∑ r ∈ F y y', l r = K y y'
    by_cases hne : (F y y').Nonempty
    · have e : ∀ r ∈ F y y', l r = K y y' / (F y y').card := by
        intro r hr
        obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hr).2
        simp only [l, h₁, h₂, ite_eq_right hyy']
      rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
      field_simp [(Finset.card_pos.2 hne).ne']
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      refine (Finset.sum_eq_zero fun r hr => ?_).symm
      exact absurd (Finset.nonempty_of_ne_empty fun h0 => by
        have hM : M.Reacts y y' := ⟨r, (Finset.mem_filter.1 hr).2⟩
        obtain ⟨r', hr'⟩ := (h y y' hyy').2 hM
        have : r' ∈ F y y' := by simp [F, hr']
        rw [h0] at this
        exact Finset.notMem_empty _ this) hne

end Machinery

/-! ### Weakly reversible deficiency-zero E-graphs are good -/

section EGraphFacts

variable {n : ℕ} {V : Type*} [Fintype V]

-- Main's `ComplexBalancedGLV` proves an equivalent statement privately, through its private
-- auxiliary network; this proof uses the public rank formula `finrank_span_incidence_eq`.
/-- An E-graph of deficiency zero has deficiency zero in linear form. -/
private theorem lf_of_deficiency_eq_zero {G : EGraph n V} (hδ : G.deficiency = 0) :
    LF G.network := by
  classical
  intro α hα η
  let Y : (V → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Fintype.linearCombination ℝ G.vertex
  let e : G.edges → V → ℝ := fun r => Pi.single r.1.2 1 - Pi.single r.1.1 1
  have hYe : ∀ r, Y (e r) = G.network.reactionVector r := by
    intro r
    simp only [Y, e, map_sub, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have hmap : (Submodule.span ℝ (Set.range e)).map Y = G.network.stoichiometricSubspace := by
    have hYe' : ⇑Y ∘ e = G.network.reactionVector := funext hYe
    rw [Submodule.map_span, ← Set.range_comp, hYe']
    rfl
  have hΔ : Module.finrank ℝ (Submodule.span ℝ (Set.range e)) = Fintype.card V -
      Nat.card (SimpleGraph.fromRel fun u v : V => (u, v) ∈ G.edges).ConnectedComponent :=
    MathlibExt.Biology.Dynamics.DeficiencyZero.finrank_span_incidence_eq (ρ := G.edges)
      (fun r => r.1.1) (fun r => r.1.2) _ fun c c' => by
        simp only [SimpleGraph.fromRel_adj]
        refine and_congr_right fun _ => ⟨?_, ?_⟩
        · rintro (h | h)
          · exact ⟨⟨_, h⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨_, h⟩, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl r.2
          · exact Or.inr r.2
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range e)) ≤
      Module.finrank ℝ ((Submodule.span ℝ (Set.range e)).map Y) := by
    rw [hmap, hΔ]
    have hd := hδ
    simp only [EGraph.deficiency] at hd
    omega
  have hdisj := Submodule.disjoint_ker_of_finrank_le Y hle
  have hv : ∑ r, α r • e r = 0 := by
    refine Submodule.disjoint_def.1 hdisj _
      (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)) ?_
    rw [LinearMap.mem_ker, map_sum]
    simp only [map_smul, hYe]
    exact hα
  have key : ∑ r, α r * (η (G.network.prod r) - η (G.network.src r)) =
      (fun w => η (G.vertex w)) ⬝ᵥ ∑ r, α r • e r := by
    simp only [e, dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_sub,
      dotProduct_single, mul_one]
    rfl
  rw [key, hv, dotProduct_zero]

omit [Fintype V] in
/-- Complex balance of an E-graph in main's sense is complex balance of its network. -/
private theorem isCB_of_isComplexBalanced [DecidableEq V] {G : EGraph n V} {κ : V × V → ℝ}
    {x : Fin n → ℝ} (h : G.IsComplexBalanced κ x) : IsCB G.network (fun e => κ e.1) x := by
  intro z
  by_cases hz : ∃ v, G.vertex v = z
  · obtain ⟨v, rfl⟩ := hz
    have h₁ : ∀ (P : V × V → Prop) [DecidablePred P],
        ∑ r ∈ univ.filter (fun r : G.edges => P r.1), κ r.1 * mono x (G.vertex r.1.1) =
          ∑ e ∈ G.edges.filter P, κ e * ∏ i, x i ^ G.vertex e.1 i := by
      intro P _
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_coe_sort G.edges
        (fun e => if P e then κ e * ∏ i, x i ^ G.vertex e.1 i else 0)
    have hs : univ.filter (fun r : G.edges => G.network.src r = G.vertex v) =
        univ.filter (fun r : G.edges => r.1.1 = v) :=
      Finset.filter_congr fun r _ => G.vertex_injective.eq_iff
    have hp : univ.filter (fun r : G.edges => G.network.prod r = G.vertex v) =
        univ.filter (fun r : G.edges => r.1.2 = v) :=
      Finset.filter_congr fun r _ => G.vertex_injective.eq_iff
    rw [hs, hp]
    exact (h₁ (fun e => e.1 = v)).trans ((h v).trans (h₁ (fun e => e.2 = v)).symm)
  · simp only [not_exists] at hz
    rw [Finset.sum_eq_zero fun r hr => absurd (Finset.mem_filter.1 hr).2 (hz r.1.1),
      Finset.sum_eq_zero fun r hr => absurd (Finset.mem_filter.1 hr).2 (hz r.1.2)]

open scoped Classical in
/-- Positive rate constants on the edges of an E-graph, extended by `1` off the edges. -/
private noncomputable def extendRates (G : EGraph n V) (k : G.edges → ℝ) : V × V → ℝ :=
  fun e => if h : e ∈ G.edges then k ⟨e, h⟩ else 1

omit [Fintype V] in
private theorem extendRates_pos {G : EGraph n V} {k : G.edges → ℝ} (hk : ∀ e, 0 < k e) :
    ∀ e ∈ G.edges, 0 < extendRates G k e := fun e he => by
  simp only [extendRates, he, dite_true]
  exact hk _

omit [Fintype V] in
private theorem extendRates_edges (G : EGraph n V) (k : G.edges → ℝ) :
    (fun e : G.edges => extendRates G k e.1) = k :=
  funext fun e => by simp [extendRates, e.2]

/-- A weakly reversible deficiency-zero E-graph is good. -/
private theorem good_of_isWR0 {G : EGraph n V} (hG : IsWR0 G) : Good G.network := by
  classical
  refine ⟨hG.1, lf_of_deficiency_eq_zero hG.2, fun k hk => ?_⟩
  obtain ⟨x, hx, hcb⟩ := ComplexBalancedGLV.forall_exists_isComplexBalanced_iff.2 hG
    (extendRates G k) (extendRates_pos hk)
  exact ⟨x, hx, extendRates_edges G k ▸ isCB_of_isComplexBalanced hcb⟩

omit [Fintype V] in
/-- An E-graph has no reaction from a complex to itself. -/
private theorem not_reacts_self (G : EGraph n V) (y : Fin n → ℝ) : ¬ G.network.Reacts y y := by
  rintro ⟨r, h₁, h₂⟩
  exact G.fst_ne_snd r.1 r.2 (G.vertex_injective (h₁.trans h₂.symm))

omit [Fintype V] in
/-- In an E-graph no rate constant sits on a pair `(y, y)`. -/
private theorem sum_filter_self_eq_zero (G : EGraph n V) (k : G.edges → ℝ) (y : Fin n → ℝ) :
    ∑ e ∈ univ.filter (fun e => G.network.src e = y ∧ G.network.prod e = y), k e = 0 :=
  Finset.sum_eq_zero fun e he => absurd ⟨e, (Finset.mem_filter.1 he).2⟩ (not_reacts_self G y)

end EGraphFacts

/-- A WR₀-realizable network is good-realizable. -/
private theorem goodRealizable_of_isWR0Realizable {n : ℕ} {ρ : Type u} [Fintype ρ]
    {N : RealExponentNetwork (Fin n) ρ} (hN : IsWR0Realizable N) : GoodRealizable N := by
  intro κ hκ
  obtain ⟨V, _, G, l, hG, hl, h⟩ := hN κ hκ
  exact ⟨G.edges, inferInstance, G.network, l, good_of_isWR0 hG, hl,
    wField_eq_of_isRealization h⟩

/-- Every net reaction vector of a realized network at the source of a reaction lies in the
reaction cone of the realizing network, and a nonzero reaction vector forces a reaction of the
realizing network out of that source to a different complex. -/
private theorem mem_reactionCone_of_isRealizableBy {S : Type*} [Fintype S] {ρ ρ' : Type*}
    [Fintype ρ] [Fintype ρ'] {N : RealExponentNetwork S ρ} {N' : RealExponentNetwork S ρ'}
    (h : IsRealizableBy N N') (r : ρ) :
    N.reactionVector r ∈ reactionCone N' (N.src r) ∧
      (N.src r ≠ N.prod r → ∃ r', N'.src r' = N.src r ∧ N'.prod r' ≠ N'.src r') := by
  classical
  set y := N.src r with hy
  let f : {r' // N'.src r' = y} → S → ℝ := fun r' => N'.reactionVector r'.1
  let C : PointedCone ℝ (S → ℝ) := reactionCone N' y
  let u : (S → ℝ) → ℝ := fun z => if z = y then 1 else 0
  -- every net reaction vector of `N` at `y` lies in `C`
  have hw : ∀ κ : ρ → ℝ, (∀ r, 0 < κ r) → wField N κ u ∈ C := by
    intro κ hκ
    obtain ⟨κ', hκ', hκκ'⟩ := h κ hκ
    rw [← wField_eq_of_isRealization hκκ', wField_indicator]
    refine Submodule.sum_mem _ fun r' _ => ?_
    by_cases hr' : N'.src r' = y
    · have hmem : N'.prod r' - y ∈ C :=
        Submodule.subset_span ⟨⟨r', hr'⟩, by simp [RealExponentNetwork.reactionVector, hr']⟩
      have := C.smul_mem (hκ' r').le hmem
      simpa [hr'] using this
    · simp [hr']
  have hC : IsClosed (C : Set (S → ℝ)) := by
    simpa [C, reactionCone, f] using PointedCone.isClosed_hull_finset (Finset.univ.image f)
  let v : S → ℝ := N.reactionVector r
  have hv : wField N (fun r'' => if r'' = r then 1 else 0) u = v := by
    rw [wField_indicator]
    rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
    simp [v, hy, RealExponentNetwork.reactionVector]
  have hmem : v ∈ C := by
    have hlim : Filter.Tendsto (fun t : ℝ => t⁻¹ • wField N (fun _ => 1) u + v)
        Filter.atTop (nhds v) := by
      have : Filter.Tendsto (fun t : ℝ => t⁻¹ • wField N (fun _ => 1) u) Filter.atTop
          (nhds 0) := by
        have h0 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (wField N (fun _ => 1) u)
        rwa [zero_smul] at h0
      simpa using this.add_const v
    refine hC.mem_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun t ht => ?_⟩)
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have hκt : ∀ r'', 0 < (1 : ℝ) * 1 + t * (if r'' = r then 1 else 0) := fun r'' => by
      split_ifs <;> positivity
    have h1 := hw _ hκt
    rw [wField_linear, hv, one_smul] at h1
    have h2 := C.smul_mem (inv_pos.2 ht0).le h1
    have e : t⁻¹ • (wField N (fun _ => 1) u + t • v) = t⁻¹ • wField N (fun _ => 1) u + v := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    rwa [e] at h2
  refine ⟨hmem, fun hne => ?_⟩
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have hzero : C = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨r', rfl⟩
    simp [RealExponentNetwork.reactionVector, hall r'.1 r'.2]
  have : v = 0 := by
    have := hmem
    rw [hzero, Submodule.mem_bot] at this
    exact this
  exact hne (sub_eq_zero.1 this).symm

/-! ### Realizations of mass-action systems: basic facts -/

section Basic

variable {S : Type*} [Fintype S] {ρ ρ' ρ'' : Type*} [Fintype ρ] [Fintype ρ'] [Fintype ρ'']

/-- **A mass-action system realizes itself.** For a reaction network $N$ with complexes in
$\mathbb{R}^S$, on a finite species set $S$ with finitely many reactions, and any real rate
constants $\kappa$, the system $(N, \kappa)$ is a realization of itself: its mass-action field
agrees with itself at every $x \in \mathbb{R}^S$ with all coordinates positive. Here
$f_{N, \kappa}(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$ is the mass-action field of $(N, \kappa)$,
summed over the reactions $y_r \to y'_r$ of $N$, with $x^y = \prod_s x_s^{y_s}$ (real exponents).

Source: derived here. -/
theorem isRealization_refl (N : RealExponentNetwork S ρ) (k : ρ → ℝ) :
    IsRealization N k N k :=
  fun _ _ => rfl

/-- **Realizations compose.** For reaction networks $N$, $N'$, $N''$ with complexes in
$\mathbb{R}^S$, on a finite species set $S$ with finitely many reactions each, and real rate
constants $\kappa$, $\kappa'$, $\kappa''$: if $f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ and
$f_{N'', \kappa''}(x) = f_{N', \kappa'}(x)$ for every $x$ with all coordinates positive, then
$f_{N'', \kappa''}(x) = f_{N, \kappa}(x)$ for every such $x$. Here
$f_{N, \kappa}(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$ is the mass-action field of $(N, \kappa)$,
summed over the reactions $y_r \to y'_r$ of $N$, with $x^y = \prod_s x_s^{y_s}$ (real exponents).

Source: derived here. -/
theorem IsRealization.trans {N : RealExponentNetwork S ρ} {k : ρ → ℝ}
    {N' : RealExponentNetwork S ρ'} {k' : ρ' → ℝ} {N'' : RealExponentNetwork S ρ''}
    {k'' : ρ'' → ℝ} (h : IsRealization N k N' k') (h' : IsRealization N' k' N'' k'') :
    IsRealization N k N'' k'' :=
  fun x hx => (h' x hx).trans (h x hx)

/-- **A network is realizable by itself.** Every reaction network $N$ with complexes in
$\mathbb{R}^S$, on a finite species set $S$ with finitely many reactions, is realizable by $N$: for
every positive rate vector $\kappa$ on $N$ there is a positive rate vector $\kappa'$ on $N$ with
$f_{N, \kappa'}(x) = f_{N, \kappa}(x)$ for every $x$ with all coordinates positive. Here
$f_{N, \kappa}(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$ is the mass-action field of $(N, \kappa)$,
summed over the reactions $y_r \to y'_r$ of $N$, with $x^y = \prod_s x_s^{y_s}$ (real exponents).

Source: derived here. -/
theorem isRealizableBy_refl (N : RealExponentNetwork S ρ) : IsRealizableBy N N :=
  fun k hk => ⟨k, hk, isRealization_refl N k⟩

/-- **Realizability composes.** For reaction networks $N$, $N'$, $N''$ with complexes in
$\mathbb{R}^S$, on a finite species set $S$ with finitely many reactions each: if $N$ is
realizable by $N'$ and $N'$ is realizable by $N''$, then $N$ is realizable by $N''$. Here a
network $A$ is realizable by a network $B$ when for every positive rate vector $\kappa$ on $A$
there is a positive rate vector $\kappa'$ on $B$ with $f_{B, \kappa'}(x) = f_{A, \kappa}(x)$ for
every $x$ with all coordinates positive, where
$f_{A, \kappa}(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$ is the mass-action field of
$(A, \kappa)$, summed over the reactions $y_r \to y'_r$ of $A$, with $x^y = \prod_s x_s^{y_s}$
(real exponents).

Source: derived here. -/
theorem IsRealizableBy.trans {N : RealExponentNetwork S ρ} {N' : RealExponentNetwork S ρ'}
    {N'' : RealExponentNetwork S ρ''} (h : IsRealizableBy N N') (h' : IsRealizableBy N' N'') :
    IsRealizableBy N N'' := fun k hk => by
  obtain ⟨k', hk', h₁⟩ := h k hk
  obtain ⟨k'', hk'', h₂⟩ := h' k' hk'
  exact ⟨k'', hk'', h₁.trans h₂⟩

end Basic

/-- **A weakly reversible deficiency-zero E-graph is WR₀-realizable.** For every E-graph $G$ on $n$
species with finitely many vertices that is weakly reversible and of deficiency zero, its reaction
network is $\mathrm{WR}_0$-realizable: for every positive rate vector $\kappa$ on its reactions,
some E-graph with finitely many vertices that is weakly reversible and of deficiency zero, with
positive rate constants on its edges, realizes $(G, \kappa)$. Here an E-graph is a finite directed
graph without self-loops whose vertices are distinct points of $\mathbb{R}^n$, read as a reaction
network with one reaction per edge; it is weakly reversible when every edge $y \to y'$ has a
directed path of edges back from $y'$ to $y$, and of deficiency zero when $|V| - \ell - \dim S = 0$
for its vertex set $V$, the number $\ell$ of connected components of its underlying undirected graph
and its stoichiometric subspace $S$ (the span of its edge vectors $y' - y$). The mass-action field
of rate constants $\kappa$ on a network is $f(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$, summed
over its reactions $y_r \to y'_r$, with $x^y = \prod_s x_s^{y_s}$ (real exponents); one system
realizes another when their fields agree at every $x$ with all coordinates positive.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (p. 12, the remark after Algorithm 2)][buxton2025realizations]
(not read; unverified), of which this is the case where the realizing network is the network
itself. -/
theorem isWR0Realizable_of_isWR0 {n : ℕ} {V : Type u} [Fintype V] {G : EGraph n V}
    (hG : IsWR0 G) : IsWR0Realizable G.network :=
  fun k hk => ⟨V, inferInstance, G, k, hG, hk, isRealization_refl G.network k⟩

/-! ### The main results for complexes in `ℝⁿ` -/

/-- **Uniqueness of weakly reversible deficiency-zero realizations.** Let $G$ and $G'$ be E-graphs
on $n$ species with finitely many vertices, both weakly reversible and of deficiency zero, with
positive rate constants $\kappa$ on the edges of $G$ and $\kappa'$ on the edges of $G'$, such that
$(G', \kappa')$ realizes $(G, \kappa)$. Then for all $y, y' \in \mathbb{R}^n$, $G$ has an edge from
$y$ to $y'$ exactly when $G'$ does, and the rate constants on the edges from $y$ to $y'$ have the
same sum in $G$ and in $G'$. This is uniqueness of the reactions and their rate sums (the edges and
their rates), not of the whole E-graph: $G$ and $G'$ may differ in isolated vertices, which change
neither the field nor the deficiency. Here an E-graph is a finite directed graph without self-loops
whose vertices are distinct points of $\mathbb{R}^n$, read as a reaction network with one reaction
per edge; it is weakly reversible when every edge $y \to y'$ has a directed path of edges back from
$y'$ to $y$, and of deficiency zero when $|V| - \ell - \dim S = 0$ for its vertex set $V$, the
number $\ell$ of connected components of its underlying undirected graph and its stoichiometric
subspace $S$ (the span of its edge vectors $y' - y$). The mass-action field of rate constants
$\kappa$ on a network is $f(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$, summed over its reactions
$y_r \to y'_r$, with $x^y = \prod_s x_s^{y_s}$ (real exponents); one system realizes another when
their fields agree at every $x$ with all coordinates positive.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Theorem 3.6, p. 10)][buxton2025realizations] (not read;
unverified). -/
theorem wr0Realization_unique {n : ℕ} {V V' : Type*} [Fintype V] [Fintype V']
    {G : EGraph n V} {G' : EGraph n V'} (hG : IsWR0 G) (hG' : IsWR0 G') {k : G.edges → ℝ}
    {k' : G'.edges → ℝ} (hk : ∀ e, 0 < k e) (hk' : ∀ e, 0 < k' e)
    (h : IsRealization G.network k G'.network k') (y y' : Fin n → ℝ) :
    (G.network.Reacts y y' ↔ G'.network.Reacts y y') ∧
      ∑ e ∈ univ.filter (fun e => G.network.src e = y ∧ G.network.prod e = y'), k e =
        ∑ e ∈ univ.filter (fun e => G'.network.src e = y ∧ G'.network.prod e = y'), k' e := by
  by_cases hyy' : y = y'
  · subst hyy'
    exact ⟨⟨fun h => absurd h (not_reacts_self G y), fun h => absurd h (not_reacts_self G' y)⟩,
      by rw [sum_filter_self_eq_zero G k y, sum_filter_self_eq_zero G' k' y]⟩
  · have hsum := sum_eq_of_good (good_of_isWR0 hG) (good_of_isWR0 hG').2.1 hk hk'
      (wField_eq_of_isRealization h) hyy'
    exact ⟨by rw [reacts_iff_sum_pos hk, reacts_iff_sum_pos hk', hsum], hsum⟩

/-- **The WR₀ realizations of a WR₀-realizable network have the same edges.** Let $N$ be a network
of finitely many reactions between complexes in $\mathbb{R}^n$, for $n$ species, that is
$\mathrm{WR}_0$-realizable: for every positive rate vector on $N$, some E-graph with finitely many
vertices that is weakly reversible and of deficiency zero, with positive rate constants on its
edges, realizes it. Let $\kappa_1$ and $\kappa_2$ be positive rate vectors on $N$, and for
$i = 1, 2$ let $G_i$ be an E-graph with finitely many vertices that is weakly reversible and of
deficiency zero, with positive rate constants $k_i$ such that $(G_i, k_i)$ realizes $(N, \kappa_i)$.
Then for all $y, y' \in \mathbb{R}^n$, $G_1$ has an edge from $y$ to $y'$ exactly when $G_2$ does.
Here an E-graph is a finite directed graph without self-loops whose vertices are distinct points of
$\mathbb{R}^n$, read as a reaction network with one reaction per edge; it is weakly reversible when
every edge $y \to y'$ has a directed path of edges back from $y'$ to $y$, and of deficiency zero
when $|V| - \ell - \dim S = 0$ for its vertex set $V$, the number $\ell$ of connected components of
its underlying undirected graph and its stoichiometric subspace $S$ (the span of its edge vectors
$y' - y$). The mass-action field of rate constants $\kappa$ on a network is
$f(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$, summed over its reactions $y_r \to y'_r$, with
$x^y = \prod_s x_s^{y_s}$ (real exponents); one system realizes another when their fields agree at
every $x$ with all coordinates positive.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Theorem 4.3, pp. 12–13)][buxton2025realizations] (not read;
unverified). -/
theorem wr0Realization_reacts_iff_of_isWR0Realizable {n : ℕ} {ρ : Type u} [Fintype ρ]
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {N : RealExponentNetwork (Fin n) ρ}
    (hN : IsWR0Realizable N) {κ₁ κ₂ : ρ → ℝ} (hκ₁ : ∀ r, 0 < κ₁ r) (hκ₂ : ∀ r, 0 < κ₂ r)
    {G₁ : EGraph n V₁} {k₁ : G₁.edges → ℝ} (hG₁ : IsWR0 G₁) (hk₁ : ∀ e, 0 < k₁ e)
    (h₁ : IsRealization N κ₁ G₁.network k₁) {G₂ : EGraph n V₂} {k₂ : G₂.edges → ℝ}
    (hG₂ : IsWR0 G₂) (hk₂ : ∀ e, 0 < k₂ e) (h₂ : IsRealization N κ₂ G₂.network k₂)
    (y y' : Fin n → ℝ) : G₁.network.Reacts y y' ↔ G₂.network.Reacts y y' := by
  by_cases hyy' : y = y'
  · subst hyy'
    exact ⟨fun h => absurd h (not_reacts_self G₁ y), fun h => absurd h (not_reacts_self G₂ y)⟩
  · have hgr := goodRealizable_of_isWR0Realizable hN
    exact ⟨reacts_of_reacts_of_goodRealizable hgr hκ₂ hκ₁ (good_of_isWR0 hG₂) hk₂
        (wField_eq_of_isRealization h₂) (good_of_isWR0 hG₁) hk₁ (wField_eq_of_isRealization h₁)
        hyy',
      reacts_of_reacts_of_goodRealizable hgr hκ₁ hκ₂ (good_of_isWR0 hG₁) hk₁
        (wField_eq_of_isRealization h₁) (good_of_isWR0 hG₂) hk₂ (wField_eq_of_isRealization h₂)
        hyy'⟩

/-- **A WR₀-realizable network has one weakly reversible deficiency-zero realizing network, up to
its edges.** Let $N$ be a network of finitely many reactions between complexes in $\mathbb{R}^n$,
for $n$ species, that is $\mathrm{WR}_0$-realizable: for every positive rate vector on $N$, some
E-graph with finitely many vertices that is weakly reversible and of deficiency zero, with positive
rate constants on its edges, realizes it. Then there is an E-graph $G$ with finitely many vertices
that is weakly reversible and of deficiency zero by which $N$ is realizable: for every positive rate
vector $\kappa$ on $N$ there are positive rate constants on the edges of $G$ with which $G$ realizes
$(N, \kappa)$. Every E-graph with finitely many vertices that is weakly reversible and of deficiency
zero and by which $N$ is realizable in this sense has, for all $y, y' \in \mathbb{R}^n$, an edge
from $y$ to $y'$ exactly when $G$ does. Here an E-graph is a finite directed graph without
self-loops whose vertices are distinct points of $\mathbb{R}^n$, read as a reaction network with one
reaction per edge; it is weakly reversible when every edge $y \to y'$ has a directed path of edges
back from $y'$ to $y$, and of deficiency zero when $|V| - \ell - \dim S = 0$ for its vertex set $V$,
the number $\ell$ of connected components of its underlying undirected graph and its stoichiometric
subspace $S$ (the span of its edge vectors $y' - y$). The mass-action field of rate constants
$\kappa$ on a network is $f(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$, summed over its reactions
$y_r \to y'_r$, with $x^y = \prod_s x_s^{y_s}$ (real exponents); one system realizes another when
their fields agree at every $x$ with all coordinates positive.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Theorem 4.3, pp. 12–13)][buxton2025realizations] (not read;
unverified). -/
theorem existsUnique_isRealizableBy_of_isWR0Realizable {n : ℕ} {ρ : Type u} [Fintype ρ]
    {N : RealExponentNetwork (Fin n) ρ} (hN : IsWR0Realizable N) :
    ∃ (V : Type u) (_ : Fintype V) (G : EGraph n V), IsWR0 G ∧ IsRealizableBy N G.network ∧
      ∀ (V' : Type w) [Fintype V'] (G' : EGraph n V'), IsWR0 G' →
        IsRealizableBy N G'.network → ∀ y y', G'.network.Reacts y y' ↔ G.network.Reacts y y' := by
  obtain ⟨V, _, G, l, hG, hl, hGN⟩ := hN (fun _ => 1) fun _ => one_pos
  refine ⟨V, inferInstance, G, hG, fun κ hκ => ?_, fun V' _ G' hG' hreal y y' => ?_⟩
  · obtain ⟨W, _, H, m, hH, hm, hHN⟩ := hN κ hκ
    obtain ⟨l', hl', hfield⟩ := exists_pos_massActionField_eq hm fun y y' _ =>
      wr0Realization_reacts_iff_of_isWR0Realizable hN (fun _ => one_pos) hκ hG hl hGN hH hm hHN
        y y'
    exact ⟨l', hl', fun x hx => (congrFun hfield x).trans (hHN x hx)⟩
  · obtain ⟨k', hk', hG'N⟩ := hreal (fun _ => 1) fun _ => one_pos
    have h : IsRealization G'.network k' G.network l := fun x hx =>
      (hGN x hx).trans (hG'N x hx).symm
    exact (wr0Realization_unique hG' hG hk' hl h y y').1

/-- **Equilibria of a network with a weakly reversible deficiency-zero realization.** Let $N$ be a
network of finitely many reactions between complexes in $\mathbb{R}^n$, for $n$ species, and let $G$
be an E-graph with finitely many vertices that is weakly reversible and of deficiency zero, with
stoichiometric subspace $S_G$, by which $N$ is realizable: for every positive rate vector
$\kappa$ on $N$ there are positive rate constants on the edges of $G$ with which $G$ realizes
$(N, \kappa)$. For every positive rate vector $\kappa$ on $N$ and every $x_0 \in \mathbb{R}^n_{>0}$,
the mass-action field of $(N, \kappa)$ has exactly one zero $x \in \mathbb{R}^n_{>0}$ with
$x - x_0 \in S_G$. Here an E-graph is a finite directed graph without self-loops whose vertices are
distinct points of $\mathbb{R}^n$, read as a reaction network with one reaction per edge; it is
weakly reversible when every edge $y \to y'$ has a directed path of edges back from $y'$ to $y$, and
of deficiency zero when $|V| - \ell - \dim S = 0$ for its vertex set $V$, the number $\ell$ of
connected components of its underlying undirected graph and its stoichiometric subspace $S$ (the
span of its edge vectors $y' - y$). The mass-action field of rate constants $\kappa$ on a network is
$f(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$, summed over its reactions $y_r \to y'_r$, with
$x^y = \prod_s x_s^{y_s}$ (real exponents); one system realizes another when their fields agree at
every $x$ with all coordinates positive.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Theorem 2.4, p. 6, and Section 1, p.
2)][buxton2025realizations] (not read; unverified). -/
theorem existsUnique_equilibrium_of_isRealizableBy {n : ℕ} {ρ V : Type*} [Fintype ρ]
    [Fintype V] {N : RealExponentNetwork (Fin n) ρ} {G : EGraph n V} (hG : IsWR0 G)
    (h : IsRealizableBy N G.network) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x₀ : Fin n → ℝ}
    (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! x : Fin n → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ G.network.stoichiometricSubspace ∧
      N.massActionField k x = 0 := by
  classical
  obtain ⟨l, hl, hNG⟩ := h k hk
  obtain ⟨xs, hxs, hcb⟩ := ComplexBalancedGLV.forall_exists_isComplexBalanced_iff.2 hG
    (extendRates G l) (extendRates_pos hl)
  have hE := (ComplexBalancedGLV.globalStability (extendRates_pos hl) hxs hcb).1
  -- the positive zeros of the field of `N` are the points orthogonal to `S_G` in log coordinates
  have hzero : ∀ z : Fin n → ℝ, (∀ s, 0 < z s) → (N.massActionField k z = 0 ↔
      ∀ v ∈ G.network.stoichiometricSubspace,
        (fun s => Real.log (z s) - Real.log (xs s)) ⬝ᵥ v = 0) := by
    intro z hz
    have e : G.network.massActionField l z =
        G.network.massActionField (fun e : G.edges => extendRates G l e.1) z := by
      rw [extendRates_edges G l]
    rw [← hE z hz, ← hNG z hz, e]
    constructor
    · intro h0
      funext s
      simp [EGraph.glvField, h0]
    · intro h0
      funext s
      have := congrFun h0 s
      simp only [EGraph.glvField, Pi.one_apply, one_mul, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (hz s).ne'
  -- adapted from the proof of `existsUnique_equilibrium_of_isComplexBalanced` (`ComplexBalanced`)
  obtain ⟨c, hc, hcW, horth⟩ :=
    exists_pos_sub_mem_log_orthogonal G.network.stoichiometricSubspace hxs hx₀
  refine ⟨c, ⟨hc, hcW, (hzero c hc).2 horth⟩, fun y ⟨hy, hyW, hyf⟩ => ?_⟩
  have hyo := (hzero y hy).1 hyf
  refine eq_of_sub_mem_log_orthogonal (W := G.network.stoichiometricSubspace) hy hc ?_
    fun v hv => ?_
  · simpa using G.network.stoichiometricSubspace.sub_mem hyW hcW
  · have h2 := congrArg₂ (· - ·) (hyo v hv) (horth v hv)
    simp only [sub_zero, ← sub_dotProduct] at h2
    convert h2 using 2
    funext s
    simp only [Pi.sub_apply]
    ring

/-- **Reaction cones of realizations.** Let $N$ and $N'$ be reaction networks with complexes in
$\mathbb{R}^S$, on a finite species set $S$ with finitely many reactions each, where $N$ is
realizable by $N'$: for every positive rate vector $\kappa$ on $N$ there is a positive rate vector
$\kappa'$ on $N'$ with $f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ for every $x$ with all coordinates
positive. Here $f_{N, \kappa}(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$ is the mass-action field of
$(N, \kappa)$, summed over the reactions $y_r \to y'_r$ of $N$, with $x^y = \prod_s x_s^{y_s}$ (real
exponents). Then for every $y \in \mathbb{R}^S$, the reaction cone of $N$ at $y$ (the nonnegative
combinations of the reaction vectors of the reactions of $N$ with source $y$) is contained in that
of $N'$, and if $N$ has a reaction from $y$ to a complex $y' \ne y$, then $N'$ has a reaction from
$y$ to a complex different from $y$.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Theorem 2.8, p. 7, the implication from
realizability)][buxton2025realizations] (not read; unverified). -/
theorem reactionCone_le_of_isRealizableBy {S : Type*} [Fintype S] {ρ ρ' : Type*} [Fintype ρ]
    [Fintype ρ'] {N : RealExponentNetwork S ρ} {N' : RealExponentNetwork S ρ'}
    (h : IsRealizableBy N N') (y : S → ℝ) :
    reactionCone N y ≤ reactionCone N' y ∧
      ((∃ r, N.src r = y ∧ N.prod r ≠ y) → ∃ r', N'.src r' = y ∧ N'.prod r' ≠ y) := by
  refine ⟨Submodule.span_le.2 ?_, fun ⟨r, hr, hne⟩ => ?_⟩
  · rintro _ ⟨⟨r, rfl⟩, rfl⟩
    exact (mem_reactionCone_of_isRealizableBy h r).1
  · subst hr
    obtain ⟨r', hr', hne'⟩ := (mem_reactionCone_of_isRealizableBy h r).2 (Ne.symm hne)
    exact ⟨r', hr', hr' ▸ hne'⟩

/-! ### Natural-number complexes as real complexes -/

section NatBridge

variable {S : Type*} {ρ : Type*}

/-- The network with real complexes underlying a network with natural-number complexes. -/
private def toReal (N : ReactionNetwork S ρ) : RealExponentNetwork S ρ where
  src r s := N.src r s
  prod r s := N.prod r s

private theorem massActionField_toReal [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (k : ρ → ℝ) (x : S → ℝ) : (toReal N).massActionField k x = N.massActionField k x := by
  funext s
  simp only [RealExponentNetwork.massActionField, ReactionNetwork.massActionField, toReal,
    RealExponentNetwork.reactionVector, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Real.rpow_natCast]

private theorem cast_injective : Function.Injective (fun (y : S → ℕ) (s : S) => (y s : ℝ)) :=
  fun _ _ h => funext fun s => Nat.cast_injective (congrFun h s)

private theorem toReal_reacts_iff (N : ReactionNetwork S ρ) (y y' : S → ℕ) :
    (toReal N).Reacts (fun s => (y s : ℝ)) (fun s => (y' s : ℝ)) ↔ N.Reacts y y' :=
  exists_congr fun _ => and_congr cast_injective.eq_iff cast_injective.eq_iff

private theorem toReal_sum_filter [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) (k : ρ → ℝ)
    (y y' : S → ℕ) :
    ∑ r ∈ univ.filter (fun r => (toReal N).src r = (fun s => (y s : ℝ)) ∧
        (toReal N).prod r = fun s => (y' s : ℝ)), k r =
      ∑ r ∈ univ.filter (fun r => N.src r = y ∧ N.prod r = y'), k r :=
  Finset.sum_congr (Finset.filter_congr fun _ _ =>
    and_congr cast_injective.eq_iff cast_injective.eq_iff) fun _ _ => rfl

private theorem toReal_isWeaklyReversible {N : ReactionNetwork S ρ}
    (h : N.IsWeaklyReversible) : (toReal N).IsWeaklyReversible := fun r =>
  (h r).lift (fun y s => (y s : ℝ)) fun a b hab => (toReal_reacts_iff N a b).2 hab

private theorem toReal_lf [Fintype ρ] {N : ReactionNetwork S ρ} (h : N.deficiency = 0) :
    LF (toReal N) := fun α hα η =>
  (ReactionNetwork.deficiency_eq_zero_iff N).1 h α hα (fun y => η fun s => (y s : ℝ))

private theorem toReal_isCB [Fintype S] [Fintype ρ] {N : ReactionNetwork S ρ} {k : ρ → ℝ}
    {c : S → ℝ} (h : N.IsComplexBalanced k c) : IsCB (toReal N) k c := by
  intro z
  have hmono : ∀ r, k r * mono c ((toReal N).src r) = N.rate k c r := fun r => by
    simp [mono, toReal, Real.rpow_natCast, ReactionNetwork.rate]
  simp only [hmono]
  by_cases hz : ∃ z₀ : S → ℕ, (fun s => (z₀ s : ℝ)) = z
  · obtain ⟨z₀, rfl⟩ := hz
    rw [Finset.filter_congr (p := fun r => (toReal N).src r = fun s => (z₀ s : ℝ))
        (q := fun r => N.src r = z₀) fun _ _ => cast_injective.eq_iff,
      Finset.filter_congr (p := fun r => (toReal N).prod r = fun s => (z₀ s : ℝ))
        (q := fun r => N.prod r = z₀) fun _ _ => cast_injective.eq_iff]
    exact h z₀
  · simp only [not_exists] at hz
    have e₁ : univ.filter (fun r => (toReal N).src r = z) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun r _ => hz (N.src r)
    have e₂ : univ.filter (fun r => (toReal N).prod r = z) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun r _ => hz (N.prod r)
    rw [e₁, e₂]

private theorem good_toReal [Fintype S] [Fintype ρ] {N : ReactionNetwork S ρ}
    (hwr : N.IsWeaklyReversible) (hδ : N.deficiency = 0) : Good (toReal N) :=
  ⟨toReal_isWeaklyReversible hwr, toReal_lf hδ, fun k hk => by
    obtain ⟨c, hc, hcb⟩ := N.exists_pos_isComplexBalanced hδ hwr hk
    exact ⟨c, hc, toReal_isCB hcb⟩⟩

private theorem toReal_isRealization {ρ' : Type*} [Fintype S] [Fintype ρ] [Fintype ρ']
    {N : ReactionNetwork S ρ} {k : ρ → ℝ} {N' : ReactionNetwork S ρ'} {k' : ρ' → ℝ}
    (h : NatComplexes.IsRealization N k N' k') :
    IsRealization (toReal N) k (toReal N') k' := fun x hx => by
  rw [massActionField_toReal, massActionField_toReal]
  exact h x hx

private theorem toReal_isRealizableBy {ρ' : Type*} [Fintype S] [Fintype ρ] [Fintype ρ']
    {N : ReactionNetwork S ρ} {N' : ReactionNetwork S ρ'}
    (h : NatComplexes.IsRealizableBy N N') : IsRealizableBy (toReal N) (toReal N') :=
  fun k hk => by
    obtain ⟨k', hk', h'⟩ := h k hk
    exact ⟨k', hk', toReal_isRealization h'⟩

private theorem toReal_reactionCone (N : ReactionNetwork S ρ) (y : S → ℕ) :
    reactionCone (toReal N) (fun s => (y s : ℝ)) = NatComplexes.reactionCone N y := by
  unfold reactionCone NatComplexes.reactionCone
  congr 1
  ext v
  constructor
  · rintro ⟨⟨r, hr⟩, rfl⟩
    exact ⟨⟨r, cast_injective hr⟩, rfl⟩
  · rintro ⟨⟨r, hr⟩, rfl⟩
    exact ⟨⟨r, by simp [toReal, hr]⟩, rfl⟩

/-- Moving rate constants between networks with natural-number complexes and the same reactions
between distinct complexes. -/
private theorem exists_pos_massActionField_eq_nat [Fintype S] {ρ₁ ρ₂ : Type*} [Fintype ρ₁]
    [Fintype ρ₂] {M : ReactionNetwork S ρ₁} {k : ρ₁ → ℝ} (hk : ∀ r, 0 < k r)
    {L : ReactionNetwork S ρ₂} (h : ∀ y y', y ≠ y' → (L.Reacts y y' ↔ M.Reacts y y')) :
    ∃ l : ρ₂ → ℝ, (∀ r, 0 < l r) ∧ L.massActionField l = M.massActionField k := by
  have h' : ∀ y y' : S → ℝ, y ≠ y' → ((toReal L).Reacts y y' ↔ (toReal M).Reacts y y') := by
    intro y y' hyy'
    constructor
    · rintro ⟨r, rfl, rfl⟩
      exact (toReal_reacts_iff M _ _).2
        ((h _ _ fun e => hyy' (congrArg (fun y s => (y s : ℝ)) e)).1 ⟨r, rfl, rfl⟩)
    · rintro ⟨r, rfl, rfl⟩
      exact (toReal_reacts_iff L _ _).2
        ((h _ _ fun e => hyy' (congrArg (fun y s => (y s : ℝ)) e)).2 ⟨r, rfl, rfl⟩)
  obtain ⟨l, hl, hf⟩ := exists_pos_massActionField_eq hk h'
  exact ⟨l, hl, funext fun x => (massActionField_toReal L l x).symm.trans
    ((congrFun hf x).trans (massActionField_toReal M k x))⟩

end NatBridge

/-- A network with natural-number complexes that is WR₀-realizable by such networks is
good-realizable as a network with real complexes. -/
private theorem goodRealizable_toReal {S : Type*} [Fintype S] {ρ : Type u} [Fintype ρ]
    {N : ReactionNetwork S ρ} (hN : NatComplexes.IsWR0Realizable N) :
    GoodRealizable (toReal N) := by
  intro κ hκ
  obtain ⟨ρ', _, N', k', hN', hk', h⟩ := hN κ hκ
  exact ⟨ρ', inferInstance, toReal N', k', good_toReal hN'.1 hN'.2, hk',
    wField_eq_of_isRealization (toReal_isRealization h)⟩

namespace NatComplexes

variable {S : Type*} {ρ : Type u} {ρ' : Type v}

/-- **Realizations agree everywhere (natural-number complexes).** Let $(N, \kappa)$ and
$(N', \kappa')$ be mass-action systems on the same finite species set $S$, with finitely many
reactions and real rate constants, whose fields agree on the positive orthant:
$f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ for every $x \in \mathbb{R}^S$ with all coordinates
positive. Then $f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ for every $x \in \mathbb{R}^S$. Complexes
have natural-number coordinates, and both fields are polynomial maps.

Source: derived here. -/
theorem massActionField_eq_of_isRealization [Fintype S] [Fintype ρ] [Fintype ρ']
    {N : ReactionNetwork S ρ} {k : ρ → ℝ} {N' : ReactionNetwork S ρ'} {k' : ρ' → ℝ}
    (h : IsRealization N k N' k') : N'.massActionField k' = N.massActionField k := by
  funext x
  have hw := wField_eq_of_isRealization (toReal_isRealization h) (mono x)
  rwa [← massActionField_eq_wField, ← massActionField_eq_wField, massActionField_toReal,
    massActionField_toReal] at hw

/-- **A mass-action system realizes itself (natural-number complexes).** For a reaction network $N$
on a finite species set, with finitely many reactions, and any real rate constants $\kappa$, the
system $(N, \kappa)$ is a realization of itself: its mass-action field agrees with itself on the
positive orthant. Complexes have natural-number coordinates.

Source: derived here. -/
theorem isRealization_refl [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) (k : ρ → ℝ) :
    IsRealization N k N k :=
  fun _ _ => rfl

/-- **A realization of a realization is a realization (natural-number complexes).** For mass-action
systems $(N, \kappa)$, $(N', \kappa')$ and $(N'', \kappa'')$ on the same finite species set, with
finitely many reactions and real rate constants, if the fields of $(N, \kappa)$ and $(N', \kappa')$
agree on the positive orthant and the fields of $(N', \kappa')$ and $(N'', \kappa'')$ also agree
there, then the fields of $(N, \kappa)$ and $(N'', \kappa'')$ agree on the positive orthant.
Complexes have natural-number coordinates.

Source: derived here. -/
theorem IsRealization.trans [Fintype S] [Fintype ρ] [Fintype ρ'] {ρ'' : Type w} [Fintype ρ'']
    {N : ReactionNetwork S ρ} {k : ρ → ℝ} {N' : ReactionNetwork S ρ'} {k' : ρ' → ℝ}
    {N'' : ReactionNetwork S ρ''} {k'' : ρ'' → ℝ} (h : IsRealization N k N' k')
    (h' : IsRealization N' k' N'' k'') : IsRealization N k N'' k'' :=
  fun x hx => (h' x hx).trans (h x hx)

/-- **A network is realizable by itself (natural-number complexes).** For a reaction network $N$ on
a finite species set, with finitely many reactions, and every choice of positive rate constants
$\kappa$, the same rate constants on $N$ give the same mass-action field on the positive orthant.
Complexes have natural-number coordinates.

Source: derived here. -/
theorem isRealizableBy_refl [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) :
    IsRealizableBy N N :=
  fun k hk => ⟨k, hk, isRealization_refl N k⟩

/-- **Realizability is transitive (natural-number complexes).** For reaction networks $N$, $N'$ and
$N''$ on the same finite species set, with finitely many reactions, if $N$ is realizable by $N'$ and
$N'$ is realizable by $N''$ (for every choice of positive rate constants on the first network there
are positive rate constants on the second with the same mass-action field on the positive orthant),
then $N$ is realizable by $N''$. Complexes have natural-number coordinates.

Source: derived here. -/
theorem IsRealizableBy.trans [Fintype S] [Fintype ρ] [Fintype ρ'] {ρ'' : Type w} [Fintype ρ'']
    {N : ReactionNetwork S ρ} {N' : ReactionNetwork S ρ'} {N'' : ReactionNetwork S ρ''}
    (h : IsRealizableBy N N') (h' : IsRealizableBy N' N'') : IsRealizableBy N N'' := by
  intro k hk
  obtain ⟨k', hk', hkk'⟩ := h k hk
  obtain ⟨k'', hk'', hk'k''⟩ := h' k' hk'
  exact ⟨k'', hk'', hkk'.trans hk'k''⟩

/-- **A weakly reversible deficiency-zero network realizes itself (natural-number complexes).** A
reaction network $N$ on a finite species set, with finitely many reactions, which is weakly
reversible (every reaction $y \to y'$ has a directed path of reactions back from $y'$ to $y$) and
has deficiency zero, is $\mathrm{WR}_0$-realizable: for every choice of positive rate constants
$\kappa$, the system $(N, \kappa)$ itself is a weakly reversible deficiency-zero realization of
$(N, \kappa)$. Complexes have natural-number coordinates.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (p. 12, the remark after Algorithm 2)][buxton2025realizations]
(not read; unverified), stated there for networks whose complexes are points of $\mathbb{R}^n$; this
is the case where the realizing network is the network itself. -/
theorem isWR0Realizable_of_isWR0 [Fintype S] [Fintype ρ] {N : ReactionNetwork S ρ}
    (hN : IsWR0 N) : IsWR0Realizable N :=
  fun k hk => ⟨ρ, inferInstance, N, k, hN, hk, isRealization_refl N k⟩

/-- **Uniqueness of weakly reversible deficiency-zero realizations (natural-number complexes).** Let
$(N, \kappa)$ and $(N', \kappa')$ be mass-action systems on the same finite species set $S$, with
finitely many reactions and positive rate constants, such that $N$ and $N'$ are both weakly
reversible (every reaction $y \to y'$ has a directed path of reactions back from $y'$ to $y$) and
both have deficiency zero ($|V| - \ell - \dim S_N = 0$ for the number $|V|$ of complexes, the number
$\ell$ of linkage classes and the stoichiometric subspace $S_N$, and likewise for $N'$). Suppose
that the two fields agree on the positive orthant: $f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ for every
$x \in \mathbb{R}^S$ with all coordinates positive. Then for any two distinct points $y \ne y'$ of
$\mathbb{N}^S$, $N$ has a reaction $y \to y'$ if and only if $N'$ has one, and the rate constants of
the reactions $y \to y'$ of $N$ add up to the same number as those of $N'$. Complexes have
natural-number coordinates. A network may contain several reactions $y \to y'$ with the same source
and product, and reactions $y \to y$; for each pair $y \ne y'$ the statement compares only the
existence of a reaction $y \to y'$ and the sum of the rate constants of these reactions.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Theorem 3.6, p. 10)][buxton2025realizations] (not read;
unverified), stated there for networks whose complexes are points of $\mathbb{R}^n$ (Definition 2.1,
p. 4) (not read; unverified). -/
theorem wr0Realization_unique [Fintype S] [Fintype ρ] [Fintype ρ'] {N : ReactionNetwork S ρ}
    {N' : ReactionNetwork S ρ'} (hN : IsWR0 N) (hN' : IsWR0 N') {k : ρ → ℝ} {k' : ρ' → ℝ}
    (hk : ∀ r, 0 < k r) (hk' : ∀ r, 0 < k' r) (h : IsRealization N k N' k') {y y' : S → ℕ}
    (hyy' : y ≠ y') :
    (N.Reacts y y' ↔ N'.Reacts y y') ∧
      ∑ r ∈ univ.filter (fun r => N.src r = y ∧ N.prod r = y'), k r =
        ∑ r ∈ univ.filter (fun r => N'.src r = y ∧ N'.prod r = y'), k' r := by
  have hsum := sum_eq_of_good (good_toReal hN.1 hN.2) (toReal_lf hN'.2) hk hk'
    (wField_eq_of_isRealization (toReal_isRealization h)) (y := fun s => (y s : ℝ))
    (y' := fun s => (y' s : ℝ)) fun e => hyy' (cast_injective e)
  refine ⟨?_, by rwa [toReal_sum_filter, toReal_sum_filter] at hsum⟩
  rw [← toReal_reacts_iff N, ← toReal_reacts_iff N', reacts_iff_sum_pos hk,
    reacts_iff_sum_pos hk', hsum]

/-- **The weakly reversible deficiency-zero realization does not depend on the rate constants
(natural-number complexes).** Take a reaction network $N$ on a finite species set $S$, with finitely
many reactions, which is $\mathrm{WR}_0$-realizable: for every choice of positive rate constants on
$N$ the mass-action system has a realization, with positive rate constants and the same field on the
positive orthant, by a weakly reversible network of deficiency zero. Let $\kappa_1$ and $\kappa_2$
be positive rate constants on $N$, and let $(N_1, k_1)$ and $(N_2, k_2)$ be such realizations of
$(N, \kappa_1)$ and $(N, \kappa_2)$, with $N_1$ and $N_2$ weakly reversible of deficiency zero with
finitely many reactions and $k_1$, $k_2$ positive. Then $N_1$ and $N_2$ have the same reactions
between distinct complexes: for distinct points $y \ne y'$ of $\mathbb{N}^S$, $N_1$ has a reaction
$y \to y'$ if and only if $N_2$ has one. Complexes have natural-number coordinates.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Theorem 4.3, pp. 12–13)][buxton2025realizations] (not read;
unverified), stated there for networks whose complexes are points of $\mathbb{R}^n$ (Definition 2.1,
p. 4) (not read; unverified). -/
theorem wr0Realization_reacts_iff_of_isWR0Realizable [Fintype S] [Fintype ρ] {ρ₁ ρ₂ : Type*}
    [Fintype ρ₁] [Fintype ρ₂] {N : ReactionNetwork S ρ} (hN : IsWR0Realizable N)
    {κ₁ κ₂ : ρ → ℝ} (hκ₁ : ∀ r, 0 < κ₁ r) (hκ₂ : ∀ r, 0 < κ₂ r) {N₁ : ReactionNetwork S ρ₁}
    {k₁ : ρ₁ → ℝ} (hN₁ : IsWR0 N₁) (hk₁ : ∀ r, 0 < k₁ r) (h₁ : IsRealization N κ₁ N₁ k₁)
    {N₂ : ReactionNetwork S ρ₂} {k₂ : ρ₂ → ℝ} (hN₂ : IsWR0 N₂) (hk₂ : ∀ r, 0 < k₂ r)
    (h₂ : IsRealization N κ₂ N₂ k₂) {y y' : S → ℕ} (hyy' : y ≠ y') :
    N₁.Reacts y y' ↔ N₂.Reacts y y' := by
  have hgr := goodRealizable_toReal hN
  have hne : (fun s => (y s : ℝ)) ≠ fun s => (y' s : ℝ) := fun e => hyy' (cast_injective e)
  have g₁ := good_toReal hN₁.1 hN₁.2
  have g₂ := good_toReal hN₂.1 hN₂.2
  have w₁ := wField_eq_of_isRealization (toReal_isRealization h₁)
  have w₂ := wField_eq_of_isRealization (toReal_isRealization h₂)
  rw [← toReal_reacts_iff N₁, ← toReal_reacts_iff N₂]
  exact ⟨reacts_of_reacts_of_goodRealizable hgr hκ₂ hκ₁ g₂ hk₂ w₂ g₁ hk₁ w₁ hne,
    reacts_of_reacts_of_goodRealizable hgr hκ₁ hκ₂ g₁ hk₁ w₁ g₂ hk₂ w₂ hne⟩

/-- **Uniqueness, up to its reactions, of the $\mathrm{WR}_0$ network realizing a
$\mathrm{WR}_0$-realizable network (natural-number complexes).** Take a reaction network $N$ on a
finite species set $S$, with finitely many reactions, which is $\mathrm{WR}_0$-realizable: for every
choice of positive rate constants on $N$ the mass-action system has a realization, with positive
rate constants and the same field on the positive orthant, by a weakly reversible network of
deficiency zero. Then some reaction network $N'$ on $S$ with finitely many reactions, weakly
reversible and of deficiency zero, realizes $N$: for every choice of positive rate constants
$\kappa$ on $N$ there are positive rate constants $\kappa'$ on $N'$ with
$f_{N', \kappa'}(x) = f_{N, \kappa}(x)$ for every $x$ with all coordinates positive. Moreover, every
reaction network $N''$ on $S$ with finitely many reactions, weakly reversible and of deficiency
zero, that realizes $N$ in this sense has the same reactions as $N'$ between distinct complexes: for
distinct points $y \ne y'$ of $\mathbb{N}^S$, $N''$ has a reaction $y \to y'$ if and only if $N'$
has one. Complexes have natural-number coordinates.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Theorem 4.3, pp. 12–13)][buxton2025realizations] (not read;
unverified), stated there for networks whose complexes are points of $\mathbb{R}^n$ (Definition 2.1,
p. 4) (not read; unverified). -/
theorem existsUnique_isRealizableBy_of_isWR0Realizable [Fintype S] [Fintype ρ]
    {N : ReactionNetwork S ρ} (hN : IsWR0Realizable N) :
    ∃ (ρ' : Type u) (_ : Fintype ρ') (N' : ReactionNetwork S ρ'), IsWR0 N' ∧ IsRealizableBy N N' ∧
      ∀ (ρ'' : Type w) [Fintype ρ''] (N'' : ReactionNetwork S ρ''), IsWR0 N'' →
        IsRealizableBy N N'' → ∀ y y' : S → ℕ, y ≠ y' → (N''.Reacts y y' ↔ N'.Reacts y y') := by
  obtain ⟨ρ', _, N', k', hN', hk', hN'N⟩ := hN (fun _ => 1) fun _ => one_pos
  refine ⟨ρ', inferInstance, N', hN', fun κ hκ => ?_, fun ρ'' _ N'' hN'' hreal y y' hyy' => ?_⟩
  · obtain ⟨σ, _, M, k, hM, hk, hMN⟩ := hN κ hκ
    obtain ⟨l, hl, hfield⟩ := exists_pos_massActionField_eq_nat hk fun y y' hyy' =>
      wr0Realization_reacts_iff_of_isWR0Realizable hN (fun _ => one_pos) hκ hN' hk' hN'N hM hk
        hMN hyy'
    exact ⟨l, hl, fun x hx => (congrFun hfield x).trans (hMN x hx)⟩
  · obtain ⟨k'', hk'', hN''N⟩ := hreal (fun _ => 1) fun _ => one_pos
    have h : IsRealization N'' k'' N' k' := fun x hx => (hN'N x hx).trans (hN''N x hx).symm
    exact (wr0Realization_unique hN'' hN' hk'' hk' h hyy').1

/-- **Equilibria of a network realizable by a weakly reversible deficiency-zero network
(natural-number complexes).** Let $N$ and $N'$ be reaction networks on the same finite species set
$S$, with finitely many reactions, such that $N'$ is weakly reversible (every reaction $y \to y'$
has a directed path of reactions back from $y'$ to $y$) and has deficiency zero, and $N$ is
realizable by $N'$ (for every choice of positive rate constants on $N$ there are positive rate
constants on $N'$ with the same mass-action field on the positive orthant). Let $\kappa$ be positive
rate constants on $N$ and $x_0$ a state with all coordinates positive, and let $S_{N'}$ be the
stoichiometric subspace of $N'$. Then the class $(x_0 + S_{N'}) \cap \mathbb{R}^S_{>0}$ contains
exactly one equilibrium $x$ of the mass-action field $f_{N, \kappa}$: $x$ has all coordinates
positive, $x - x_0 \in S_{N'}$ and $f_{N, \kappa}(x) = 0$. Every equilibrium $x^*$ of
$f_{N, \kappa}$ with all coordinates positive and $x^* - x_0 \in S_{N'}$ is locally asymptotically
stable relative to the class, in three senses:

* there is $\eta > 0$ such that every $z$ with $z - x^* \in S_{N'}$ and $\|z - x^*\| < \eta$ is the
  value at time $0$ of a function $x(t)$ with $\dot x(t) = f_{N, \kappa}(x(t))$ at every $t \ge 0$;
* for every $\varepsilon > 0$ there is $\eta > 0$ such that every function $x(t)$ with
  $\dot x(t) = f_{N, \kappa}(x(t))$ at every $t \ge 0$, $x(0) - x^* \in S_{N'}$ and
  $\|x(0) - x^*\| < \eta$ has $\|x(t) - x^*\| < \varepsilon$ for all $t \ge 0$;
* there is $\eta > 0$ such that every such function $x(t)$ with $x(0) - x^* \in S_{N'}$ and
  $\|x(0) - x^*\| < \eta$ converges to $x^*$ as $t \to \infty$.

Distances are sup-norm distances on $\mathbb{R}^S$, the derivatives are two-sided derivatives at
every $t \ge 0$, and global convergence from arbitrary positive states is not claimed. Complexes
have natural-number coordinates.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Section 1, p. 2; Theorem 2.4, p. 6; and Section 6, p.
16)][buxton2025realizations] (not read; unverified), stated there for networks whose complexes are
points of $\mathbb{R}^n$; the three senses of stability above, which make the source's asymptotic
stability within the class precise, are derived here. -/
theorem localAsymptoticStability_of_isRealizableBy [Fintype S] [Fintype ρ] [Fintype ρ']
    {N : ReactionNetwork S ρ} {N' : ReactionNetwork S ρ'} (hN' : IsWR0 N')
    (h : IsRealizableBy N N') {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x₀ : S → ℝ}
    (hx₀ : ∀ s, 0 < x₀ s) :
    (∃! x : S → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ N'.stoichiometricSubspace ∧
      N.massActionField k x = 0) ∧
      ∀ xstar : S → ℝ, (∀ s, 0 < xstar s) →
        xstar - x₀ ∈ N'.stoichiometricSubspace → N.massActionField k xstar = 0 →
          (∃ η > 0, ∀ z : S → ℝ,
          z - xstar ∈ N'.stoichiometricSubspace → ‖z - xstar‖ < η →
            ∃ x : ℝ → S → ℝ, x 0 = z ∧
              ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t) ∧
          (∀ ε > 0, ∃ η > 0, ∀ x : ℝ → S → ℝ,
          (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t) →
            x 0 - xstar ∈ N'.stoichiometricSubspace → ‖x 0 - xstar‖ < η →
              ∀ t, 0 ≤ t → ‖x t - xstar‖ < ε) ∧
          (∃ η > 0, ∀ x : ℝ → S → ℝ,
          (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t) →
            x 0 - xstar ∈ N'.stoichiometricSubspace → ‖x 0 - xstar‖ < η →
              Filter.Tendsto x Filter.atTop (nhds xstar)) := by
  obtain ⟨k', hk', hkk'⟩ := h k hk
  rw [← massActionField_eq_of_isRealization hkk']
  exact ⟨N'.existsUnique_equilibrium hN'.2 hN'.1 hk' hx₀,
    (Domains.Biology.Dynamics.DeficiencyZero.localAsymptoticStability N' hN'.2 hN'.1 hk' hx₀).2⟩

/-- **Realizability forces the cone condition (natural-number complexes).** Take reaction networks
$N$ and $N'$ on the same finite species set $S$, with finitely many reactions, where $N'$ realizes
$N$: for every choice of positive rate constants on $N$ there are positive rate constants on $N'$
with the same mass-action field on the positive orthant. Then for every complex $y$, the reaction
cone $\mathrm{Cone}_N(y)$ (the nonnegative combinations of the reaction vectors $y' - y$ of the
reactions of $N$ with source $y$) is contained in $\mathrm{Cone}_{N'}(y)$, and if $N$ has a reaction
$y \to y'$ with $y' \ne y$, then $N'$ has a reaction from $y$ to a complex different from $y$.
Complexes have natural-number coordinates.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Theorem 2.8, p. 7, the implication from
realizability)][buxton2025realizations] (not read; unverified), stated there for networks whose
complexes are points of $\mathbb{R}^n$. -/
theorem reactionCone_le_of_isRealizableBy [Fintype S] [Fintype ρ] [Fintype ρ']
    {N : ReactionNetwork S ρ} {N' : ReactionNetwork S ρ'} (h : IsRealizableBy N N')
    (y : S → ℕ) :
    reactionCone N y ≤ reactionCone N' y ∧
      ((∃ r, N.src r = y ∧ N.prod r ≠ y) → ∃ r', N'.src r' = y ∧ N'.prod r' ≠ y) := by
  have hr := WeaklyReversibleDeficiencyZeroRealizations.reactionCone_le_of_isRealizableBy
    (toReal_isRealizableBy h) (fun s => (y s : ℝ))
  rw [toReal_reactionCone, toReal_reactionCone] at hr
  refine ⟨hr.1, fun ⟨r, hr', hne⟩ => ?_⟩
  obtain ⟨r', h₁, h₂⟩ := hr.2 ⟨r, by simp [toReal, hr'], fun e => hne (cast_injective e)⟩
  exact ⟨r', cast_injective h₁, fun e => h₂ (by simp [toReal, e])⟩

end NatComplexes

end Domains.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizations
