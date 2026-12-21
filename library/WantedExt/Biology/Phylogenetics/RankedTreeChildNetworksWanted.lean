/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.RankedTreeChildNetworks
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Enumeration and uniform sampling of ranked tree-child networks

Bienvenu, Lambert and Steel count the ranked tree-child networks (RTCNs) with $\ell$ labelled
leaves by profile, by number of branchings and in all, sample them uniformly by a backward
construction, and derive the law of the profile and of the number of branchings of a uniform
RTCN. They also relate RTCNs to temporal networks and show that the proportion of rankable
tree-child networks tends to $0$. The networks, their rankings and counts, and the backward
construction are defined in `Domains.Biology.Phylogenetics.RankedTreeChildNetworks`.

## Main statements

* `IsRTCN.events`: an RTCN with $\ell$ leaves has $\ell - 1$ events, each a branching or a
  reticulation event, the first a branching (Definitions 1.3 and 2.2, §2.1);
* `isTemporal_iff_exists_isRanking`: a tree-child network is temporal exactly when it admits a
  ranking (Proposition 1.6);
* `tendsto_rankable_div_treeChild_vertexLabelled`, `tendsto_rankable_div_treeChild_leafLabelled`:
  the proportion of rankable tree-child networks tends to $0$ (the two paragraphs of
  Proposition 1.8);
* `profileCount_eq`, `branchingCount_eq`, `rtcnCount_eq`: the numbers $F(q)$, $C_{\ell,b}$ and
  $C_\ell$ (Theorem 2.3 and Corollary 2.4);
* `backwardNetwork_uniform`: the backward construction with independent uniform choices samples
  a uniform RTCN (Proposition 2.6);
* `profileCount_div_rtcnCount`, `branchingCount_div_rtcnCount`, `integral_branchingLaw`,
  `tendsto_etvDist_branchingLaw_poisson`, `tendsto_integral_branchingLaw_gaussian`: the profile of
  a uniform RTCN and its number of branchings (Corollary 2.7).

## References

* [F. Bienvenu, A. Lambert and M. Steel, *Combinatorial and stochastic properties of ranked
  tree-child networks*][bienvenu2021ranked]: Propositions 1.6 and 1.8, Theorem 2.3,
  Corollary 2.4, Proposition 2.6 and Corollary 2.7.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Nat ENNReal BoundedContinuousFunction

namespace WantedExt.Biology.Phylogenetics.RankedTreeChildNetworksWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Domains.Biology.Phylogenetics.RankedTreeChildNetworks
open Digraph.SecondNeighborhood (outDegree)

/-! ### Rankable and temporal tree-child networks -/

/-- **Temporal tree-child networks are the rankable ones.** Let $G$ be a tree-child network on a
finite vertex set with root $r$: a binary phylogenetic network (a finite acyclic directed graph
in which every vertex is reachable from $r$, $r$ has in-degree $0$ and out-degree $2$, and every
other vertex has in-degree $1$ and out-degree $0$ or $2$, or in-degree $2$ and out-degree $1$)
in which every vertex with a child has a child of in-degree other than $2$. Then $G$ is temporal
(some $\tau$ from the vertices to $\mathbb R$ is constant along the edges whose head has
in-degree $2$ and increases along the other edges) if and only if $G$ admits a ranking: a function
$t$ from the vertices to $\mathbb N$ that vanishes exactly at the vertices without children, takes
the values $1, \dots, n$ for some $n$ at the other vertices, takes equal values at two of them
exactly when they are related by the event relation, and increases along the genealogical order.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Proposition 1.6)][bienvenu2021ranked], where the second condition is that
$G$ is the underlying network of a ranked tree-child network, a strict total order on its events
compatible with the genealogical order. -/
theorem_wanted isTemporal_iff_exists_isRanking {V : Type*} [Finite V] (G : Digraph V) (r : V)
    (hG : IsTreeChild G r) :
    IsTemporal G ↔ ∃ t : V → ℕ, IsRanking G t

/-- **Almost no vertex-labelled tree-child network is rankable.** For $n \in \mathbb N$, let
$\tilde C_n$ be the number of tree-child networks on the vertices $0, \dots, n - 1$ (pairs of a
directed graph on these vertices and a root with which it is a tree-child network) and
$\tilde R_n$ the number of those whose graph admits a ranking. Then $\tilde R_n/\tilde C_n \to 0$
as $n \to \infty$, with $0/0$ read as $0$.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (§1.3, Proposition 1.8, first paragraph)][bienvenu2021ranked]. -/
theorem_wanted tendsto_rankable_div_treeChild_vertexLabelled :
    Tendsto (fun n : ℕ =>
      (Nat.card {p : Digraph (Fin n) × Fin n // IsTreeChild p.1 p.2 ∧ ∃ t, IsRanking p.1 t} : ℝ) /
        Nat.card {p : Digraph (Fin n) × Fin n // IsTreeChild p.1 p.2}) atTop (𝓝 0)

/-- **Almost no leaf-labelled tree-child network is rankable.** For $\ell \in \mathbb N$, the
leaf-labelled tree-child networks with $\ell$ leaves, counted up to isomorphisms fixing the root
and the labels, are finitely many; let $C_\ell$ be their number and $R_\ell$ the number of those
whose graph admits a ranking. Then $R_\ell/C_\ell \to 0$ as $\ell \to \infty$, with $0/0$ read
as $0$.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (§1.3, Proposition 1.8, second paragraph)][bienvenu2021ranked], where
$C_\ell$ and $R_\ell$ are numbers of networks. -/
theorem_wanted tendsto_rankable_div_treeChild_leafLabelled :
    (∀ ℓ : ℕ, Finite (Quot fun N N' : {N : LeafLabelledDigraph ℓ // IsLeafLabelledTreeChild N} =>
      N.1.Iso N'.1)) ∧
    Tendsto (fun ℓ : ℕ =>
      (Nat.card (Quot fun N N' : {N : LeafLabelledDigraph ℓ //
          IsLeafLabelledTreeChild N ∧ ∃ t, IsRanking N.graph t} => N.1.Iso N'.1) : ℝ) /
        Nat.card (Quot fun N N' : {N : LeafLabelledDigraph ℓ // IsLeafLabelledTreeChild N} =>
          N.1.Iso N'.1)) atTop (𝓝 0)

/-! ### The events of an RTCN -/

/-- **The events of an RTCN.** Let $\ell \ge 2$ and consider a leaf-labelled ranked tree-child
network with $\ell$ leaves. The ranks of its vertices with children are exactly
$1, \dots, \ell - 1$ (its events form a sequence $U_1 \prec \dots \prec U_{\ell-1}$, and
$b + r = \ell - 1$ for its $b$ branchings and $r$ reticulation events). For each
$k = 1, \dots, \ell - 1$ the vertices of rank $k$ form a branching (exactly one vertex) or a
reticulation event: a reticulation vertex $h$ (of in-degree $2$) and two distinct parents of $h$.
Exactly one vertex has rank $1$: the first event is a branching ($q_1 = 1$).

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Definition 1.3; Definition 2.2 and its closing note; §2.1, the
reticulation of $u$ and $v$ with the hybrid $h$, and $r + b = \ell - 1$;
§1.4)][bienvenu2021ranked]. -/
theorem_wanted IsRTCN.events (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (N : RankedLeafLabelledDigraph ℓ)
    (hN : IsRTCN N) :
    (∀ k, (∃ v, outDegree N.graph v ≠ 0 ∧ N.rank v = k) ↔ 1 ≤ k ∧ k ≤ ℓ - 1) ∧
      (∀ k, 1 ≤ k → k ≤ ℓ - 1 → Nat.card {v // N.rank v = k} = 1 ∨
        ∃ h p p', p ≠ p' ∧ N.graph.Adj p h ∧ N.graph.Adj p' h ∧ IsReticulation N.graph h ∧
          ∀ v, N.rank v = k ↔ v = h ∨ v = p ∨ v = p') ∧
      Nat.card {v // N.rank v = 1} = 1

/-! ### Enumeration -/

/-- **Enumeration of RTCNs by profile.** For $\ell \ge 2$ and every vector
$q = (q_1, \dots, q_{\ell-1})$ of booleans, the number $F(q)$ of leaf-labelled ranked tree-child
networks with $\ell$ leaves and profile $q$ (for $k = 1, \dots, \ell - 1$, exactly one vertex has
rank $k$ exactly when $q_k$ is true), counted up to isomorphisms fixing the root, the labels and the
ranks, is

$$F(q) = \prod_{k=1}^{\ell-1} \big(q_k + (k-1)(1-q_k)\big)\, T_\ell, \qquad
T_\ell = \frac{\ell!\,(\ell-1)!}{2^{\ell-1}},$$

with true read as $1$ and false as $0$. In particular the number with every $q_k$ true is $T_\ell$.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Theorem 2.3; §1.4 for $T_\ell$ as the number of ranked trees with $\ell$
labeled leaves)][bienvenu2021ranked], which is stated there without a bound on $\ell$; the
statement here takes $\ell \ge 2$. -/
theorem_wanted profileCount_eq (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (q : Fin (ℓ - 1) → Bool) :
    profileCount ℓ q = profileWeight q * rankedTreeCount ℓ

/-- **Enumeration of RTCNs by number of branchings.** For $\ell \ge 2$ and $b \in \mathbb N$,
the number $C_{\ell,b}$ of leaf-labelled ranked tree-child networks with $\ell$ leaves and $b$
branchings (exactly $b$ ranks $k \ge 1$ are taken at exactly one vertex each), counted up to
isomorphisms fixing the root, the labels and the ranks, is
$C_{\ell,b} = {\ell - 1 \brack b}\, T_\ell$, where ${n \brack b}$ is the unsigned Stirling number
of the first kind (the number of permutations of $n$ elements with $b$ cycles) and
$T_\ell = \ell!\,(\ell-1)!/2^{\ell-1}$.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Theorem 2.3; §1.4 for the permutations)][bienvenu2021ranked], which is
stated there without a bound on $\ell$; the statement here takes $\ell \ge 2$. -/
theorem_wanted branchingCount_eq (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (b : ℕ) :
    branchingCount ℓ b = Nat.stirlingFirst (ℓ - 1) b * rankedTreeCount ℓ

/-- **The number of RTCNs.** For $\ell \ge 2$, the number of leaf-labelled ranked tree-child
networks with $\ell$ leaves, counted up to isomorphisms fixing the root, the labels and the ranks,
is $C_\ell = \ell!\,\big((\ell-1)!\big)^2/2^{\ell-1}$.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Corollary 2.4)][bienvenu2021ranked]. -/
theorem_wanted rtcnCount_eq (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (rtcnCount ℓ : ℚ) = (ℓ ! * ((ℓ - 1)! : ℚ) ^ 2) / 2 ^ (ℓ - 1)

/-! ### Uniform sampling -/

/-- **Uniform sampling of RTCNs backwards in time.** Let $\ell \ge 2$. For every sequence of
backward events, the network built by the backward construction (start from the $\ell$ leaves as
lineages; at each step let two lineages coalesce, or let three lineages reticulate with one of
them as the hybrid, until one lineage is left) is a leaf-labelled ranked tree-child network. When
the event at each step is chosen uniformly and independently among the $\binom{k+1}{2}$
coalescences of a pair of lineages and the $(k-1)\binom{k+1}{2}$ reticulations of a hybrid lineage
with a pair of other lineages, $k + 1$ being the number of lineages left, the built network is
isomorphic to any given leaf-labelled ranked tree-child network with $\ell$ leaves, by an
isomorphism fixing the root, the labels and the ranks, with probability $1/C_\ell$, where $C_\ell$
is the number of these networks up to such isomorphisms.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (§2.1, Proposition 2.6)][bienvenu2021ranked]. -/
theorem_wanted backwardNetwork_uniform (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (∀ s : BackwardEvents ℓ, IsRTCN (backwardNetwork s)) ∧
      ∀ N : RankedLeafLabelledDigraph ℓ, IsRTCN N →
        backwardChoiceLaw ℓ {s | (backwardNetwork s).Iso N} = (rtcnCount ℓ : ℝ≥0∞)⁻¹

/-! ### The profile and the number of branchings of a uniform RTCN -/

/-- **The profile of a uniform RTCN.** For $\ell \ge 2$ and every vector
$q = (q_1, \dots, q_{\ell-1})$ of booleans, the proportion $F(q)/C_\ell$ of leaf-labelled ranked
tree-child networks with $\ell$ leaves (counted up to isomorphisms fixing the root, the labels and
the ranks) whose profile is $q$ (exactly one vertex has rank $k$ exactly when $q_k$ is true)
equals $\prod_{k=1}^{\ell-1} p_k(q_k)$ with $p_k(\text{true}) = 1/k$
and $p_k(\text{false}) = 1 - 1/k$: the profile of a uniform such network has the law of
independent Bernoulli variables $X_1, \dots, X_{\ell-1}$ with $\mathbb P(X_k = 1) = 1/k$.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Corollary 2.7)][bienvenu2021ranked]. -/
theorem_wanted profileCount_div_rtcnCount (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (q : Fin (ℓ - 1) → Bool) :
    (profileCount ℓ q : ℝ) / rtcnCount ℓ =
      ∏ k : Fin (ℓ - 1), if q k then 1 / ((k : ℝ) + 1) else 1 - 1 / ((k : ℝ) + 1)

/-- **The number of branchings of a uniform RTCN counts cycles.** For $\ell \ge 2$ and
$b \in \mathbb N$, the proportion $C_{\ell,b}/C_\ell$ of leaf-labelled ranked tree-child networks
with $\ell$ leaves (counted up to isomorphisms fixing the root, the labels and the ranks) that have
$b$ branchings equals the proportion of permutations of $\ell - 1$ elements whose number of cycles
of length at least $2$ plus number of fixed points is $b$: the number of branchings $B_\ell$ of a
uniform such network is distributed as the number of cycles, fixed points included, of a uniform
permutation of $\{1, \dots, \ell - 1\}$.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Corollary 2.7)][bienvenu2021ranked]. -/
theorem_wanted branchingCount_div_rtcnCount (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (b : ℕ) :
    (branchingCount ℓ b : ℝ) / rtcnCount ℓ =
      (Fintype.card {σ : Equiv.Perm (Fin (ℓ - 1)) //
        Multiset.card σ.cycleType + Fintype.card (Function.fixedPoints σ) = b} : ℝ) / (ℓ - 1)!

/-- **The mean number of branchings of a uniform RTCN.** For $\ell \ge 2$, the integral of $b$
against the measure with mass $C_{\ell,b}/C_\ell$ at each $b \in \mathbb N$ (the law of the
number of branchings $B_\ell$ of a uniform leaf-labelled ranked tree-child network with $\ell$
leaves) is the harmonic number $H_{\ell-1} = \sum_{k=1}^{\ell-1} 1/k$, that is,
$\mathbb E(B_\ell) = H_{\ell-1}$.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Corollary 2.7 (i))][bienvenu2021ranked]. -/
theorem_wanted integral_branchingLaw (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∫ b, (b : ℝ) ∂(branchingLaw ℓ) = harmonic (ℓ - 1)

/-- **Poisson approximation of the number of branchings.** As $\ell \to \infty$, the total
variation distance (the total variation of the difference of the two measures, infinite unless
both are finite) between the measure with mass $C_{\ell,b}/C_\ell$ at each $b \in \mathbb N$ (the
law of the number of branchings $B_\ell$ of a uniform leaf-labelled ranked tree-child network with
$\ell$ leaves) and the Poisson law with mean $H_{\ell-1} = \sum_{k=1}^{\ell-1} 1/k$ tends to $0$.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Corollary 2.7 (ii))][bienvenu2021ranked]. -/
theorem_wanted tendsto_etvDist_branchingLaw_poisson :
    Tendsto (fun ℓ : ℕ =>
      etvDist (branchingLaw ℓ) (poissonMeasure (harmonic (ℓ - 1) : ℝ).toNNReal)) atTop (𝓝 0)

/-- **Central limit theorem for the number of branchings.** For every bounded continuous
$f : \mathbb R \to \mathbb R$, as $\ell \to \infty$ the integral of
$f\big((b - \log \ell)/\sqrt{\log \ell}\big)$ against the measure with mass $C_{\ell,b}/C_\ell$
at each $b \in \mathbb N$ (the law of the number of branchings $B_\ell$ of a uniform leaf-labelled
ranked tree-child network with $\ell$ leaves) tends to $\mathbb E f(Z)$ for a standard normal
variable $Z$, with $x/0$ read as $0$: $(B_\ell - \log \ell)/\sqrt{\log \ell}$ converges in
distribution to $\mathcal N(0, 1)$.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Corollary 2.7 (ii))][bienvenu2021ranked]. -/
theorem_wanted tendsto_integral_branchingLaw_gaussian (f : ℝ →ᵇ ℝ) :
    Tendsto (fun ℓ : ℕ =>
      ∫ b, f (((b : ℝ) - Real.log ℓ) / √(Real.log ℓ)) ∂(branchingLaw ℓ)) atTop
      (𝓝 (∫ x, f x ∂(gaussianReal 0 1)))

end WantedExt.Biology.Phylogenetics.RankedTreeChildNetworksWanted
