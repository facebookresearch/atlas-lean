/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Domains.Biology.PopulationGenetics.Coalescent.Topology
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Ranked tree-child networks

Bienvenu, Lambert and Steel attach to a tree-child network the order in time of its events. Its
internal vertices fall into *events*: one vertex (a *branching*), or three vertices (a
*reticulation event*: a reticulation vertex and its two parents). A *ranked tree-child network*
(RTCN) is a tree-child network with a strict total order of its events in which the event of a
vertex comes after the events of its genealogical ancestors. Its *profile* records which events,
in order, are branchings.

## Main definitions

* `GenealogicallyPrecedes`, `SameEvent`: the genealogical order and the event relation;
* `IsRanking`: rankings, recorded as rank functions on the vertices;
* `profile`, `branchingNumber`: the profile of a ranking and its number of branchings;
* `LeafLabelledDigraph`, `IsLeafLabelledTreeChild`, `LeafLabelledDigraph.Iso`: rooted directed
  graphs with labelled leaves, the tree-child ones, and their isomorphisms;
* `RankedLeafLabelledDigraph`, `IsRTCN`, `RankedLeafLabelledDigraph.Iso`: the same with a rank
  function, the leaf-labelled RTCNs, and their isomorphisms;
* `profileCount`, `branchingCount`, `rtcnCount`: the numbers of leaf-labelled RTCNs with $\ell$
  leaves and a given profile, with $b$ branchings, and in all;
* `rankedTreeCount`, `profileWeight`: $T_\ell = \ell!\,(\ell-1)!/2^{\ell-1}$ and the product
  $\prod_k (q_k + (k-1)(1-q_k))$;
* `IsTemporal`: temporal networks;
* `BackwardEvent`, `BackwardEvents`, `backwardNetwork`, `backwardChoiceLaw`: the backward
  construction of RTCNs from lineages and its independent uniform choices;
* `branchingLaw`: the masses $C_{\ell,b}/C_\ell$ on the numbers of branchings.

## Main results

* `sum_profileWeight`: the weights of all profiles of length $n$ sum to $n!$;
* `sum_profileWeight_of_card_eq`: those with $b$ entries equal to $1$ sum to the unsigned
  Stirling number of the first kind ${n \brack b}$;
* `rankedTreeCount_mul_two_pow`, `rankedTreeCount_eq_card_rankedHistory`: $T_\ell$ is an integer,
  the number of ranked labelled histories of $\ell$ labelled leaves.

The enumeration, sampling and asymptotic results of the source are stated in
`WantedExt.Biology.Phylogenetics.RankedTreeChildNetworksWanted`.

## Implementation notes

Networks are the binary phylogenetic networks of
`Domains.Biology.Phylogenetics.FewReticulationNetworkCounts`, with a root of in-degree $0$ and
out-degree $2$ as in the source's Definition 1.1, and tree-child networks are its `IsTreeChild`:
every vertex with a child has a child whose in-degree is not $2$.

A ranking is recorded by a rank function $t$ rather than by an order on the set of events: the
vertices with children get the values $1, \dots, N$, two of them get the same value exactly when
they are related by the event relation, and the value increases along the genealogical order;
the leaves get the value $0$.

Leaf-labelled networks are counted up to isomorphisms that fix the root, the leaf labels and
the ranks, on vertex sets $\{0, \dots, m-1\}$ of every size $m$. The count `profileCount` is the
number of isomorphism classes; it is a natural number, and $0$ if there are infinitely many.
`LeafLabelledDigraph` and `LeafLabelledDigraph.Iso` play the role of `LeafLabelled` and
`LeafLabelledIso` of `Domains.Biology.Phylogenetics.FewReticulationNetworkCounts`, which are not
reused: `LeafLabelled m ℓ` fixes the number $m$ of vertices and puts the leaf conditions into the
type, so `backwardNetwork` could not be defined without proving that the backward construction
yields those conditions, which is part of the sampling statement; and the isomorphisms here must
also preserve the ranks.

The backward construction relabels the lineages after a coalescence as the ranked labelled
histories of `MathlibExt.Biology.PopulationGenetics.Coalescent.RankedHistory` do: the new lineage
takes the smaller position of the pair and the other lineages keep their order. After a
reticulation the two new lineages take the positions of the pair, the position of the hybrid
lineage is removed, and the other lineages keep their order. The code of `backwardStep` and
`backwardRun` is adapted from `mergeBlocks` and `blocksAfter` of
`Domains/Biology/PopulationGenetics/Coalescent/Topology.lean` (the positions of the pair and the
fold over the steps), and `backwardChoiceLaw` follows `randomJoining` of the same module.

## References

* [F. Bienvenu, A. Lambert and M. Steel, *Combinatorial and stochastic properties of ranked
  tree-child networks*][bienvenu2021ranked]: Definitions 1.1–1.5 and 2.2, Section 1.2, Theorem 2.3
  with its proof, Corollary 2.4 with its proof, and Proposition 2.6.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat ENNReal

namespace Domains.Biology.Phylogenetics.RankedTreeChildNetworks

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Digraph.SecondNeighborhood (outDegree)
open MathlibExt.Biology.PopulationGenetics.Coalescent (LineagePair RankedHistory)

section Network

variable {V : Type*}

/-- **The genealogical order of a network.** For vertices $u$ and $v$ of a finite directed
graph $G$, $u$ precedes $v$ when some directed path from $u$ to $v$ uses a tree edge: an edge
$a \to b$ whose head $b$ is not a reticulation vertex, that is, does not have in-degree $2$.

Source: introduced here, for the genealogical order of [Bienvenu, Lambert and Steel,
*Combinatorial and stochastic properties of ranked tree-child networks* (§1.2)][bienvenu2021ranked],
which is defined there on tree-child networks, with a tree edge an edge whose head is a tree
vertex or a leaf (§1.1). -/
def GenealogicallyPrecedes [Finite V] (G : Digraph V) (u v : V) : Prop :=
  ∃ a b, Relation.ReflTransGen G.Adj u a ∧ G.Adj a b ∧ ¬ IsReticulation G b ∧
    Relation.ReflTransGen G.Adj b v

/-- **The event relation of a network.** Vertices $u$ and $v$ of a finite directed graph $G$
are related when $u = v$, when an edge joins them whose head is a reticulation vertex (a vertex
of in-degree $2$), or when they have a common child.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Definition 1.3)][bienvenu2021ranked], where the relation is defined on the
internal vertices of a tree-child network and its classes are the events. -/
def SameEvent [Finite V] (G : Digraph V) (u v : V) : Prop :=
  u = v ∨ (G.Adj u v ∧ IsReticulation G v) ∨ (G.Adj v u ∧ IsReticulation G u) ∨
    ∃ w, G.Adj u w ∧ G.Adj v w

/-- **Rankings of a network, as rank functions.** A function $t$ from the vertices of a finite
directed graph $G$ to $\mathbb N$ such that

* $t(v) = 0$ exactly when $v$ has no child;
* for vertices $u$ and $v$ with children, $t(u) = t(v)$ exactly when $u$ and $v$ are related by
  the event relation ($u = v$, or an edge joins them whose head has in-degree $2$, or they have a
  common child);
* for vertices $u$ and $v$ with children, $t(u) < t(v)$ whenever $u$ precedes $v$ in the
  genealogical order (some directed path from $u$ to $v$ uses an edge whose head does not have
  in-degree $2$);
* every $k$ with $1 \le k \le t(v)$, for some vertex $v$, is a value of $t$.

Source: introduced here, for the chronological order of a ranked tree-child network of
[Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked tree-child
networks* (Definition 1.4)][bienvenu2021ranked], which is defined there as a strict total order
on the events of a tree-child network such that the event of $u$ comes before the event of $v$
whenever $u$ precedes $v$ in the genealogical order. -/
def IsRanking [Finite V] (G : Digraph V) (t : V → ℕ) : Prop :=
  (∀ v, t v = 0 ↔ outDegree G v = 0) ∧
    (∀ u v, outDegree G u ≠ 0 → outDegree G v ≠ 0 → (t u = t v ↔ SameEvent G u v)) ∧
    (∀ u v, outDegree G u ≠ 0 → outDegree G v ≠ 0 → GenealogicallyPrecedes G u v → t u < t v) ∧
    ∀ v k, 1 ≤ k → k ≤ t v → ∃ u, t u = k

/-- **The profile of a rank function.** For a function $t$ from a set to $\mathbb N$ and
$n \in \mathbb N$, the vector $(q_1, \dots, q_n)$ of booleans in which $q_k$ is true exactly when
exactly one element has value $k$ (`Fin n` indexes $q_1, \dots, q_n$ from $0$).

Source: introduced here, for the profile of a ranked tree-child network of [Bienvenu, Lambert
and Steel, *Combinatorial and stochastic properties of ranked tree-child networks* (Definition
2.2)][bienvenu2021ranked], which is defined there, for a network with events
$U_1 \prec \dots \prec U_{\ell-1}$, by $q_k = 1$ when $U_k$ is a branching (an event with one
vertex) and $q_k = 0$ otherwise. -/
noncomputable def profile (t : V → ℕ) (n : ℕ) : Fin n → Bool :=
  open Classical in fun k => decide (Nat.card {v // t v = (k : ℕ) + 1} = 1)

/-- **The number of branchings of a rank function.** For a function $t$ from a set to
$\mathbb N$, the number of values $k \ge 1$ taken by exactly one element, as a natural number ($0$
if there are infinitely many such values).

Source: introduced here, for the number of branchings of a ranked tree-child network of
[Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked tree-child
networks* (Definition 1.3 and §1.4)][bienvenu2021ranked], which is there the number of events with
one vertex. -/
noncomputable def branchingNumber (t : V → ℕ) : ℕ :=
  Nat.card {k : ℕ // k ≠ 0 ∧ Nat.card {v // t v = k} = 1}

/-- **Temporal networks.** A finite directed graph $G$ is temporal when some function
$\tau$ from its vertices to $\mathbb R$ satisfies $\tau(u) = \tau(v)$ on every edge $u \to v$
whose head $v$ is a reticulation vertex (has in-degree $2$) and $\tau(u) < \tau(v)$ on every other
edge $u \to v$.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Definition 1.5)][bienvenu2021ranked], where it is stated for binary
phylogenetic networks. -/
def IsTemporal [Finite V] (G : Digraph V) : Prop :=
  ∃ τ : V → ℝ, ∀ u v, G.Adj u v →
    (IsReticulation G v → τ u = τ v) ∧ (¬ IsReticulation G v → τ u < τ v)

end Network

/-! ### Leaf-labelled networks and their counts -/

/-- **Rooted directed graphs with labelled leaves.** A directed graph on the vertices
$0, \dots, m - 1$ for some $m$, with a root and a vertex for each of the labels $1, \dots, \ell$
(`Fin ℓ` indexes the labels from $0$); no condition is imposed.

Source: derived here. -/
structure LeafLabelledDigraph (ℓ : ℕ) where
  /-- The number of vertices. -/
  size : ℕ
  /-- The directed graph. -/
  graph : Digraph (Fin size)
  /-- The root. -/
  root : Fin size
  /-- The vertex carrying each label. -/
  leaf : Fin ℓ → Fin size

/-- **Leaf-labelled tree-child networks.** A rooted directed graph with $\ell$ labelled leaves is
a leaf-labelled tree-child network when it is a tree-child network with its root (a binary
phylogenetic network, with a root of in-degree $0$ and out-degree $2$, in which every vertex with
a child has a child of in-degree other than $2$) and its labelling is a bijection from the labels
onto the vertices without children.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Definitions 1.1 and 1.2, §1.4)][bienvenu2021ranked], where the leaves carry
labels that identify them and the internal vertices are unlabelled. -/
def IsLeafLabelledTreeChild {ℓ : ℕ} (N : LeafLabelledDigraph ℓ) : Prop :=
  IsTreeChild N.graph N.root ∧ Function.Injective N.leaf ∧
    ∀ v, outDegree N.graph v = 0 ↔ ∃ i, N.leaf i = v

/-- **Isomorphism of rooted directed graphs with labelled leaves.** A bijection of the vertices
that carries edges to edges and non-edges to non-edges, the root to the root, and each labelled
vertex to the vertex with the same label.

Source: introduced here, for counting leaf-labeled networks as in [Bienvenu, Lambert and Steel,
*Combinatorial and stochastic properties of ranked tree-child networks* (§1.4)][bienvenu2021ranked],
where the leaves carry labels that identify them and the internal vertices are unlabelled. -/
def LeafLabelledDigraph.Iso {ℓ : ℕ} (N N' : LeafLabelledDigraph ℓ) : Prop :=
  ∃ e : Fin N.size ≃ Fin N'.size, e N.root = N'.root ∧ (∀ i, e (N.leaf i) = N'.leaf i) ∧
    ∀ u v, N.graph.Adj u v ↔ N'.graph.Adj (e u) (e v)

/-- **Rooted directed graphs with labelled leaves and ranks.** A rooted directed graph with
$\ell$ labelled leaves on the vertices $0, \dots, m - 1$, together with a function from the
vertices to $\mathbb N$; no condition is imposed.

Source: derived here. -/
structure RankedLeafLabelledDigraph (ℓ : ℕ) extends LeafLabelledDigraph ℓ where
  /-- The rank of each vertex. -/
  rank : Fin size → ℕ

/-- **Leaf-labelled ranked tree-child networks.** A rooted directed graph with $\ell$ labelled
leaves and a rank function $t$ is a leaf-labelled ranked tree-child network (RTCN) when it is a
leaf-labelled tree-child network (a binary phylogenetic network whose vertices with children all
have a child of in-degree other than $2$, with its labelling a bijection onto the vertices
without children) and $t$ is a ranking: $t$ vanishes exactly at the vertices without children,
takes the values $1, \dots, n$ for some $n$ at the other vertices, takes equal values at two of
them exactly when they are related by the event relation, and increases along the genealogical
order.

Source: introduced here, for the leaf-labelled ranked tree-child networks of [Bienvenu, Lambert
and Steel, *Combinatorial and stochastic properties of ranked tree-child networks* (Definition 1.4,
§1.4)][bienvenu2021ranked], which are defined there as tree-child networks with labelled leaves
together with a strict total order on their events such that the event of $u$ comes before the
event of $v$ whenever $u$ precedes $v$ in the genealogical order. -/
def IsRTCN {ℓ : ℕ} (N : RankedLeafLabelledDigraph ℓ) : Prop :=
  IsLeafLabelledTreeChild N.toLeafLabelledDigraph ∧ IsRanking N.graph N.rank

/-- **Isomorphism of ranked rooted directed graphs with labelled leaves.** A bijection of the
vertices that carries edges to edges and non-edges to non-edges, the root to the root and each
labelled vertex to the vertex with the same label, and that preserves the ranks.

Source: introduced here, for counting leaf-labeled ranked networks as in [Bienvenu, Lambert and
Steel, *Combinatorial and stochastic properties of ranked tree-child networks*
(§1.4)][bienvenu2021ranked], where the leaves carry labels that identify them and the internal
vertices are unlabelled. -/
def RankedLeafLabelledDigraph.Iso {ℓ : ℕ} (N N' : RankedLeafLabelledDigraph ℓ) : Prop :=
  ∃ e : Fin N.size ≃ Fin N'.size, e N.root = N'.root ∧ (∀ i, e (N.leaf i) = N'.leaf i) ∧
    (∀ u v, N.graph.Adj u v ↔ N'.graph.Adj (e u) (e v)) ∧ ∀ v, N'.rank (e v) = N.rank v

/-- **The number of RTCNs with a given profile.** For $\ell \in \mathbb N$ and a vector $q$ of
$\ell - 1$ booleans, the number of leaf-labelled ranked tree-child networks with $\ell$ leaves
whose rank function has profile $q$ (the $k$-th entry is true exactly when exactly one vertex has
rank $k$), counted up to isomorphisms fixing the root, the labels and the ranks, as a natural
number ($0$ if there are infinitely many classes).

Source: introduced here, for the number $F(q)$ of ranked tree-child networks with profile $q$ of
[Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked tree-child
networks* (Definition 2.2, Theorem 2.3)][bienvenu2021ranked], which counts leaf-labelled networks
whose events $U_1 \prec \dots \prec U_{\ell - 1}$ are branchings exactly where $q_k = 1$. -/
noncomputable def profileCount (ℓ : ℕ) (q : Fin (ℓ - 1) → Bool) : ℕ :=
  Nat.card (Quot fun N N' : {N : RankedLeafLabelledDigraph ℓ //
    IsRTCN N ∧ profile N.rank (ℓ - 1) = q} => N.1.Iso N'.1)

/-- **The number of RTCNs with a given number of branchings.** For $\ell, b \in \mathbb N$, the
number $C_{\ell,b}$ of leaf-labelled ranked tree-child networks with $\ell$ leaves whose rank
function takes exactly $b$ values $k \ge 1$ at exactly one vertex each, counted up to isomorphisms
fixing the root, the labels and the ranks, as a natural number ($0$ if there are infinitely many
classes).

Source: introduced here, for the number $C_{\ell,b}$ of ranked tree-child networks with $\ell$
labeled leaves and $b$ branchings of [Bienvenu, Lambert and Steel, *Combinatorial and stochastic
properties of ranked tree-child networks* (Theorem 2.3)][bienvenu2021ranked]. -/
noncomputable def branchingCount (ℓ b : ℕ) : ℕ :=
  Nat.card (Quot fun N N' : {N : RankedLeafLabelledDigraph ℓ //
    IsRTCN N ∧ branchingNumber N.rank = b} => N.1.Iso N'.1)

/-- **The number of RTCNs.** For $\ell \in \mathbb N$, the number $C_\ell$ of leaf-labelled
ranked tree-child networks with $\ell$ leaves, counted up to isomorphisms fixing the root, the
labels and the ranks, as a natural number ($0$ if there are infinitely many classes).

Source: introduced here, for the number $C_\ell$ of ranked tree-child networks with $\ell$
labeled leaves of [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of
ranked tree-child networks* (Corollary 2.4)][bienvenu2021ranked]. -/
noncomputable def rtcnCount (ℓ : ℕ) : ℕ :=
  Nat.card (Quot fun N N' : {N : RankedLeafLabelledDigraph ℓ // IsRTCN N} => N.1.Iso N'.1)

/-- **The proportions of RTCNs by number of branchings.** For $\ell \in \mathbb N$, the
measure on $\mathbb N$ with mass $C_{\ell,b}/C_\ell$ at each $b$, where $C_{\ell,b}$ and $C_\ell$
are the numbers of leaf-labelled ranked tree-child networks with $\ell$ leaves and $b$
branchings, and in all (with $x/0$ read as $0$, so that the measure is zero when $C_\ell = 0$).

Source: introduced here, for the law of the number $B_\ell$ of branchings of a uniform ranked
tree-child network with $\ell$ labeled leaves of [Bienvenu, Lambert and Steel, *Combinatorial and
stochastic properties of ranked tree-child networks* (Corollary 2.7)][bienvenu2021ranked]. -/
noncomputable def branchingLaw (ℓ : ℕ) : Measure ℕ :=
  Measure.sum fun b => ENNReal.ofReal ((branchingCount ℓ b : ℝ) / rtcnCount ℓ) • Measure.dirac b

/-! ### The weights of profiles and the number of ranked trees -/

/-- **The weight of a profile.** For a vector $q = (q_1, \dots, q_n)$ of booleans (`Fin n`
indexes it from $0$), the product $\prod_{k=1}^{n} (q_k + (k - 1)(1 - q_k))$, with true read as
$1$ and false as $0$: its factor is $1$ when $q_k$ is true and $k - 1$ when $q_k$ is false.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (Theorem 2.3)][bienvenu2021ranked]. -/
def profileWeight {n : ℕ} (q : Fin n → Bool) : ℕ :=
  ∏ k : Fin n, if q k then 1 else (k : ℕ)

/-- **The number of ranked trees.** For $\ell \in \mathbb N$, the natural number
$T_\ell = \ell!\,(\ell - 1)!/2^{\ell - 1}$, with $(\ell - 1)! = 2^{\ell - 1} = 1$ when $\ell = 0$
and the division rounded down.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (§1.4 and Theorem 2.3)][bienvenu2021ranked]. -/
def rankedTreeCount (ℓ : ℕ) : ℕ :=
  ℓ ! * (ℓ - 1)! / 2 ^ (ℓ - 1)

/-- **The weights of the profiles sum to a factorial.** For every $n \in \mathbb N$,
$\sum_{q \in \{0,1\}^n} \prod_{k=1}^{n} (q_k + (k - 1)(1 - q_k)) = n!$.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (proofs of Theorem 2.3 and Corollary 2.4)][bienvenu2021ranked]. -/
theorem sum_profileWeight (n : ℕ) : ∑ q : Fin n → Bool, profileWeight q = n ! := by
  have h := Fintype.prod_sum fun (k : Fin n) (x : Bool) => if x then 1 else (k : ℕ)
  beta_reduce at h
  simp only [profileWeight]
  rw [← h]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  rw [Fin.prod_univ_eq_prod_range (fun k => 1 + k) n, ← prod_range_add_one_eq_factorial]
  exact prod_congr rfl fun k _ => add_comm 1 k

/-- The weight of a profile of length `n + 1` through its first `n` entries and its last one. -/
private theorem profileWeight_snoc {n : ℕ} (q : Fin n → Bool) (x : Bool) :
    profileWeight (Fin.snoc q x : Fin (n + 1) → Bool) =
      profileWeight q * if x then 1 else n := by
  simp only [profileWeight, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]

/-- The number of true entries of a profile of length `n + 1` through its first `n` entries and
its last one. The same argument as the private `card_filter_snoc_eq` of
`MathlibExt/Probability/Distributions/DirichletMultinomial.lean`, for booleans; compare also the
private `sum_snoc` of `Domains/Biology/Omics/MinimumHypergeometric.lean`. -/
private theorem card_filter_snoc {n : ℕ} (q : Fin n → Bool) (x : Bool) :
    #{k | (Fin.snoc q x : Fin (n + 1) → Bool) k} = #{k | q k} + if x then 1 else 0 := by
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- A sum over the vectors of `n + 1` booleans, split by the last entry. The same argument as the
private `sum_fin_succ_bool` of `Domains/Biology/Epidemiology/ReinfectionCounts.lean`, which splits
by the first entry. -/
private theorem sum_fun_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℕ) :
    ∑ q, f q =
      ∑ p : Fin n → Bool, f (Fin.snoc p true) + ∑ p : Fin n → Bool, f (Fin.snoc p false) := by
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- **The weights of the profiles with $b$ branchings are Stirling numbers.** For all
$n, b \in \mathbb N$, the sum of $\prod_{k=1}^{n} (q_k + (k - 1)(1 - q_k))$ over the vectors
$q \in \{0,1\}^n$ with exactly $b$ entries equal to $1$ is the unsigned Stirling number of the
first kind ${n \brack b}$, the number of permutations of $n$ elements with $b$ cycles.

Source: [Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked
tree-child networks* (proof of Theorem 2.3; §1.4 for the permutations)][bienvenu2021ranked]. -/
theorem sum_profileWeight_of_card_eq (n b : ℕ) :
    ∑ q : Fin n → Bool with #{k | q k} = b, profileWeight q = Nat.stirlingFirst n b := by
  induction n generalizing b with
  | zero =>
    rcases b with _ | b
    · simp [profileWeight]
    · simp [Nat.stirlingFirst]
  | succ n ih =>
    rw [sum_filter, sum_fun_succ]
    simp only [profileWeight_snoc, card_filter_snoc, ite_true, Bool.false_eq_true, ite_false,
      mul_one, add_zero]
    have hfalse : (∑ x : Fin n → Bool, if #{k | x k} = b then profileWeight x * n else 0) =
        Nat.stirlingFirst n b * n := by
      rw [← ih b, sum_mul, sum_filter]
    rw [hfalse]
    rcases b with _ | b
    · simp only [Nat.add_one_ne_zero, ite_false, sum_const_zero, zero_add,
        Nat.stirlingFirst_succ_zero]
      rcases n with _ | n <;> simp
    · simp only [Nat.add_right_cancel_iff]
      rw [← sum_filter, ih b, Nat.stirlingFirst_succ_succ]
      ring

/-- **$T_\ell$ counts ranked labelled histories.** For every $\ell \in \mathbb N$, $T_\ell$ is
the number of ranked labelled histories of $\ell$ labelled leaves: the sequences of choices, from
$\ell$ lineages down to one, of the unordered pair of lineages that coalesces next.

Source: derived here. -/
theorem rankedTreeCount_eq_card_rankedHistory (ℓ : ℕ) :
    rankedTreeCount ℓ = Fintype.card (RankedHistory ℓ) := by
  rw [rankedTreeCount,
    ← MathlibExt.Biology.PopulationGenetics.Coalescent.card_rankedHistory_mul_two_pow,
    Nat.mul_div_cancel _ (by positivity)]

/-- **The number of ranked trees is an integer.** For every $\ell \in \mathbb N$,
$T_\ell \cdot 2^{\ell - 1} = \ell!\,(\ell - 1)!$.

Source: derived here. -/
theorem rankedTreeCount_mul_two_pow (ℓ : ℕ) :
    rankedTreeCount ℓ * 2 ^ (ℓ - 1) = ℓ ! * (ℓ - 1)! := by
  rw [rankedTreeCount_eq_card_rankedHistory,
    MathlibExt.Biology.PopulationGenetics.Coalescent.card_rankedHistory_mul_two_pow]

/-! ### The backward construction -/

/-- **Events of the backward construction.** With $n$ lineages labelled $0, \dots, n - 1$, an
event is either the coalescence of an unordered pair of lineages, or a reticulation, given by a
lineage $h$ (the hybrid) and an unordered pair of other lineages.

Source: introduced here, for the events of the backward-time construction of [Bienvenu, Lambert
and Steel, *Combinatorial and stochastic properties of ranked tree-child networks* (§2.1, the
operations coal and ret; Corollary 2.5; Proposition 2.6)][bienvenu2021ranked], which are there
the coalescences of two lineages and the reticulations of three lineages, one of them the
hybrid. -/
abbrev BackwardEvent (n : ℕ) : Type :=
  LineagePair n ⊕ Σ h : Fin n, {s : Finset (Fin n) // s.card = 2 ∧ h ∉ s}

/-- **Sequences of events of the backward construction.** For $\ell$ leaves, a sequence of
events for $j = 0, \dots, \ell - 2$, the $j$-th acting on $\ell - j$ lineages.

Source: introduced here, for the successive events of the backward-time construction of
[Bienvenu, Lambert and Steel, *Combinatorial and stochastic properties of ranked tree-child
networks* (Proposition 2.6)][bienvenu2021ranked], which acts on $\ell, \ell - 1, \dots, 2$
lineages until one lineage is left. -/
abbrev BackwardEvents (ℓ : ℕ) : Type :=
  (j : Fin (ℓ - 1)) → BackwardEvent (ℓ - j)

-- The state of the backward construction: the vertices at the tops of the current lineages, in
-- order; the number of vertices created; the edges; and the ranks given to the created internal
-- vertices.
@[nolint docBlame]
abbrev BackwardState : Type := List ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

-- One event of the backward construction, at rank `r`: a coalescence of the lineages at
-- positions `a < b` adds a vertex with edges to their tops; a reticulation with hybrid `h` and
-- pair `a < b` adds two vertices with edges to the tops at `a` and `b` and to a third new vertex,
-- which has an edge to the top at `h`. The new vertices take the positions `a` and `b`, and
-- position `h` is removed. Adapted from `mergeBlocks` of
-- `Domains/Biology/PopulationGenetics/Coalescent/Topology.lean`.
@[nolint docBlame]
def backwardStep (r : ℕ) (st : BackwardState) {n : ℕ} : BackwardEvent n → BackwardState
  | .inl s =>
    let a := (s.1.map Fin.valEmbedding).min.getD 0
    let b := (s.1.map Fin.valEmbedding).max.getD 0
    ((st.1.set a st.2.1).eraseIdx b, st.2.1 + 1,
      (st.2.1, st.1.getD a 0) :: (st.2.1, st.1.getD b 0) :: st.2.2.1, (st.2.1, r) :: st.2.2.2)
  | .inr ⟨h, s⟩ =>
    let a := (s.1.map Fin.valEmbedding).min.getD 0
    let b := (s.1.map Fin.valEmbedding).max.getD 0
    let m := st.2.1
    (((st.1.set a m).set b (m + 1)).eraseIdx h, m + 3,
      (m, st.1.getD a 0) :: (m, m + 2) :: (m + 1, st.1.getD b 0) :: (m + 1, m + 2) ::
        (m + 2, st.1.getD h 0) :: st.2.2.1,
      (m, r) :: (m + 1, r) :: (m + 2, r) :: st.2.2.2)

-- The backward construction run on a sequence of events: start from the leaves `0, …, ℓ - 1` as
-- lineages and apply the `j`-th event at rank `ℓ - 1 - j`. Adapted from `blocksAfter` of
-- `Domains/Biology/PopulationGenetics/Coalescent/Topology.lean`.
@[nolint docBlame]
def backwardRun {ℓ : ℕ} (s : BackwardEvents ℓ) : BackwardState :=
  (List.finRange (ℓ - 1)).foldl
    (fun st (j : Fin (ℓ - 1)) => backwardStep (ℓ - 1 - (j : ℕ)) st (s j)) (List.range ℓ, ℓ, [], [])

-- One event of the backward construction creates vertices.
theorem le_backwardStep_size (r : ℕ) (st : BackwardState) {n : ℕ} (e : BackwardEvent n) :
    st.2.1 ≤ (backwardStep r st e).2.1 := by
  rcases e with p | ⟨h, p⟩ <;> simp [backwardStep]

-- The backward construction creates at least the `ℓ` leaves.
theorem le_backwardRun_size {ℓ : ℕ} (s : BackwardEvents ℓ) : ℓ ≤ (backwardRun s).2.1 := by
  suffices h : ∀ (l : List (Fin (ℓ - 1))) (st : BackwardState), st.2.1 ≤
      (l.foldl (fun st (j : Fin (ℓ - 1)) => backwardStep (ℓ - 1 - (j : ℕ)) st (s j)) st).2.1 from
    h _ (List.range ℓ, ℓ, [], [])
  intro l
  induction l with
  | nil => intro st; exact le_rfl
  | cons j l ih =>
    intro st
    exact le_trans (le_backwardStep_size _ _ _) (ih _)

/-- **The network of the backward construction.** For $\ell$ leaves and a sequence of events,
the ranked rooted directed graph with $\ell$ labelled leaves built backwards in time: start from
the leaves $0, \dots, \ell - 1$ as lineages; the $j$-th event, at rank $\ell - 1 - j$, either
lets the lineages at positions $a < b$ coalesce (a new vertex with edges to the tops of both
lineages), after which the new lineage takes position $a$ and position $b$ is removed, or lets the
hybrid lineage at position $h$ reticulate with those at $a < b$ (two new vertices, one with an edge
to the top at $a$ and one with an edge to the top at $b$, each with an edge to a third new vertex,
which has an edge to the top at $h$), after which the two new lineages take the positions $a$ and
$b$ and position $h$ is removed; the other lineages keep their order. The vertices created are
numbered $0, 1, 2, \dots$ in order of creation, from the leaves on; the graph is on these vertices
(on the single vertex $0$ when none is created), its root is the last vertex, leaf $i$ is vertex
$i$, the vertices created by an event have its rank, and the leaves have rank $0$.

Source: introduced here, for the backward-time construction of [Bienvenu, Lambert and Steel,
*Combinatorial and stochastic properties of ranked tree-child networks* (§2.1, Proposition
2.6)][bienvenu2021ranked], which builds a ranked tree-child network from $\ell$ labeled lineages
by coalescences of two lineages and reticulations of three lineages until one lineage is left. -/
def backwardNetwork {ℓ : ℕ} (s : BackwardEvents ℓ) : RankedLeafLabelledDigraph ℓ where
  size := max (backwardRun s).2.1 1
  graph := ⟨fun u v => ((u : ℕ), (v : ℕ)) ∈ (backwardRun s).2.2.1⟩
  root := ⟨max (backwardRun s).2.1 1 - 1, by omega⟩
  leaf i := ⟨i, lt_of_lt_of_le i.2 (le_trans (le_backwardRun_size s) (le_max_left _ _))⟩
  rank v := ((backwardRun s).2.2.2.lookup (v : ℕ)).getD 0

-- Adjacency in the network of the backward construction is decidable: it is membership in the
-- list of edges built.
instance instDecidableRelBackwardNetworkAdj {ℓ : ℕ} (s : BackwardEvents ℓ) :
    DecidableRel (backwardNetwork s).graph.Adj := by
  unfold backwardNetwork
  infer_instance

/-- **Independent uniform choices of backward events.** For $\ell$ leaves, the product over
$j = 0, \dots, \ell - 2$ of the uniform probability measures on the events acting on $\ell - j$
lineages: the coalescences of a pair and the reticulations of a hybrid lineage with a pair of
other lineages.

Source: introduced here, for the random choices of the backward-time construction of [Bienvenu,
Lambert and Steel, *Combinatorial and stochastic properties of ranked tree-child networks*
(Proposition 2.6)][bienvenu2021ranked], where each step chooses uniformly among all possible
events. -/
noncomputable def backwardChoiceLaw (ℓ : ℕ) : Measure (BackwardEvents ℓ) :=
  Measure.pi fun j => ProbabilityTheory.uniformOn (Set.univ : Set (BackwardEvent (ℓ - j)))

end Domains.Biology.Phylogenetics.RankedTreeChildNetworks
