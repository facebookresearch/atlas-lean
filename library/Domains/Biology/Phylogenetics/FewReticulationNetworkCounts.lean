/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Combinatorics.Digraph.SecondNeighborhood
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.GroupTheory.InducedPermutations
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Tree-child and normal phylogenetic networks with few reticulations

A binary phylogenetic network is a finite rooted connected directed acyclic graph without double edges
whose vertices are a unique root (in-degree $0$, out-degree $2$), leaves (in-degree $1$,
out-degree $0$), tree vertices (in-degree $1$, out-degree $2$) and reticulation vertices
(in-degree $2$, out-degree $1$). It is *tree-child* when no reticulation is the child of a
reticulation and every tree vertex has a child that is not a reticulation, and *normal* when it
is tree-child and no edge joins two vertices that a directed path of length at least $2$ already
joins. A network with $\ell$ leaves and $k$ reticulations has $2\ell + 2k - 1$ vertices.

Fuchs, Gittenberger and Mansouri count these networks in two ways: $T_{k,n}$ and $N_{k,n}$ count
the vertex-labelled tree-child and normal networks with $n$ vertices and $k$ reticulations, and
$\tilde T_{k,\ell}$ and $\tilde N_{k,\ell}$ the leaf-labelled ones with $\ell$ leaves.

## Main definitions

* `inDegree` and `Digraph.SecondNeighborhood.outDegree`: the numbers of parents and children
  of a vertex, respectively;
* `IsNetwork`, `IsTreeChild`, `IsNormal`: the three classes of networks, on a vertex type whose
  elements are the labels;
* `reticulationCount`, `leafCount`: the numbers of reticulations and of leaves;
* `vertexLabelledTreeChildCount`, `vertexLabelledNormalCount`: $T_{k,n}$ and $N_{k,n}$, the
  numbers of such networks on the labels $1, \dots, n$ with $k$ reticulations;
* `LeafLabelled`, `LeafLabelledIso`, `leafLabelledTreeChildCount`,
  `leafLabelledNormalCount`: $\tilde T_{k,\ell}$ and $\tilde N_{k,\ell}$, the numbers of such
  networks with $\ell$ labelled leaves, up to isomorphisms that fix the labels;
* `relabellings`, `labelSymmetries`: the number of distinct leaf relabellings up to isomorphism
  and the number of label permutations preserving the isomorphism class, respectively.

The page's counting results are stated in
`WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted`.

The tree-child networks of `WantedExt.Biology.TreeChildNetworkGrowthWanted` follow the other
common convention, a root of out-degree $1$ above the network, and their counts are indexed by
the number of non-root vertices; the two conventions count different objects, and no proved
library may import `WantedExt`.

## References

* Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
  networks with few reticulation vertices: exact enumeration and corrections", Australasian
  Journal of Combinatorics 81 (2021), 257–282, <https://ajc.maths.uq.edu.au/v81.p257>;
  arXiv:2006.15784, <https://doi.org/10.48550/arXiv.2006.15784>, Section 1 (the definitions and
  the notation for the four counts) and the Appendix (the labelling theorem).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

open Digraph.SecondNeighborhood (outDegree)

/-- The number of parents of a vertex in a finite directed graph. -/
noncomputable def inDegree {V : Type*} [Finite V] (G : Digraph V) (v : V) : ℕ :=
  Nat.card {u : V // G.Adj u v}

/-- **A binary phylogenetic network with a given root.** A finite directed acyclic graph in which
every vertex is reachable from the root `r`, the root has in-degree $0$ and
out-degree $2$, and every other vertex is a leaf (in-degree $1$, out-degree $0$), a tree vertex
(in-degree $1$, out-degree $2$) or a reticulation vertex (in-degree $2$, out-degree $1$).
Adjacency is a relation, so there are no double edges.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the definition of a binary phylogenetic network, items (a)–(d)). -/
def IsNetwork {V : Type*} [Finite V] (G : Digraph V) (r : V) : Prop :=
  G.IsAcyclic ∧ (∀ v, Relation.ReflTransGen G.Adj r v) ∧
    inDegree G r = 0 ∧ outDegree G r = 2 ∧
    ∀ v, v ≠ r →
      (inDegree G v = 1 ∧ (outDegree G v = 0 ∨ outDegree G v = 2)) ∨
        (inDegree G v = 2 ∧ outDegree G v = 1)

/-- **A reticulation vertex.** A vertex of in-degree $2$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1, item (d). -/
def IsReticulation {V : Type*} [Finite V] (G : Digraph V) (v : V) : Prop :=
  inDegree G v = 2

/-- **A tree-child network.** A phylogenetic network in which no reticulation vertex is the
child of a reticulation vertex and every tree vertex has a child that is not a reticulation
vertex; equivalently, every vertex with a child has a child that is not a reticulation.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (tree-child networks, after Cardona, Rosselló and Valiente). -/
def IsTreeChild {V : Type*} [Finite V] (G : Digraph V) (r : V) : Prop :=
  IsNetwork G r ∧ ∀ v, outDegree G v ≠ 0 → ∃ w, G.Adj v w ∧ ¬ IsReticulation G w

/-- **A normal network.** A tree-child network in which no edge joins two vertices that a
directed path of length at least $2$ already joins.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (normal networks, after Willson). -/
def IsNormal {V : Type*} [Finite V] (G : Digraph V) (r : V) : Prop :=
  IsTreeChild G r ∧ ∀ u v w, G.Adj u v → G.Adj u w → Relation.TransGen G.Adj w v → False

/-- **The number of reticulation vertices.**

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the notation $k$). -/
noncomputable def reticulationCount {V : Type*} [Finite V] (G : Digraph V) : ℕ :=
  Nat.card {v : V // IsReticulation G v}

/-- **The number of leaves.** The vertices with no outgoing edge.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1, item (b). -/
noncomputable def leafCount {V : Type*} [Finite V] (G : Digraph V) : ℕ :=
  Nat.card {v : V // outDegree G v = 0}

/-- **$T_{k,n}$, the number of vertex-labelled tree-child networks.** The tree-child networks
with $k$ reticulation vertices whose $n$ vertices are bijectively labelled by $1, \dots, n$,
counted once for each adjacency relation on those labels together with its root.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the notation $T_{k,n}$, and "vertex-labeled" for a bijective labelling of all
vertices). -/
noncomputable def vertexLabelledTreeChildCount (k n : ℕ) : ℕ :=
  Nat.card {p : Digraph (Fin n) × Fin n //
    IsTreeChild p.1 p.2 ∧ reticulationCount p.1 = k}

/-- **$N_{k,n}$, the number of vertex-labelled normal networks.** The normal networks with $k$
reticulation vertices whose $n$ vertices are bijectively labelled by $1, \dots, n$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the notation $N_{k,n}$). -/
noncomputable def vertexLabelledNormalCount (k n : ℕ) : ℕ :=
  Nat.card {p : Digraph (Fin n) × Fin n //
    IsNormal p.1 p.2 ∧ reticulationCount p.1 = k}

/-- **A rooted digraph presentation on `Fin m` with `ℓ` labelled sinks.** The leaf labelling is
an injection from `Fin ℓ` whose image is exactly the vertices with no outgoing edge. Binary
phylogenetic network validity is imposed separately by `IsNetwork`.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 ("leaf-labeled if the leaves are bijectively labeled"). -/
def LeafLabelled (m ℓ : ℕ) : Type :=
  {p : Digraph (Fin m) × Fin m × (Fin ℓ → Fin m) //
    Function.Injective p.2.2 ∧ ∀ v, outDegree p.1 v = 0 ↔ ∃ i, p.2.2 i = v}

/-- **Isomorphism of leaf-labelled networks.** A bijection of the vertices that carries one
graph to the other and fixes the root and every labelled leaf.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (leaf-labelled networks are counted up to such isomorphism). -/
def LeafLabelledIso {m ℓ : ℕ} (p q : LeafLabelled m ℓ) : Prop :=
  ∃ e : Fin m ≃ Fin m, e p.val.2.1 = q.val.2.1 ∧ (∀ i, e (p.val.2.2 i) = q.val.2.2 i) ∧
    ∀ u v, p.val.1.Adj u v ↔ q.val.1.Adj (e u) (e v)

/-- **$\tilde T_{k,\ell}$, the number of leaf-labelled tree-child networks.** The tree-child
networks with $k$ reticulation vertices and $\ell$ bijectively labelled leaves, counted up to
isomorphisms fixing the root and the labels. Such a network has $2\ell + 2k - 1$ vertices.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the notation $\tilde T_{k,\ell}$). -/
noncomputable def leafLabelledTreeChildCount (k ℓ : ℕ) : ℕ :=
  Nat.card (Quot fun p q : {x : LeafLabelled (2 * ℓ + 2 * k - 1) ℓ //
    IsTreeChild x.val.1 x.val.2.1 ∧ reticulationCount x.val.1 = k} =>
      LeafLabelledIso p.val q.val)

/-- **$\tilde N_{k,\ell}$, the number of leaf-labelled normal networks.** The normal networks
with $k$ reticulation vertices and $\ell$ bijectively labelled leaves, counted up to
isomorphisms fixing the root and the labels.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the notation $\tilde N_{k,\ell}$). -/
noncomputable def leafLabelledNormalCount (k ℓ : ℕ) : ℕ :=
  Nat.card (Quot fun p q : {x : LeafLabelled (2 * ℓ + 2 * k - 1) ℓ //
    IsNormal x.val.1 x.val.2.1 ∧ reticulationCount x.val.1 = k} =>
      LeafLabelledIso p.val q.val)

/-- **The number of distinct leaf relabellings up to isomorphism.** For a rooted graph on `Fin m`
with leaves labelled by `Fin ℓ`, this counts the isomorphism classes obtained by permuting the
leaf labels. It is the cardinality $|P(N)|$, not the set of relabellings itself.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Appendix (the set $P(N)$ of leaf-labelled networks generated from $N$). -/
noncomputable def relabellings {m ℓ : ℕ} (p : LeafLabelled m ℓ) : ℕ :=
  Nat.card (Quot fun π σ : Equiv.Perm (Fin ℓ) =>
    LeafLabelledIso ⟨(p.val.1, p.val.2.1, p.val.2.2 ∘ π), p.2.1.comp π.injective,
        by simpa using fun v => (p.2.2 v).trans ⟨fun ⟨i, hi⟩ => ⟨π.symm i, by simpa using hi⟩,
          fun ⟨i, hi⟩ => ⟨π i, hi⟩⟩⟩
      ⟨(p.val.1, p.val.2.1, p.val.2.2 ∘ σ), p.2.1.comp σ.injective,
        by simpa using fun v => (p.2.2 v).trans ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩,
          fun ⟨i, hi⟩ => ⟨σ i, hi⟩⟩⟩)

/-- **The number of label permutations preserving the isomorphism class.** This counts the
permutations of `Fin ℓ` for which relabelling yields an isomorphic rooted leaf-labelled graph.
It is the cardinality $|F(\tilde N)|$, not the set of permutations itself.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Appendix (the set $F(\tilde N)$ of permutations leaving the network unchanged). -/
noncomputable def labelSymmetries {m ℓ : ℕ} (p : LeafLabelled m ℓ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin ℓ) //
    ∃ e : Fin m ≃ Fin m, e p.val.2.1 = p.val.2.1 ∧ (∀ i, e (p.val.2.2 (π i)) = p.val.2.2 i) ∧
      ∀ u v, p.val.1.Adj u v ↔ p.val.1.Adj (e u) (e v)}

end Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

/-! # Leaf labelings of binary phylogenetic networks

The appendix labeling formula of Fuchs, Gittenberger and Mansouri concerns general
networks. Its counterexample below is not tree-child: two reticulations directly precede
a third. It does not contradict their enumeration theorems for tree-child or normal networks.
-/

@[expose] public section

namespace PhylogeneticNetwork

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (inDegree IsNetwork)
open Digraph.SecondNeighborhood (outDegree)

/-- For a finite simple digraph, the pair of numbers of parents and children of a vertex, in
that order: its in-degree and out-degree.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 258,
https://ajc.maths.uq.edu.au/v81.p257. -/
noncomputable abbrev degrees {V : Type*} [Finite V] (G : Digraph V) (v : V) : ℕ × ℕ :=
  (inDegree G v, outDegree G v)

/-! A finite simple digraph is a binary network at `r` if it satisfies `IsNetwork`: it is
acyclic, every vertex is reachable from `r`, `r` has degrees `(0,2)`, and each other vertex
has degrees `(1,0)`, `(1,2)` or `(2,1)` (leaf, tree vertex or reticulation).

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 258,
https://ajc.maths.uq.edu.au/v81.p257. -/

private theorem inDegree_eq {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    inDegree G v = (G.parentsOf v).card := by
  rw [inDegree, Nat.card_eq_fintype_card, Fintype.card_subtype, Digraph.parentsOf]

private theorem outDegree_eq {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    outDegree G v = (Finset.univ.filter (fun w => G.Adj v w)).card := by
  change Nat.card {w : V // G.Adj v w} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- For a finite simple digraph with decidable adjacency and a designated root `r`, a
candidate site is the root singleton, or one or two tree vertices (degrees `(1,2)`) such
that every edge entering their combined descendant set ends at one of those vertices.
Descendants include the vertices themselves. Repeating a vertex encodes a singleton. This
is the necessary entrance condition only: neither symmetry nor independence is imposed.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 281,
https://ajc.maths.uq.edu.au/v81.p257, definitions before Theorem A.1. -/
def EntranceSite {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (s : Finset V) : Prop :=
  s = {r} ∨ ∃ u v, degrees G u = (1, 2) ∧ degrees G v = (1, 2) ∧ s = {u, v} ∧
    ∀ a b, G.Adj a b → (Relation.ReflTransGen G.Adj u b ∨ Relation.ReflTransGen G.Adj v b) →
      (Relation.ReflTransGen G.Adj u a ∨ Relation.ReflTransGen G.Adj v a) ∨ b = u ∨ b = v

/-- The ordered child lists on the fifteen vertices of the counterexample: `0` branches
into `1,2`, each branches into two tree vertices, and the latter each have a pendant leaf
and one child leading to the common reticulation `9` and leaf `14`. The full incidence
list is given below; the child order is not part of the digraph.

Sources: construction here for Appendix A of Fuchs, Gittenberger and Mansouri,
Australas. J. Combin. 81 (2021), https://ajc.maths.uq.edu.au/v81.p257. -/
def fiveLeafChildren : Fin 15 → List (Fin 15) :=
  ![[1, 2], [3, 4], [5, 6], [7, 10], [7, 11], [8, 12], [8, 13], [9], [9], [14],
    [], [], [], [], []]

/-- The simple digraph on `0,…,14` in which `0` has children `1,2`, these have children
`3,4` and `5,6`, respectively, and `3,…,6` each have their own leaf `10,…,13`.
The second edges out of `3,4` meet at `7`, those out of `5,6` meet at `8`, and the paths
from `7` and `8` meet at `9`, whose child is leaf `14`.

Sources: constructed here to test Theorem A.1 of Fuchs, Gittenberger and Mansouri,
Australas. J. Combin. 81 (2021), p. 281, https://ajc.maths.uq.edu.au/v81.p257. -/
def fiveLeafNetwork : Digraph (Fin 15) := Digraph.mk' fun u v => (fiveLeafChildren u).contains v

/-- Adjacency of the displayed fifteen-vertex network is decidable by membership in its
explicit child list.

Sources: construction here for Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81
(2021), Appendix A, https://ajc.maths.uq.edu.au/v81.p257. -/
instance fiveLeafAdjDecidable : DecidableRel fiveLeafNetwork.Adj :=
  inferInstanceAs (DecidableRel (Digraph.mk' _).Adj)

/-- In the fifteen-vertex network `fiveLeafNetwork`, leaf position `i = 0,…,4` names
vertex `10+i`. A bijection of these five positions with five labels is a leaf labeling.

Sources: construction here for Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81
(2021), p. 281, Theorem A.1, https://ajc.maths.uq.edu.au/v81.p257. -/
def fiveLeaves (i : Fin 5) : Fin 15 := ⟨10 + i.val, by omega⟩

private def descendants : Fin 15 → List (Fin 15) :=
  ![[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14], [1,3,4,7,9,10,11,14], [2,5,6,8,9,12,13,14],
    [3,7,9,10,14], [4,7,9,11,14], [5,8,9,12,14], [6,8,9,13,14], [7,9,14], [8,9,14],
    [9,14], [10], [11], [12], [13], [14]]

private theorem edge_increases :
    ∀ u v : Fin 15, fiveLeafNetwork.Adj u v → u.val < v.val := by decide

private theorem reach_of_mem (u v : Fin 15) (h : v ∈ descendants u) :
    Relation.ReflTransGen fiveLeafNetwork.Adj u v := by
  have step : ∀ a b : Fin 15, b ∈ descendants a → a = b ∨
      ∃ c, fiveLeafNetwork.Adj a c ∧ b ∈ descendants c := by decide
  rcases step u v h with rfl | ⟨c, hc, hc'⟩
  · exact .refl
  · exact (Relation.ReflTransGen.single hc).trans (reach_of_mem c v hc')
termination_by 15 - u.val
decreasing_by have := edge_increases u c hc; have := c.isLt; omega

private theorem mem_of_reach {u v : Fin 15} (h : Relation.ReflTransGen fiveLeafNetwork.Adj u v) :
    v ∈ descendants u := by
  have closed : ∀ a b c : Fin 15, b ∈ descendants a → fiveLeafNetwork.Adj b c →
      c ∈ descendants a := by decide
  induction h with
  | refl => exact (by decide : ∀ a : Fin 15, a ∈ descendants a) _
  | tail _ e ih => exact closed _ _ _ ih e

private theorem example_binary : IsNetwork fiveLeafNetwork 0 := by
  refine ⟨?_, fun v => reach_of_mem 0 v ((by decide : ∀ w : Fin 15, w ∈ descendants 0) v),
    by rw [inDegree_eq]; decide, by rw [outDegree_eq]; decide,
    by simp only [inDegree_eq, outDegree_eq]; decide⟩
  intro v cycle
  have inc {x y : Fin 15} (h : Relation.TransGen fiveLeafNetwork.Adj x y) : x.val < y.val := by
    induction h with
    | single e => exact edge_increases _ _ e
    | tail _ e ih => exact ih.trans (edge_increases _ _ e)
  exact Nat.lt_irrefl _ (inc cycle)

private def closedAt (i j : Fin 15) : Bool :=
  decide (∀ a b, fiveLeafNetwork.Adj a b → (b ∈ descendants i ∨ b ∈ descendants j) →
    (a ∈ descendants i ∨ a ∈ descendants j) ∨ b = i ∨ b = j)

private theorem entrance_subset {s : Finset (Fin 15)} (h : EntranceSite fiveLeafNetwork 0 s) :
    s ∈ ({{0}, {1, 2}} : Finset (Finset (Fin 15))) := by
  rcases h with rfl | ⟨u, v, hu, hv, rfl, h⟩
  · simp
  have certificate : ∀ i j : Fin 15, degrees fiveLeafNetwork i = (1, 2) →
      degrees fiveLeafNetwork j = (1, 2) → closedAt i j = true →
      ({i,j} : Finset (Fin 15)) ∈ ({{0}, {1, 2}} : Finset (Finset (Fin 15))) := by
    simp only [degrees, inDegree_eq, outDegree_eq]
    decide
  apply certificate u v hu hv
  apply decide_eq_true
  intro a b hab hb
  exact (h a b hab (hb.imp (reach_of_mem u b) (reach_of_mem v b))).imp
    (fun ha => ha.imp mem_of_reach mem_of_reach) id

private def paired (p : Equiv.Perm (Fin 5)) : Prop :=
  ∀ i j : Fin 5, i.val / 2 = j.val / 2 → (p i).val / 2 = (p j).val / 2

private instance (p : Equiv.Perm (Fin 5)) : Decidable (paired p) :=
  inferInstanceAs (Decidable (∀ i j : Fin 5, i.val / 2 = j.val / 2 →
    (p i).val / 2 = (p j).val / 2))

private def grandparent (u w : Fin 15) : Prop :=
  ∃ v, fiveLeafNetwork.Adj u v ∧ fiveLeafNetwork.Adj v w

private instance (u w : Fin 15) : Decidable (grandparent u w) :=
  inferInstanceAs (Decidable (∃ v, fiveLeafNetwork.Adj u v ∧ fiveLeafNetwork.Adj v w))

private theorem shared_grandparent : ∀ i j : Fin 5, i.val / 2 = j.val / 2 ↔
    ∃ u, grandparent u (fiveLeaves i) ∧ grandparent u (fiveLeaves j) := by decide

private theorem paired_of_induced {p : Equiv.Perm (Fin 5)}
    (hp : p ∈ Equiv.Perm.inducedOn fiveLeafNetwork.Adj fiveLeaves) : paired p := by
  obtain ⟨g, hg, hi⟩ := hp
  intro i j h
  obtain ⟨u, ⟨a, hua, hai⟩, ⟨b, hub, hbj⟩⟩ := (shared_grandparent i j).1 h
  apply (shared_grandparent (p i) (p j)).2
  rw [← hi i, ← hi j]
  exact ⟨g u, ⟨g a, (hg _ _).2 hua, (hg _ _).2 hai⟩,
    ⟨g b, (hg _ _).2 hub, (hg _ _).2 hbj⟩⟩

private def swapSides : Equiv.Perm (Fin 15) :=
  Equiv.swap 1 2 * Equiv.swap 3 5 * Equiv.swap 4 6 * Equiv.swap 7 8 *
    Equiv.swap 10 12 * Equiv.swap 11 13

private def swapLeft : Equiv.Perm (Fin 15) := Equiv.swap 3 4 * Equiv.swap 10 11
private def swapRight : Equiv.Perm (Fin 15) := Equiv.swap 5 6 * Equiv.swap 12 13

private def lifts (s : Fin 8) : Equiv.Perm (Fin 15) :=
  (if s.val / 4 = 0 then 1 else swapSides) *
    (if s.val / 2 % 2 = 0 then 1 else swapLeft) * (if s.val % 2 = 0 then 1 else swapRight)

private theorem lift_preserves : ∀ s a b,
    fiveLeafNetwork.Adj (lifts s a) (lifts s b) ↔ fiveLeafNetwork.Adj a b := by decide

local instance : Fintype (Equiv.Perm (Fin 5)) := fintypePerm

set_option maxRecDepth 4096 in
private theorem induced_iff (p : Equiv.Perm (Fin 5)) :
    p ∈ Equiv.Perm.inducedOn fiveLeafNetwork.Adj fiveLeaves ↔ paired p := by
  refine ⟨paired_of_induced, fun h => ?_⟩
  have exhaust : ∀ q : Equiv.Perm (Fin 5), paired q →
      ∃ s : Fin 8, ∀ i, lifts s (fiveLeaves i) = fiveLeaves (q i) := by decide
  obtain ⟨s, hs⟩ := exhaust p h
  exact ⟨lifts s, lift_preserves s, hs⟩

set_option maxRecDepth 4096 in
private theorem card_induced :
    Nat.card (Equiv.Perm.inducedOn fiveLeafNetwork.Adj fiveLeaves) = 8 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight induced_iff), Nat.card_eq_fintype_card]
  decide

/-- **Five leaves, three reticulations, and fifteen distinct leaf labelings.** The specified
simple digraph is binary at vertex `0`, has three vertices of indegree two, and `fiveLeaves`
identifies precisely its five leaves without repetition. Up to directed graph isomorphism,
its labelings are the cosets of the group induced on those positions; there are fifteen.
For every collection of sites satisfying the appendix's necessary entrance condition, its
size `f` is at most two and `5! / 2^f ≥ 30` in the rationals. This includes the collection of
all independent sites, regardless of the subsequent symmetry test. Thus the count is not
`5! / 2^f` for that collection. This is a general network, not a tree-child network.

Sources: counterexample derived here to Fuchs, Gittenberger and Mansouri, Australas.
J. Combin. 81 (2021), pp. 280–281, Theorem A.1, https://ajc.maths.uq.edu.au/v81.p257. -/
theorem fiveLeaf_labelling_counterexample :
    IsNetwork fiveLeafNetwork 0 ∧
    (Finset.univ.filter (fun v => (degrees fiveLeafNetwork v).1 = 2)).card = 3 ∧
    Function.Injective fiveLeaves ∧
    (∀ v, (∃ i, fiveLeaves i = v) ↔ degrees fiveLeafNetwork v = (1, 0)) ∧
    Nat.card ((Equiv.Perm (Fin 5)) ⧸ Equiv.Perm.inducedOn fiveLeafNetwork.Adj fiveLeaves) = 15 ∧
    ∀ sites : Finset (Finset (Fin 15)), (∀ s ∈ sites, EntranceSite fiveLeafNetwork 0 s) →
      sites.card ≤ 2 ∧ (30 : ℚ) ≤ (Nat.factorial 5 : ℚ) / 2 ^ sites.card := by
  refine ⟨example_binary, ?_, ?_, by simp only [degrees, inDegree_eq, outDegree_eq]; decide, ?_, ?_⟩
  · rw [Finset.filter_congr (q := fun v => (fiveLeafNetwork.parentsOf v).card = 2)
      fun v _ => by simp only [inDegree_eq]]
    decide
  · intro i j h
    exact Fin.ext (by simpa [fiveLeaves] using congrArg Fin.val h)
  · have h := Equiv.Perm.card_labellings_mul_card_inducedOn fiveLeafNetwork.Adj fiveLeaves
    rw [card_induced] at h
    norm_num [Nat.factorial] at h
    omega
  · intro sites hs
    have h := Finset.card_le_card (fun s h => entrance_subset (hs s h))
    have bound : sites.card ≤ 2 := h.trans_eq (by decide)
    refine ⟨bound, ?_⟩
    generalize hcard : sites.card = f at *
    interval_cases f <;> norm_num [Nat.factorial]

end PhylogeneticNetwork
