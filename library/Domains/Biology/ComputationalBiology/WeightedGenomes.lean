/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedianDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Weighted genomes and wDCJs

Genomes with intergene sizes, after Fertin, Jean and Tannier: a weighted graph on the extremities
`Fin (2N)` of `N` genes (`WeightedGraph`), the weighted genomes among them (`IsWeightedGenome`),
one wDCJ between weighted genomes (`IsWDCJ`), the imbalance of a component of the breakpoint graph
(`imbalance`), and the encoding of a pair of weighted genomes as adjacency lists (`WDCJInput`,
`weightedGenome`, `firstGenome`, `secondGenome`, `WeightedGenomeList`). Genomes and double cut and
join (`IsGenome`, `IsDCJ`) are those of `MetaMathlibExt.Complexity.NPComplete.DCJMedian`.

The definitions keep the namespace
`WantedExt.Biology.ComputationalBiology.WeightedDCJDistanceWanted` of the module that first stated
them, which states the wDCJ distance results over them.

Sources: G. Fertin, G. Jean and E. Tannier, "Algorithms for computing the double cut and join
distance on both gene order and intergenic sizes", Algorithms Mol. Biol. 12 (2017), 16.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.WeightedDCJDistanceWanted

open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome IsDCJ)

variable {N : ℕ}

/-- A graph on the extremities `Fin (2N)` of `N` genes (gene `i` has tail `2i` and head `2i + 1`)
together with a natural number for each pair of extremities. A weighted genome
(`IsWeightedGenome`) is such a pair `(G, w)` in which `G` is a perfect matching and `w` gives the
intergene sizes of its adjacencies. -/
abbrev WeightedGraph (N : ℕ) := SimpleGraph (Fin (2 * N)) × (Sym2 (Fin (2 * N)) → ℕ)

/-- `(G, w)` is a weighted genome: `G` is a genome (`IsGenome`: each extremity lies in at most one
adjacency) in which every extremity lies in an adjacency, so a perfect matching of the `2N`
extremities, and `w` vanishes on every pair of extremities that is not an adjacency of `G`. The
value `w e` on an adjacency `e` is its intergene size. -/
def IsWeightedGenome (g : WeightedGraph N) : Prop :=
  IsGenome g.1 ∧ (∀ v, ∃ u, g.1.Adj v u) ∧ ∀ e ∉ g.1.edgeSet, g.2 e = 0

/-- One wDCJ transforms the weighted genome `g = (G, w)` into the weighted genome `h = (H, w')`:
`g` and `h` are weighted genomes, `G` becomes `H` by one double cut and join (`IsDCJ`), every
adjacency of both `G` and `H` has the same size under `w'` as under `w`, and the total size is
unchanged, `∑ e, w' e = ∑ e, w e`.

Between perfect matchings a double cut and join cuts two adjacencies `ab` and `cd` and joins
`ac` and `bd` (or `ad` and `bc`), and the adjacencies of both `G` and `H` are those it does not
cut. So this is the wDCJ of Fertin, Jean and Tannier: the intergenes it does not cut keep their
sizes, and the two new intergenes get any sizes in `ℕ` adding up to `w(ab) + w(cd)`. -/
def IsWDCJ (g h : WeightedGraph N) : Prop :=
  IsWeightedGenome g ∧ IsWeightedGenome h ∧ IsDCJ g.1 h.1 ∧
    (∀ e ∈ g.1.edgeSet, e ∈ h.1.edgeSet → h.2 e = g.2 e) ∧ ∑ e, h.2 e = ∑ e, g.2 e

open Classical in
/-- The imbalance `I(K) = w₁(K) - w₂(K)` of a component `K` of the breakpoint graph `G ⊔ H` of
`g = (G, w₁)` and `h = (H, w₂)`, an integer: `w₁(K)` and `w₂(K)` are the sums of `w₁ e` and of
`w₂ e` over the pairs `e` of extremities that both lie in `K`. For weighted genomes these are the
total intergene sizes of the adjacencies of `G` and of `H` in `K`. -/
noncomputable def imbalance (g h : WeightedGraph N) (K : (g.1 ⊔ h.1).ConnectedComponent) : ℤ :=
  ∑ e : Sym2 (Fin (2 * N)) with ∀ v ∈ e, (g.1 ⊔ h.1).connectedComponentMk v = K,
    ((g.2 e : ℤ) - h.2 e)

/-- An input of wDCJ-dist, two weighted genomes on the same genes: the genes in unary (`n`
entries `true`), then the weighted adjacency lists of `g₁` and of `g₂` over the extremities
`0, …, 2n - 1` (gene `i` has tail `2i` and head `2i + 1`), each entry `((u, v), w)` an adjacency
`uv` of intergene size `w`. Under the canonical bitstring encoding its natural numbers are
written in binary. -/
abbrev WDCJInput := List Bool × List ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ)

/-- The weighted graph that a weighted adjacency list `l` describes on the extremities
`Fin (2n)` of the input `x`: the graph of the listed adjacencies
(`Cslib.Complexity.Karp.edgeGraph`), and on each pair of extremities the sum of the sizes listed
for it, in either orientation. A pair listed once gets its listed size, and a pair not listed
gets `0`. -/
def weightedGenome (x : WDCJInput) (l : List ((ℕ × ℕ) × ℕ)) : WeightedGraph x.1.length :=
  (Cslib.Complexity.Karp.edgeGraph (2 * x.1.length) (l.map Prod.fst),
    fun e => ((l.filter fun a => s(a.1.1, a.1.2) = e.map Fin.val).map Prod.snd).sum)

/-- The first weighted graph `g₁` of an input: the one its first list describes. -/
def firstGenome (x : WDCJInput) : WeightedGraph x.1.length := weightedGenome x x.2.1

/-- The second weighted graph `g₂` of an input: the one its second list describes. -/
def secondGenome (x : WDCJInput) : WeightedGraph x.1.length := weightedGenome x x.2.2

/-- A weighted adjacency list describes a weighted genome on the extremities of `x`: no adjacency
is listed twice, in either orientation; both extremities of each listed adjacency are below `2n`
and distinct; and the weighted graph it describes is a weighted genome (`IsWeightedGenome`), so
every extremity lies in exactly one listed adjacency. -/
def WeightedGenomeList (x : WDCJInput) (l : List ((ℕ × ℕ) × ℕ)) : Prop :=
  (l.map Prod.fst).Nodup ∧
    (∀ a ∈ l, a.1.1 < 2 * x.1.length ∧ a.1.2 < 2 * x.1.length ∧ a.1.1 ≠ a.1.2 ∧
      (a.1.2, a.1.1) ∉ l.map Prod.fst) ∧
    IsWeightedGenome (weightedGenome x l)

end WantedExt.Biology.ComputationalBiology.WeightedDCJDistanceWanted
