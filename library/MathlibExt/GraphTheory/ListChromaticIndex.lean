/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.Hall.Finite
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
public import MathlibExt.Combinatorics.SimpleGraph.ListColoring

/-!
# List chromatic index of a loopless multigraph

For an edge-indexed multigraph with finitely many edges, the line graph is
`Nat.card E`-list-colorable. Hence a least such number exists; it is the list chromatic
index, and it is zero when the edge type is empty.

The main result is `MathlibExt.GraphTheory.ListChromaticIndexWanted.exists_listChromaticIndex`.
For any nonempty set of edges, even one of its lists contains at least as many colors as
there are edges in the set. Hall's marriage theorem therefore gives distinct colors for
all edges, and `Nat.find` gives leastness.

The finite-edge bound and the empty-edge value are proved here.

Sources:
- Fred Galvin, *The List Chromatic Index of a Bipartite Multigraph*,
  [abstract, p. 153](https://www.sciencedirect.com/science/article/pii/S0095895685710118),
  defines the list chromatic index for multigraphs using a prescribed list at each edge.
- Reinhard Diestel, *Graph Theory*, 6th ed.,
  [§5.4, p. 134](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=12),
  defines the list index via the line graph for simple graphs.
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, "List edge and list total colourings
  of multigraphs", Journal of Combinatorial Theory, Series B 71(2):184–204 (1997), Section 1,
  p. 185.
- J. McDonald, "On Galvin orientations of line graphs and list-edge-colouring",
  arXiv:1508.01820v1 (2015), Section 1, p. 1.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ListChromaticIndexWanted

/-- **List chromatic index of a loopless multigraph.** For an edge-indexed multigraph with
finitely many edges, the list chromatic index is the least natural number `k` for which its
line graph is `k`-list-colorable. Such a number exists: lists of at least `Nat.card E` colours
suffice. The index is zero when the edge type is empty.

`IsChoiceNumber` specifies this leastness using `IsListColorable`: every assignment of finite
lists of at least `k` colours admits a proper colouring from those lists. Vertices of the line
graph are edge identities, so distinct edges sharing an endpoint, including parallel edges,
receive distinct colours. Looplessness is part of `EdgeIndexedMultigraph`; the vertex type
need not be finite.

Existence, the finite-edge bound and the empty-edge value are proved here.

Sources:
- Fred Galvin, *The List Chromatic Index of a Bipartite Multigraph*,
  [abstract, p. 153](https://www.sciencedirect.com/science/article/pii/S0095895685710118),
  defines the list chromatic index for multigraphs using a prescribed list at each edge.
- Reinhard Diestel, *Graph Theory*, 6th ed.,
  [§5.4, p. 134](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=12),
  defines the list index via the line graph for simple graphs.
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, "List edge and list total colourings
  of multigraphs", Journal of Combinatorial Theory, Series B 71(2):184–204 (1997), Section 1,
  p. 185.
- J. McDonald, "On Galvin orientations of line graphs and list-edge-colouring",
  arXiv:1508.01820v1 (2015), Section 1, p. 1. -/
public theorem exists_listChromaticIndex {V E : Type*} [Finite E]
    (M : SimpleGraph.EdgeIndexedMultigraph V E) :
    M.lineGraph.IsListColorable (Nat.card E) ∧
      ∃ k : ℕ, M.lineGraph.IsChoiceNumber k ∧ (IsEmpty E → k = 0) := by
  classical
  have hfin : Fintype E := Fintype.ofFinite E
  have hcolor : M.lineGraph.IsListColorable (Nat.card E) := by
    intro C _ lists hlists
    have hall : ∀ s : Finset E, s.card ≤ (s.biUnion lists).card := by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · exact Nat.zero_le _
      calc
        s.card ≤ Nat.card E := by rw [Nat.card_eq_fintype_card]; exact s.card_le_univ
        _ ≤ (lists e).card := hlists e
        _ ≤ (s.biUnion lists).card := Finset.card_le_card (Finset.subset_biUnion_of_mem lists he)
    obtain ⟨c, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' lists).mp hall
    exact ⟨SimpleGraph.Coloring.mk c (fun h => hinj.ne h.ne), hmem⟩
  have hex : ∃ n, M.lineGraph.IsListColorable n := ⟨Nat.card E, hcolor⟩
  refine ⟨hcolor, Nat.find hex, ?_, ?_⟩
  · constructor
    · exact Nat.find_spec hex
    · intro r hr
      exact Nat.find_min hex hr
  · intro hEmpty
    exact Nat.le_zero.mp ((Nat.find_min' hex hcolor).trans_eq Nat.card_of_isEmpty)

end MathlibExt.GraphTheory.ListChromaticIndexWanted

namespace SimpleGraph.EdgeIndexedMultigraph

open MathlibExt.GraphTheory.ListChromaticIndexWanted (exists_listChromaticIndex)

/-- **List chromatic index of a loopless multigraph.** For a loopless multigraph $M$ with finite
edge set $E$, its list chromatic index is the least natural number $k$ such that every assignment
of finite lists of at least $k$ colors to the edges admits a proper coloring from those lists.
Distinct edges sharing an endpoint, including parallel edges, must receive different colors. The
value is zero when $E$ is empty.

Sources:
- R. Diestel, *Graph Theory*, 6th ed., chapter 5 preview,
  [§5.4, p. 134](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=12),
  defines the list chromatic index via the line graph for simple graphs. The natural-valued index
  for loopless multigraphs, including its value on the empty edge set, is defined here.
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, *List Edge and List Total Colourings
  of Multigraphs*, J. Combin. Theory Ser. B 71 (1997), §1, p. 185. -/
noncomputable def listChromaticIndex {V E : Type*} [Finite E] (M : EdgeIndexedMultigraph V E) : ℕ :=
  (exists_listChromaticIndex M).2.choose

end SimpleGraph.EdgeIndexedMultigraph
