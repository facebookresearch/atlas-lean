/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented.BreadthFirstSearch
public import CSLibExt.Algorithms.Lean.Graph.Represented.DepthFirstSearch
public import CSLibExt.Algorithms.Lean.Graph.Represented.Graph
import Mathlib.Tactic

/-!
# Finset and function graphs for the represented searches

This module instantiates the abstract depth-first and breadth-first searches
with an adjacency function whose neighbourhoods are `Finset`s. It implements
the two breadth-first operations that the abstract interface takes as fields,
proves their four specification fields for arbitrary inputs, and packages the
resulting contexts and correctness statements.

The adjacency function does not enumerate its stored keys, so finiteness of
the stored keys remains a hypothesis. Choice on an unordered nonempty
`Finset` is classical, and the packaged contexts and runs are therefore
noncomputable. This module proves no running-time or complexity bound.

## References

* [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`, locale `BFS`,
  including the `expand_tree` and `next_frontier` assumptions, and `BFS_correct_1`,
  `BFS_correct_2` and `BFS_correct_3`; theory `DFS`, `DFS_correct_1` and
  `DFS_correct_2`)][abdulaziz2025graphtraversalafp], for the abstract specifications and
  searches this module instantiates, through `Basic`, `DepthFirstSearch` and
  `BreadthFirstSearch`.

Nothing here adapts a `Finset` or function implementation from that entry. The binary set
operations, `finsetNextFrontier`, `finsetExpandTree`, their specification proofs, and the
packaged contexts are derived here. The correctness theorems are instantiations of the abstract
results, not source theorems about `Finset`s and not new algorithms.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph

section ConcreteGraphFacts

variable {V : Type*} [DecidableEq V] [Inhabited V]
variable {G : V → Option (Finset V)} {u v : V}

/-- An abstract edge is membership in the stored neighbourhood, with a
missing key read as the empty neighbourhood. -/
theorem finsetPairGraph_mem_digraphAbs_getD :
    (u, v) ∈ (finsetPairGraph V).digraphAbs G ↔ v ∈ (G u).getD ∅ := by
  rw [finsetPairGraph_mem_digraphAbs]
  cases h : G u with
  | none => simp
  | some s => simp

/-- The abstract neighbourhood of a vertex is its stored `Finset`, or the
empty set when the function stores nothing there. -/
theorem finsetPairGraph_neighbourhood (u : V) :
    neighbourhood ((finsetPairGraph V).digraphAbs G) u =
      ↑((G u).getD ∅) := by
  ext v
  simp [neighbourhood, finsetPairGraph_mem_digraphAbs_getD]

/-- Concrete neighbourhoods are always finite. -/
theorem finsetPairGraph_neighbourhood_finite (u : V) :
    (neighbourhood ((finsetPairGraph V).digraphAbs G) u).Finite := by
  rw [finsetPairGraph_neighbourhood]
  exact ((G u).getD ∅).finite_toSet

/-- Vertices in concrete terms: a vertex has an outgoing stored edge or is
named by somebody else's stored neighbourhood. -/
theorem finsetPairGraph_mem_dVs_iff :
    u ∈ dVs ((finsetPairGraph V).digraphAbs G) ↔
      ∃ w, w ∈ (G u).getD ∅ ∨ u ∈ (G w).getD ∅ := by
  simp only [dVs, Set.mem_ofPred_eq, finsetPairGraph_mem_digraphAbs_getD]

/-- The graph-finiteness hypothesis that remains is exactly finiteness of the
stored keys.  Neighbourhood finiteness comes for free from `Finset`, but a
function can still store a neighbourhood at every vertex. -/
theorem finsetPairGraph_finiteGraph_iff :
    (finsetPairGraph V).finiteGraph G ↔ {u | G u ≠ none}.Finite :=
  Iff.rfl

end ConcreteGraphFacts

section ConcreteSet2

/-- The `Set2` operations on `Finset`s, for the same basic set ADT the graph
uses.  This is a separate value because the graph ADT doesn't include it:
`finsetPairGraph` adds choice to `finsetSetData`, and a search context adds
this beside the graph.  Unlike choice, these operations are computable and
need no `Inhabited V`. -/
def finsetSet2Ops (V : Type*) [DecidableEq V] :
    Set2Ops V (Finset V) (finsetSetData V) where
  union s t := s ∪ t
  inter s t := s ∩ t
  diff s t := s \ t
  set_union := by intro s t _ _; simp [finsetSetData]
  set_inter := by intro s t _ _; simp [finsetSetData]
  set_diff := by intro s t _ _; simp [finsetSetData]
  invar_union := fun _ _ => trivial
  invar_inter := fun _ _ => trivial
  invar_diff := fun _ _ => trivial

/-- The standalone concrete `Set2` bundle, for a caller who wants it
rather than operations beside a graph.  The search contexts below use
`finsetSet2Ops` directly. -/
def finsetSet2Data (V : Type*) [DecidableEq V] : Set2Data V (Finset V) where
  toSetData := finsetSetData V
  ops := finsetSet2Ops V

end ConcreteSet2

section ConcreteBFSOperations

variable {V : Type*} [DecidableEq V]

/-- The concrete next frontier: every stored neighbour of the current
frontier, minus everything already discovered. -/
def finsetNextFrontier (G : V → Option (Finset V))
    (frontier vis : Finset V) : Finset V :=
  (frontier.biUnion fun u => (G u).getD ∅) \ vis

/-- The concrete tree expansion.  A frontier key gets its old neighbourhood
union its undiscovered neighbours in `G`; every other key keeps its old value
exactly, including `none`.  A frontier key can therefore become `some ∅`
when it had no old neighbours and discovers nothing new, which changes the
representation but not the abstract graph. -/
def finsetExpandTree (G tree : V → Option (Finset V))
    (frontier vis : Finset V) : V → Option (Finset V) :=
  fun u =>
    if u ∈ frontier then
      some ((tree u).getD ∅ ∪ ((G u).getD ∅ \ vis))
    else
      tree u

variable {G tree : V → Option (Finset V)} {frontier vis : Finset V} {u v : V}

/-- Membership in the concrete next frontier, without any abstraction layer. -/
theorem mem_finsetNextFrontier :
    v ∈ finsetNextFrontier G frontier vis ↔
      (∃ u ∈ frontier, v ∈ (G u).getD ∅) ∧ v ∉ vis := by
  simp [finsetNextFrontier]

/-- Expanding at a frontier key, spelled out at the representation level. -/
theorem finsetExpandTree_apply_of_mem (h : u ∈ frontier) :
    finsetExpandTree G tree frontier vis u =
      some ((tree u).getD ∅ ∪ ((G u).getD ∅ \ vis)) := by
  simp [finsetExpandTree, h]

/-- Expanding doesn't touch a key outside the frontier. -/
theorem finsetExpandTree_apply_of_not_mem (h : u ∉ frontier) :
    finsetExpandTree G tree frontier vis u = tree u := by
  simp [finsetExpandTree, h]

/-- Expansion also preserves finitely many stored keys.  The BFS
specification doesn't ask for this, but it's worth recording because the
pointwise definition can write `some ∅` at a frontier key that had no old
neighbours and discovers nothing: only the finite frontier can gain keys
that way. -/
theorem finsetExpandTree_finite_keys
    (htree : {u | tree u ≠ none}.Finite) :
    {u | finsetExpandTree G tree frontier vis u ≠ none}.Finite := by
  apply Set.Finite.subset (htree.union frontier.finite_toSet)
  intro u hu
  by_cases h : u ∈ frontier
  · exact Or.inr h
  · refine Or.inl ?_
    simpa [finsetExpandTree_apply_of_not_mem (G := G) (tree := tree)
      (vis := vis) h] using hu

end ConcreteBFSOperations

section ConcreteBFSSpecifications

variable {V : Type*} [DecidableEq V] [Inhabited V]
variable {G tree : V → Option (Finset V)} {frontier vis : Finset V}

/-- The first BFS specification field.  It's unconditional here: there are no
malformed functions or `Finset`s for the invariant to rule out. -/
theorem finsetExpandTree_invar :
    (finsetPairGraph V).graphInv (finsetExpandTree G tree frontier vis) :=
  finsetPairGraph_graphInv

/-- The second BFS specification field: expanding adds exactly the frontier
edges to undiscovered neighbours, and it keeps every old tree edge.  The
proof is pointwise, split on whether the edge's source is in the frontier.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`, locale `BFS`,
the `expand_tree` assumptions)][abdulaziz2025graphtraversalafp]; the `Finset` implementation and
its proof are derived here. -/
theorem finsetExpandTree_abs :
    (finsetPairGraph V).digraphAbs (finsetExpandTree G tree frontier vis) =
      (finsetPairGraph V).digraphAbs tree ∪
        {e | e.1 ∈ (finsetPairGraph V).vset.tSet frontier ∧
          e.2 ∈ neighbourhood ((finsetPairGraph V).digraphAbs G) e.1 \
            (finsetPairGraph V).vset.tSet vis} := by
  ext ⟨u, v⟩
  by_cases hu : u ∈ frontier <;>
    simp [finsetExpandTree, hu, neighbourhood,
      finsetPairGraph_mem_digraphAbs_getD, finsetPairGraph_tSet]

/-- The third BFS specification field, again unconditional. -/
theorem finsetNextFrontier_invar :
    (finsetPairGraph V).vset.invar (finsetNextFrontier G frontier vis) :=
  trivial

/-- The fourth BFS specification field: the next frontier abstracts to the
union of the frontier's abstract neighbourhoods, minus the discovered set.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`, locale `BFS`,
the `next_frontier` assumptions)][abdulaziz2025graphtraversalafp]; the `Finset` implementation
and its proof are derived here. -/
theorem finsetNextFrontier_abs :
    (finsetPairGraph V).vset.tSet (finsetNextFrontier G frontier vis) =
      (⋃ u ∈ (finsetPairGraph V).vset.tSet frontier,
        neighbourhood ((finsetPairGraph V).digraphAbs G) u) \
          (finsetPairGraph V).vset.tSet vis := by
  ext v
  simp [finsetNextFrontier, finsetPairGraph_tSet, finsetPairGraph_neighbourhood]

end ConcreteBFSSpecifications

section ConcreteContexts

variable {V : Type*} [DecidableEq V] [Inhabited V]

/-- A concrete DFS context.  Only two hypotheses survive from the abstract
structure: the adjacency function stores finitely many keys, and the source
is a vertex of the abstract graph.  Neither follows from the types — a
function can store a neighbourhood everywhere, and the source need not be
incident with any stored edge.  The graph invariant and neighbourhood finiteness are
discharged by the concrete instance, and the target needs no hypothesis.
The data fields name the graph and the `Set2` operations separately; the
hypothesis fields follow them. -/
noncomputable def finsetDFSContext (G : V → Option (Finset V)) (s t : V)
    (hfin : {u | G u ≠ none}.Finite)
    (hs : s ∈ dVs ((finsetPairGraph V).digraphAbs G)) :
    DFSContext V (V → Option (Finset V)) (Finset V) where
  P := finsetPairGraph V
  set2 := finsetSet2Ops V
  G := G
  s := s
  t := t
  graphInv := finsetPairGraph_graphInv
  finiteGraph := finsetPairGraph_finiteGraph_iff.2 hfin
  finiteVSets := finsetPairGraph_finiteVSets
  s_mem := hs

/-- A concrete BFS context, with `finsetExpandTree` and `finsetNextFrontier`
as the two operations the abstract interface takes as fields.  The surviving
hypotheses are exactly the ones the types can't supply: finitely many stored
keys, and sources among the vertices.  Empty sources satisfy the second
one, so they're part of this API rather than a special case.  All four
operation specifications, the graph invariant, finite vertex sets, and the
source invariant are discharged here; the abstract context derives finite
neighbourhoods from the graph invariant and finite vertex sets. -/
noncomputable def finsetBFSContext (G : V → Option (Finset V))
    (srcs : Finset V) (hfin : {u | G u ≠ none}.Finite)
    (hsrcs : ↑srcs ⊆ dVs ((finsetPairGraph V).digraphAbs G)) :
    BFSContext V (V → Option (Finset V)) (Finset V) where
  P := finsetPairGraph V
  set2 := finsetSet2Ops V
  G := G
  srcs := srcs
  expand_tree := finsetExpandTree G
  next_frontier := finsetNextFrontier G
  expand_tree_invar := fun _ _ _ _ => finsetExpandTree_invar
  expand_tree_abs := fun _ _ _ _ => finsetExpandTree_abs
  next_frontier_invar := fun _ _ _ => finsetNextFrontier_invar
  next_frontier_abs := fun _ _ _ => finsetNextFrontier_abs
  graph_inv := finsetPairGraph_graphInv
  finite_graph := finsetPairGraph_finiteGraph_iff.2 hfin
  finite_vsets := finsetPairGraph_finiteVSets
  srcs_subset := hsrcs
  srcs_invar := trivial

/-- Depth-first search on a concrete adjacency function, from the initial
state.  This is a name for the abstract run in `finsetDFSContext`, not a new
algorithm. -/
noncomputable def finsetDFSRun (G : V → Option (Finset V)) (s t : V)
    (hfin : {u | G u ≠ none}.Finite)
    (hs : s ∈ dVs ((finsetPairGraph V).digraphAbs G)) :
    DFSState V (Finset V) :=
  (finsetDFSContext G s t hfin hs).dfs
    (finsetDFSContext G s t hfin hs).initialState

/-- Breadth-first search on a concrete adjacency function, from the initial
state.  As with `finsetDFSRun`, this names the abstract run rather than
defining another algorithm.  It takes the context hypotheses as
arguments: finitely many stored keys and
`↑srcs ⊆ dVs ((finsetPairGraph V).digraphAbs G)`.  The source set may be
empty. -/
noncomputable def finsetBFSRun (G : V → Option (Finset V)) (srcs : Finset V)
    (hfin : {u | G u ≠ none}.Finite)
    (hsrcs : ↑srcs ⊆ dVs ((finsetPairGraph V).digraphAbs G)) :
    BFSState (V → Option (Finset V)) (Finset V) :=
  (finsetBFSContext G srcs hfin hsrcs).bfs
    (finsetBFSContext G srcs hfin hsrcs).initialState

end ConcreteContexts

section ConcreteCorrectness

variable {V : Type*} [DecidableEq V] [Inhabited V]
variable {G : V → Option (Finset V)}

/-- A `notReachable` answer from the concrete depth-first run rules out a
walk with distinct vertices from source to target in the adjacency
function's abstract graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_correct_1`)][abdulaziz2025graphtraversalafp]; the `Finset` instantiation is derived here. -/
theorem finsetDFSRun_correct_notReachable {s t : V}
    {hfin : {w | G w ≠ none}.Finite}
    {hs : s ∈ dVs ((finsetPairGraph V).digraphAbs G)}
    (hret : (finsetDFSRun G s t hfin hs).ret = .notReachable) :
    ¬ ∃ p, p.Nodup ∧
      VWalkBet ((finsetPairGraph V).digraphAbs G) s p t :=
  (finsetDFSContext G s t hfin hs).dfs_correct_notReachable hret

/-- On success, the reversed final stack is a walk from source to target.
Which walk it is can depend on `finsetSel`'s classical choice when a vertex
has several unseen neighbours.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_correct_2`)][abdulaziz2025graphtraversalafp]; the `Finset` instantiation is derived here. -/
theorem finsetDFSRun_correct_reachable {s t : V}
    {hfin : {w | G w ≠ none}.Finite}
    {hs : s ∈ dVs ((finsetPairGraph V).digraphAbs G)}
    (hret : (finsetDFSRun G s t hfin hs).ret = .reachable) :
    VWalkBet ((finsetPairGraph V).digraphAbs G) s
      (finsetDFSRun G s t hfin hs).stack.reverse t :=
  (finsetDFSContext G s t hfin hs).dfs_correct_reachable hret

/-- The concrete search succeeds exactly when a distinct walk exists.  This
is the abstract equivalence, and it determines the return value without
simulating classical choice.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`, `DFS_correct_1`
and `DFS_correct_2`)][abdulaziz2025graphtraversalafp]; the equivalence and the `Finset`
instantiation are derived here. -/
theorem finsetDFSRun_reachable_iff_exists_distinct_walk {s t : V}
    {hfin : {w | G w ≠ none}.Finite}
    {hs : s ∈ dVs ((finsetPairGraph V).digraphAbs G)} :
    (finsetDFSRun G s t hfin hs).ret = .reachable ↔
      ∃ p, p.Nodup ∧
        VWalkBet ((finsetPairGraph V).digraphAbs G) s p t :=
  (finsetDFSContext G s t hfin hs).dfs_reachable_iff_exists_distinct_walk

/-- The concrete BFS run terminates with an empty frontier, empty sources
included. -/
theorem finsetBFSRun_current_empty {srcs : Finset V}
    {hfin : {w | G w ≠ none}.Finite}
    {hsrcs : ↑srcs ⊆ dVs ((finsetPairGraph V).digraphAbs G)} :
    (finsetBFSRun G srcs hfin hsrcs).current = ∅ :=
  (finsetBFSContext G srcs hfin hsrcs).bfs_initialState_current_empty

/-- A vertex missing from the final visited `Finset` has no walk from any
source in the adjacency function's abstract graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_1`)][abdulaziz2025graphtraversalafp]; the `Finset` instantiation is derived here. -/
theorem finsetBFSRun_correct_unvisited {srcs : Finset V} {u t : V}
    {hfin : {w | G w ≠ none}.Finite}
    {hsrcs : ↑srcs ⊆ dVs ((finsetPairGraph V).digraphAbs G)}
    (hu : u ∈ srcs)
    (ht : t ∉ (finsetBFSRun G srcs hfin hsrcs).visited) :
    ¬ ∃ p, VWalkBet ((finsetPairGraph V).digraphAbs G) u p t :=
  (finsetBFSContext G srcs hfin hsrcs).bfs_correct_unvisited hu ht

/-- A visited non-source is at the same distance from the sources in the
final parents DAG as in the adjacency function's abstract graph. Distances
are the extended-natural `distanceSet` values, so this is a specification
statement, not a computed distance.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_2`)][abdulaziz2025graphtraversalafp]; the `Finset` instantiation is derived here. -/
theorem finsetBFSRun_correct_distance {srcs : Finset V} {t : V}
    {hfin : {w | G w ≠ none}.Finite}
    {hsrcs : ↑srcs ⊆ dVs ((finsetPairGraph V).digraphAbs G)}
    (ht : t ∈ (finsetBFSRun G srcs hfin hsrcs).visited)
    (htsrc : t ∉ srcs) :
    distanceSet ((finsetPairGraph V).digraphAbs G) ↑srcs t =
      distanceSet
        ((finsetPairGraph V).digraphAbs
          (finsetBFSRun G srcs hfin hsrcs).parents) ↑srcs t :=
  (finsetBFSContext G srcs hfin hsrcs).bfs_correct_distance ⟨ht, htsrc⟩

/-- Every walk in the final parents DAG from a source attains the abstract
graph's `distanceSet` distance of its endpoint.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_3`)][abdulaziz2025graphtraversalafp]; the `Finset` instantiation is derived here. -/
theorem finsetBFSRun_correct_shortest {srcs : Finset V} {u v : V} {p : List V}
    {hfin : {w | G w ≠ none}.Finite}
    {hsrcs : ↑srcs ⊆ dVs ((finsetPairGraph V).digraphAbs G)}
    (hu : u ∈ srcs)
    (hp : VWalkBet
      ((finsetPairGraph V).digraphAbs
        (finsetBFSRun G srcs hfin hsrcs).parents) u p v) :
    ((p.length - 1 : ℕ) : ℕ∞) =
      distanceSet ((finsetPairGraph V).digraphAbs G) ↑srcs v :=
  (finsetBFSContext G srcs hfin hsrcs).bfs_correct_shortest hu hp

end ConcreteCorrectness

end Cslib.Algorithms.Lean.RepresentedGraph
