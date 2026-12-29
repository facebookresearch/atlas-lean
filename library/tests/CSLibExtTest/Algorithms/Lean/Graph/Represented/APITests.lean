/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented
import Mathlib.Tactic

/-!
# Public API tests for represented graphs

This file imports the facade and applies the headline theorems the way a
client would.  Some examples check a statement at full generality, which
catches a name, binder, or hypothesis that drifted.  The more useful ones
feed a computed `Std` run into a correctness theorem and read a mathematical
fact back out: that no walk reaches the other component of the diamond, and
that the distance to its tail is three.

Nothing here computes a distance.  `distance` and `distanceSet` are infima
over walks, and the value below comes from a shortest-walk theorem applied to
a walk the search built.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph.APITests

/-! ## Abstract graphs and the graph interface -/

section Abstract

variable {V : Type*} {G : DGraph V} {u v w : V} {p : List V}

example :
    VWalk G p ↔ List.IsChain (fun a b => (a, b) ∈ G) p ∧ ∀ z ∈ p, z ∈ dVs G :=
  vwalk_iff_isChain

example : reachable G u v ↔ ∃ p, VWalkBet G u p v := reachable_iff_exists_vwalkBet

example (h : reachable G u v) : ∃ p, DistinctVWalkBet G u p v :=
  reachable_exists_distinct_vwalkBet h

example (h : VWalkBet G u p v) :
    ∃ q, DistinctVWalkBet G u q v ∧ q ⊆ p ∧ q.length ≤ p.length :=
  h.exists_distinct

example (h : DistinctVWalkBet G u p v) (hfin : (dVs G).Finite) :
    p.length ≤ (dVs G).ncard :=
  h.length_le_ncard_vertices hfin

example : (dVs G).Finite ↔ G.Finite := finite_vertices_iff

-- Reachability carries a vertex hypothesis, so a vertex outside the graph
-- doesn't reach itself.
example (h : u ∉ dVs G) : ¬ reachable G u u := fun hr => h hr.1

example (h : distance G u v ≠ ⊤) : ∃ p, shortestPath G u p v :=
  exists_shortestPath_of_ne_top h

example : distance G u w ≤ distance G u v + distance G v w := distance_triangle

end Abstract

section GraphInterface

variable {V AdjMap VSet : Type*} (P : PairGraphData V AdjMap VSet) {G : AdjMap} {u v : V}
variable (h : P.graphInv G)

example : v ∈ P.vset.tSet (P.neighb G u) ↔ (u, v) ∈ P.digraphAbs G :=
  P.are_connected_abs h

example : P.vset.tSet (P.neighb G u) = neighbourhood (P.digraphAbs G) u :=
  P.neighbourhood_abs h

example : P.digraphAbs (P.addEdge G u v) = insert (u, v) (P.digraphAbs G) :=
  P.digraph_abs_insert h

example : P.digraphAbs (P.deleteEdge G u v) = P.digraphAbs G \ {(u, v)} :=
  P.digraph_abs_delete h

example : P.graphInv (P.addEdge G u v) ∧ P.graphInv (P.deleteEdge G u v) :=
  ⟨P.graphInv_addEdge h, P.graphInv_deleteEdge h⟩

example (hfin : P.finiteGraph G) (hvs : P.finiteVSets) :
    (P.digraphAbs G).Finite ∧ (dVs (P.digraphAbs G)).Finite :=
  ⟨P.digraphAbs_finite h hfin hvs, P.finite_vertices h hfin hvs⟩

end GraphInterface

/-! ## The abstract searches -/

section DepthFirst

variable {V AdjMap VSet : Type*} [DecidableEq V] [DecidableEq VSet]
variable (C : DFSContext V AdjMap VSet)

example :
    (C.dfsRet1Conds (C.dfs C.initialState) ∧
        (C.dfs C.initialState).ret = .notReachable) ∨
      (C.dfsRet2Conds (C.dfs C.initialState) ∧
        (C.dfs C.initialState).ret = .reachable) :=
  C.dfs_initialState_terminates

example (hret : (C.dfs C.initialState).ret = .notReachable) :
    ¬ ∃ p, p.Nodup ∧ VWalkBet (C.P.digraphAbs C.G) C.s p C.t :=
  C.dfs_correct_notReachable hret

example (hret : (C.dfs C.initialState).ret = .reachable) :
    VWalkBet (C.P.digraphAbs C.G) C.s (C.dfs C.initialState).stack.reverse C.t :=
  C.dfs_correct_reachable hret

example :
    (C.dfs C.initialState).ret = .reachable ↔
      ∃ p, p.Nodup ∧ VWalkBet (C.P.digraphAbs C.G) C.s p C.t :=
  C.dfs_reachable_iff_exists_distinct_walk

-- All five invariants, at the initial state.
example :
    C.invarWellFormed C.initialState ∧ C.invarStackWalk C.initialState ∧
      C.invarSeenStack C.initialState ∧
      C.invarVisitedThroughSeen C.initialState ∧
      C.invarSInStack C.initialState :=
  C.initialState_props

end DepthFirst

section BreadthFirst

variable {V AdjMap VSet : Type*} [DecidableEq VSet] (C : BFSContext V AdjMap VSet)
variable {u v t : V} {p : List V} {k : ℕ}

example : (C.bfs C.initialState).current = C.P.vset.empty :=
  C.bfs_initialState_current_empty

-- The level characterization of an iterate, in full.  The destination
-- bound `C.dist e.2 ≤ k` is part of the parent-DAG claim: without it, an
-- edge between unreachable vertices would satisfy the distance equation
-- through `⊤ = ⊤ + 1`.
example :
    C.invar_well_formed ((C.step)^[k] C.initialState) ∧
      C.tSet ((C.step)^[k] C.initialState).visited = {v | C.dist v < k} ∧
      C.tSet ((C.step)^[k] C.initialState).current = {v | C.dist v = k} ∧
      C.dag ((C.step)^[k] C.initialState) =
        {e | e ∈ C.graph ∧ C.dist e.2 = C.dist e.1 + 1 ∧ C.dist e.2 ≤ k} :=
  C.iterate_initialState k

example (hu : u ∈ C.sources) (ht : t ∉ C.tSet (C.bfs C.initialState).visited) :
    ¬ ∃ p, VWalkBet C.graph u p t :=
  C.bfs_correct_unvisited hu ht

example (ht : t ∈ C.tSet (C.bfs C.initialState).visited \ C.sources) :
    distanceSet C.graph C.sources t =
      distanceSet (C.dag (C.bfs C.initialState)) C.sources t :=
  C.bfs_correct_distance ht

example (hu : u ∈ C.sources) (hp : VWalkBet (C.dag (C.bfs C.initialState)) u p v) :
    ((p.length - 1 : ℕ) : ℕ∞) = distanceSet C.graph C.sources v :=
  C.bfs_correct_shortest hu hp

end BreadthFirst

/-! ## The diamond, through the correctness theorems

The graph is the one from `StdTreeTests`.  There the examples pin down what
the runs return; here those values become facts about walks and distances. -/

private def diamondEdges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (5, 6)]

private def diamond : TreeAdjMap ℕ := treeGraphOfEdges diamondEdges

private theorem diamond_zero_mem : 0 ∈ dVs ((treePairGraph ℕ).digraphAbs diamond) := by
  refine ⟨1, Or.inl ?_⟩
  show (0, 1) ∈ (treePairGraph ℕ).digraphAbs (treeGraphOfEdges diamondEdges)
  rw [treeGraphOfEdges_mem_digraphAbs]
  simp [diamondEdges]

private theorem diamond_sources_subset :
    {x | x ∈ ({0} : TreeVertexSet ℕ)} ⊆ dVs ((treePairGraph ℕ).digraphAbs diamond) := by
  intro x hx
  have hx0 : x = 0 := by simpa using hx
  rw [hx0]
  exact diamond_zero_mem

-- A failed search rules out every distinct walk to the other component.
example :
    ¬ ∃ p, p.Nodup ∧ VWalkBet ((treePairGraph ℕ).digraphAbs diamond) 0 p 5 :=
  treeDFSRun_correct_notReachable diamond_zero_mem (by decide)

-- A successful one hands back the walk itself, not just its existence.
example : VWalkBet ((treePairGraph ℕ).digraphAbs diamond) 0 [0, 1, 3, 4] 4 := by
  have h := treeDFSRun_correct_reachable (G := diamond) (s := 0) (t := 4)
    diamond_zero_mem (by decide)
  have hstack : (treeDFSRun diamond 0 4).stack = [4, 3, 1, 0] := by decide
  rwa [hstack] at h

example :
    (treeDFSRun diamond 0 4).ret = .reachable ↔
      ∃ p, p.Nodup ∧ VWalkBet ((treePairGraph ℕ).digraphAbs diamond) 0 p 4 :=
  treeDFSRun_reachable_iff_exists_distinct_walk diamond_zero_mem

-- Breadth-first search says the same thing about `5`, for walks that needn't
-- be distinct.
example : ¬ ∃ p, VWalkBet ((treePairGraph ℕ).digraphAbs diamond) 0 p 5 :=
  treeBFSRun_correct_unvisited diamond_sources_subset (by simp) (by decide)

example :
    distanceSet ((treePairGraph ℕ).digraphAbs diamond)
        {x | x ∈ ({0} : TreeVertexSet ℕ)} 4 =
      distanceSet ((treePairGraph ℕ).digraphAbs (treeBFSRun diamond {0}).parents)
        {x | x ∈ ({0} : TreeVertexSet ℕ)} 4 :=
  treeBFSRun_correct_distance diamond_sources_subset (by decide) (by decide)

/-- The walk `[0, 1, 3, 4]` in the parents DAG the search built. -/
private theorem diamond_dag_walk :
    VWalkBet ((treePairGraph ℕ).digraphAbs (treeBFSRun diamond {0}).parents)
      0 [0, 1, 3, 4] 4 := by
  have edge : ∀ a b : ℕ, (a, b) ∈ treeGraphEdges (treeBFSRun diamond {0}).parents →
      (a, b) ∈ (treePairGraph ℕ).digraphAbs (treeBFSRun diamond {0}).parents :=
    fun _ _ h => treeGraph_mem_edges_iff.mp h
  have h01 := edge 0 1 (by decide)
  have h13 := edge 1 3 (by decide)
  have h34 := edge 3 4 (by decide)
  exact ⟨.cons h01 (.cons h13 (.cons h34 (.single (mem_dVs_of_edge_right h34)))),
    by simp, rfl, rfl⟩

-- So the tail is at distance three.  The number comes from the walk's length
-- and the shortest-walk theorem, since the run returns no distance.
example :
    distanceSet ((treePairGraph ℕ).digraphAbs diamond)
        {x | x ∈ ({0} : TreeVertexSet ℕ)} 4 = 3 := by
  have h := treeBFSRun_correct_shortest (G := diamond) (srcs := {0})
    diamond_sources_subset (by simp) diamond_dag_walk
  simpa using h.symm

/-! ## Empty breadth-first sources, through a context

The raw run returning the initial state wouldn't by itself show that the
correctness API covers this case, so these examples build the context and
spend the level characterization and the visited-set correctness theorem.
The three headline correctness theorems that name a source or a visited
non-source have no such vertex to name here; what has content is that
every iterate, and therefore the finished run, visits nothing. -/

private def diamondEmptyBFSContext :
    BFSContext ℕ (TreeAdjMap ℕ) (TreeVertexSet ℕ) :=
  treeBFSContext diamond ∅ (by simp)

private theorem diamondEmptyBFSContext_sources :
    diamondEmptyBFSContext.sources = ∅ := by
  ext x
  simp [diamondEmptyBFSContext, treeBFSContext, treeBFSData, BFSData.sources,
    BFSData.tSet, treePairGraph_tSet]

-- Every iterate has empty visited and current sets and an empty parent
-- DAG.  The unreachable edge `5 → 6` doesn't enter the DAG at any `k`,
-- even though `⊤ = ⊤ + 1`, because its destination isn't at distance at
-- most `k`.
example (k : ℕ) :
    diamondEmptyBFSContext.tSet
        ((diamondEmptyBFSContext.step)^[k]
          diamondEmptyBFSContext.initialState).visited = ∅ ∧
      diamondEmptyBFSContext.tSet
        ((diamondEmptyBFSContext.step)^[k]
          diamondEmptyBFSContext.initialState).current = ∅ ∧
      diamondEmptyBFSContext.dag
        ((diamondEmptyBFSContext.step)^[k]
          diamondEmptyBFSContext.initialState) = ∅ := by
  obtain ⟨-, hvis, hcur, hdag⟩ := diamondEmptyBFSContext.iterate_initialState k
  have hdist : ∀ v, diamondEmptyBFSContext.dist v = ⊤ := by
    intro v
    show distanceSet diamondEmptyBFSContext.graph
      diamondEmptyBFSContext.sources v = ⊤
    rw [diamondEmptyBFSContext_sources]
    simp
  rw [hvis, hcur, hdag]
  simp [hdist]

-- The finished abstract run visits nothing and ends with an empty
-- frontier.  This is the public correctness characterization of the
-- visited set, not an evaluation of the raw executable run.
example :
    diamondEmptyBFSContext.tSet
        (diamondEmptyBFSContext.bfs
          diamondEmptyBFSContext.initialState).visited = ∅ ∧
      (diamondEmptyBFSContext.bfs
        diamondEmptyBFSContext.initialState).current = ∅ := by
  refine ⟨?_, diamondEmptyBFSContext.bfs_initialState_current_empty⟩
  ext t
  simp [diamondEmptyBFSContext.mem_bfs_visited_iff,
    diamondEmptyBFSContext_sources]

/-! ## Concrete contexts, refinement, and transitive closure -/

private theorem diamondEdges_zero_mem : 0 ∈ dVs {e | e ∈ diamondEdges} := by
  exact ⟨1, Or.inl (by simp [diamondEdges])⟩

private theorem diamondEdges_sources_subset :
    {x | x ∈ [0]} ⊆ dVs {e | e ∈ diamondEdges} := by
  intro x hx
  simp only [Set.mem_ofPred_eq, List.mem_singleton] at hx
  rw [hx]
  exact diamondEdges_zero_mem

-- The `Finset` instance represents the same edge list as the `Std` one.
example :
    GraphRel (treePairGraph ℕ) (finsetPairGraph ℕ)
      (treeGraphOfEdges diamondEdges) (finsetGraphOfEdges diamondEdges) :=
  graphRel_tree_finset_ofEdges diamondEdges

-- Breadth-first runs on the two representations agree on the abstract
-- frontier, visited set, and DAG.  Classical choice doesn't weaken this,
-- because the search never chooses an element.
example :
    BFSStateRel (treeBFSContextOfEdges diamondEdges [0] diamondEdges_sources_subset)
      (finsetBFSContextOfEdges diamondEdges [0] diamondEdges_sources_subset)
      ((treeBFSContextOfEdges diamondEdges [0] diamondEdges_sources_subset).bfs
        (treeBFSContextOfEdges diamondEdges [0]
          diamondEdges_sources_subset).initialState)
      ((finsetBFSContextOfEdges diamondEdges [0] diamondEdges_sources_subset).bfs
        (finsetBFSContextOfEdges diamondEdges [0]
          diamondEdges_sources_subset).initialState) :=
  bfs_tree_finset_rel

-- Depth-first answers agree too, even though the stacks needn't: the two
-- choice operations may pick different neighbours at `0`.
example :
    ((finsetDFSContextOfEdges diamondEdges 0 4 diamondEdges_zero_mem).dfs
      (finsetDFSContextOfEdges diamondEdges 0 4 diamondEdges_zero_mem).initialState).ret =
    ((treeDFSContextOfEdges diamondEdges 0 4 diamondEdges_zero_mem).dfs
      (treeDFSContextOfEdges diamondEdges 0 4 diamondEdges_zero_mem).initialState).ret :=
  dfs_finset_ret_eq_tree

-- The `Finset` run's own correctness statements, at full generality.
example {V : Type*} [DecidableEq V] [Inhabited V] {G : V → Option (Finset V)}
    {srcs : Finset V} {hfin : {w | G w ≠ none}.Finite}
    {hsrcs : ↑srcs ⊆ dVs ((finsetPairGraph V).digraphAbs G)} :
    (finsetBFSRun G srcs hfin hsrcs).current = ∅ :=
  finsetBFSRun_current_empty

example {V : Type*} [DecidableEq V] [Inhabited V] {G : V → Option (Finset V)}
    {s t : V} {hfin : {w | G w ≠ none}.Finite}
    {hs : s ∈ dVs ((finsetPairGraph V).digraphAbs G)} :
    (finsetDFSRun G s t hfin hs).ret = .reachable ↔
      ∃ p, p.Nodup ∧ VWalkBet ((finsetPairGraph V).digraphAbs G) s p t :=
  finsetDFSRun_reachable_iff_exists_distinct_walk

-- Transitive closure, computed and then identified with both searches.
example : (rtranclTreeImpl diamondEdges [0]).toList = [0, 1, 2, 3, 4] := by decide

example : (tranclTreeImpl diamondEdges [0]).toList = [1, 2, 3, 4] := by decide

example :
    4 ∈ rtranclTreeImpl diamondEdges [0] ↔
      ∃ a ∈ [0], Relation.ReflTransGen (fun x y => (x, y) ∈ diamondEdges) a 4 :=
  mem_rtranclTreeImpl

example :
    {x | x ∈ rtranclTreeImpl diamondEdges [0]} =
      (treeBFSContextOfEdges diamondEdges [0] diamondEdges_sources_subset).tSet
        ((treeBFSContextOfEdges diamondEdges [0] diamondEdges_sources_subset).bfs
          (treeBFSContextOfEdges diamondEdges [0]
            diamondEdges_sources_subset).initialState).visited :=
  rtranclTreeImpl_eq_bfs_visited

example :
    4 ∈ rtranclTreeImpl diamondEdges [0] ↔
      ((treeDFSContextOfEdges diamondEdges 0 4 diamondEdges_zero_mem).dfs
        (treeDFSContextOfEdges diamondEdges 0 4 diamondEdges_zero_mem).initialState).ret =
          .reachable :=
  mem_rtranclTreeImpl_iff_dfs

-- The computed closure decides reachability, which is the practical form of
-- the two identifications above.
example : reachable {e | e ∈ diamondEdges} 0 4 := by
  have h : 4 ∈ rtranclTreeImpl diamondEdges [0] := by decide
  rw [mem_rtranclTreeImpl_reachable diamondEdges_sources_subset] at h
  obtain ⟨a, ha, hr⟩ := h
  simp only [List.mem_singleton] at ha
  rwa [ha] at hr

example : ¬ reachable {e | e ∈ diamondEdges} 0 5 := by
  intro hr
  have h : 5 ∈ rtranclTreeImpl diamondEdges [0] :=
    (mem_rtranclTreeImpl_reachable diamondEdges_sources_subset).mpr ⟨0, by simp, hr⟩
  revert h
  decide

/-! ## The directed adjacency bridge, through the facade -/

example :
    (treeToDirectedAdjacency diamond).vertices.map Subtype.val = [0, 1, 2, 3, 4, 5, 6] := by
  decide

example {V : Type*} {G : DGraph V} (hfin : G.Finite) {a b : {v // v ∈ dVs G}} :
    (toDirectedAdjacency G hfin).Reachable a b ↔ reachable G a.1 b.1 :=
  toDirectedAdjacency_reachable_iff hfin

end Cslib.Algorithms.Lean.RepresentedGraph.APITests
