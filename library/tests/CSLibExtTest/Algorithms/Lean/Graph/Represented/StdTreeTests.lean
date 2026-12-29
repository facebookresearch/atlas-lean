/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented.StdTree
import Mathlib.Tactic

/-!
# Concrete `Std` tree search tests

The correctness theorems say what the searches mean, but they don't say that
the fueled runs reduce in the kernel, choose the neighbour a reader would
expect, or keep both parents of a merged vertex.  These examples pin those
values down with `decide` and `rfl`, so they're kernel-checked proofs about
the executable definitions rather than compiled observations.

The exhaustive comparison against a naive specification lives in
`ExhaustiveTests`, and the compiled smoke tests live in `RuntimeTests`.
Keeping the three apart matters: only the first two are proofs, and only
this file is cheap.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph.StdTreeTests

/-! ## A diamond with a tail and a separate edge

The graph is `0 → 1 → 3`, `0 → 2 → 3`, `3 → 4`, and `5 → 6`.  Vertex `3`
has two parents, `4` and `6` are sinks that the map doesn't store as keys,
and nothing reaches the `5 → 6` component from `0`. -/

private def diamond : TreeAdjMap ℕ :=
  treeGraphOfEdges [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (5, 6)]

example : diamond.keys = [0, 1, 2, 3, 5] := by decide

example :
    treeGraphEdges diamond = [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (5, 6)] := by
  decide

-- Choice returns the least unseen neighbour, so the search takes the `1`
-- side of the diamond.  A classical choice instance couldn't name this stack.
example :
    (treeDFSRun diamond 0 4).ret = .reachable ∧
      (treeDFSRun diamond 0 4).stack = [4, 3, 1, 0] ∧
      (treeDFSRun diamond 0 4).seen.toList = [0, 1, 3, 4] := by decide

example :
    (treeDFSRun diamond 0 5).ret = .notReachable ∧
      (treeDFSRun diamond 0 5).stack = [] ∧
      (treeDFSRun diamond 0 5).seen.toList = [0, 1, 2, 3, 4] := by decide

example : (treeDFSRun diamond 0 5).ret = .notReachable := rfl

-- The parents structure is a DAG, so `3` keeps both of its parents.
example :
    (treeBFSRun diamond {0}).current = ∅ ∧
      (treeBFSRun diamond {0}).visited.toList = [0, 1, 2, 3, 4] ∧
      treeGraphEdges (treeBFSRun diamond {0}).parents =
        [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)] := by decide

-- One fueled step at a time gives the distance levels, and surplus fuel
-- doesn't disturb the finished state.
example :
    (List.range 5).map
        (fun k => ((treeBFSData diamond {0}).bfsFuel k
          (treeBFSData diamond {0}).initialState).current.toList) =
      [[0], [1, 2], [3], [4], []] := by decide

-- Two sources in different components expand together.
example :
    (treeBFSRun diamond {1, 5}).visited.toList = [1, 3, 4, 5, 6] ∧
      treeGraphEdges (treeBFSRun diamond {1, 5}).parents =
        [(1, 3), (3, 4), (5, 6)] := by decide

example :
    (List.range 5).map
        (fun k => ((treeBFSData diamond {1, 5}).bfsFuel k
          (treeBFSData diamond {1, 5}).initialState).current.toList) =
      [[1, 5], [3, 6], [4], [], []] := by decide

/-! ## The computed values are the abstract runs

`dfs` and `bfs` don't evaluate, because their fuel comes from set
cardinality.  The equality theorems still say which value each one
produces, and these two examples spend them that way. -/

private theorem diamond_zero_mem_dVs :
    0 ∈ dVs ((treePairGraph ℕ).digraphAbs diamond) := by
  refine ⟨1, Or.inl ?_⟩
  show (0, 1) ∈ (treePairGraph ℕ).digraphAbs
    (treeGraphOfEdges [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (5, 6)])
  rw [treeGraphOfEdges_mem_digraphAbs]
  simp

example :
    ((treeDFSContext diamond 0 4 diamond_zero_mem_dVs).dfs
      (treeDFSContext diamond 0 4 diamond_zero_mem_dVs).initialState).stack =
        [4, 3, 1, 0] := by
  rw [← treeDFSRun_eq_dfs diamond_zero_mem_dVs]
  decide

private theorem diamond_singleton_zero_subset :
    {x | x ∈ ({0} : TreeVertexSet ℕ)} ⊆ dVs ((treePairGraph ℕ).digraphAbs diamond) := by
  intro x hx
  have hx0 : x = 0 := by simpa using hx
  rw [hx0]
  exact diamond_zero_mem_dVs

example :
    ((treeBFSContext diamond {0} diamond_singleton_zero_subset).bfs
      (treeBFSContext diamond {0} diamond_singleton_zero_subset).initialState).visited.toList =
        [0, 1, 2, 3, 4] := by
  rw [← treeBFSRun_eq_bfs]
  decide

/-! ## Other vertex types and the edges of the model -/

-- `String` vertices are in `RuntimeTests` instead: string comparison doesn't
-- reduce far enough in the kernel for a `decide` proof here.

example :
    (treeBFSRun (treeGraphOfEdges [(-2, 0), (0, 3), (-2, 3)] : TreeAdjMap ℤ)
      {-2}).visited.toList = [-2, 0, 3] := by decide

-- Repeated edges collapse in the stored neighbourhood, while a self-loop
-- is an ordinary edge.
example :
    treeGraphEdges (treeGraphOfEdges [(0, 0), (0, 1), (0, 1), (1, 0)] :
        TreeAdjMap ℕ) = [(0, 0), (0, 1), (1, 0)] ∧
      (treeDFSRun (treeGraphOfEdges [(0, 0), (0, 1), (0, 1), (1, 0)] :
        TreeAdjMap ℕ) 0 1).stack = [1, 0] := by decide

-- A stored sink is visible as a key, but it isn't a vertex of the abstract
-- graph unless an edge points at it.
example :
    (treeGraphOfAdjList [(0, [1]), (7, [])] : TreeAdjMap ℕ).keys = [0, 7] ∧
      treeGraphEdges (treeGraphOfAdjList [(0, [1]), (7, [])] : TreeAdjMap ℕ) =
        [(0, 1)] := by decide

-- The runs take no proofs, so they also answer where a context wouldn't
-- form.  Searching from an absent source for itself succeeds at once,
-- because the initial stack head is the target, although the abstract
-- graph has no walk there.  A different target pops that source and
-- leaves it alone in `seen`.  The correctness theorems rightly don't
-- cover either case.
example :
    (treeDFSRun diamond 9 9).ret = .reachable ∧
      (treeDFSRun diamond 9 9).stack = [9] ∧
      (treeDFSRun diamond 9 9).seen.toList = [9] ∧
      (treeDFSRun diamond 9 0).ret = .notReachable ∧
      (treeDFSRun diamond 9 0).stack = [] ∧
      (treeDFSRun diamond 9 0).seen.toList = [9] := by decide

example :
    (treeDFSRun (∅ : TreeAdjMap ℕ) 0 0).ret = .reachable ∧
      (treeDFSRun (∅ : TreeAdjMap ℕ) 0 0).stack = [0] ∧
      (treeDFSRun (∅ : TreeAdjMap ℕ) 0 0).seen.toList = [0] := by decide

-- Mixed breadth-first sources show why the subset condition matters.
-- `9` isn't a vertex, but it starts in the frontier, so the first of the
-- graph-counted fuel steps puts it in `visited` and inserts it as a
-- parent-map key.  It discovers nothing: `current` still ends empty, the
-- abstract parent edges are exactly the edges from `{0}` alone, and the
-- unreachable edge `5 → 6` stays out even though both endpoints are at
-- distance `⊤`.  The keys are what reveal the absent source; the edge
-- list by itself wouldn't.
example :
    (treeBFSRun diamond {0, 9}).visited.toList = [0, 1, 2, 3, 4, 9] ∧
      (treeBFSRun diamond {0, 9}).current.toList = [] ∧
      treeGraphEdges (treeBFSRun diamond {0, 9}).parents =
        [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)] ∧
      (treeBFSRun diamond {0, 9}).parents.keys = [0, 1, 2, 3, 4, 9] ∧
      ((treeBFSRun diamond {0, 9}).parents.toList.map
        (fun q => (q.1, q.2.toList))) =
          [(0, [1, 2]), (1, [3]), (2, [3]), (3, [4]), (4, []), (9, [])] := by
  decide

-- An absent-only source set takes the same first step and then stops.
-- Even on the empty graph the fuel is two, which is more than that step
-- needs.
example :
    (treeBFSRun diamond {9}).visited.toList = [9] ∧
      (treeBFSRun diamond {9}).current.toList = [] ∧
      treeGraphEdges (treeBFSRun diamond {9}).parents = [] ∧
      (treeBFSRun diamond {9}).parents.keys = [9] ∧
      treeBFSFuel (∅ : TreeAdjMap ℕ) = 2 ∧
      (treeBFSRun (∅ : TreeAdjMap ℕ) {9}).visited.toList = [9] ∧
      (treeBFSRun (∅ : TreeAdjMap ℕ) {9}).current.toList = [] ∧
      (treeBFSRun (∅ : TreeAdjMap ℕ) {9}).parents.keys = [9] := by decide

-- Empty sources are different from absent ones: a context forms for them
-- (`APITests` uses one), and the raw run returns the initial state before
-- taking a step.
example :
    (treeBFSRun diamond (∅ : TreeVertexSet ℕ)).visited.toList = [] ∧
      (treeBFSRun diamond (∅ : TreeVertexSet ℕ)).current.toList = [] ∧
      treeGraphEdges (treeBFSRun diamond (∅ : TreeVertexSet ℕ)).parents = [] ∧
      (treeBFSRun diamond (∅ : TreeVertexSet ℕ)).parents.keys = [] := by decide

-- Set operations and choice, against the element lists a reader expects.
example :
    (treeSetInter (Std.ExtTreeSet.ofList [0, 1, 2, 4])
        (Std.ExtTreeSet.ofList [1, 3, 4])).toList = [1, 4] ∧
      (treeSetDiff (Std.ExtTreeSet.ofList [0, 1, 2, 4])
        (Std.ExtTreeSet.ofList [1, 3, 4])).toList = [0, 2] ∧
      treeSel (Std.ExtTreeSet.ofList [4, 1, 3] : TreeVertexSet ℕ) = 1 := by
  decide

end Cslib.Algorithms.Lean.RepresentedGraph.StdTreeTests
