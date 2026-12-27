/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented.StdTree

/-!
# Every small directed graph, checked in the kernel

The checks here compare the `Std` tree runs with naive specifications over
lists of edges, written independently of both the tree implementation and the
proofs.  That independence is the point.  A specification field proved about
the wrong operation, a fuel bound that's sufficient only for a weaker
statement than its author intended, or a definition that typechecks without
evaluating can all survive a correctness proof; agreeing with an obviously
correct scan of an edge list is harder to arrange by accident.

Depth-first search has to return a stack whose reverse really is a distinct
walk in the edge list, or fail having seen exactly the reachable vertices.
Breadth-first search has to match the naive distance levels step by step, and
its parents DAG has to contain exactly the edges that raise naive distance
by one.  The last of those would catch a DAG that kept only one parent.

`decide +kernel` makes the kernel do the evaluation, so these are proofs and
nothing here trusts the compiler.  All 512 directed graphs on three vertices,
loops included, appear below in eight blocks of 64, which keeps the kernel
memory for any one declaration modest.  All 65536 graphs on four vertices also pass compiled, but
that check isn't in the repository: it roughly doubles the cost of this
development's tests, and a compiled `#eval` isn't a theorem anyway.
`RuntimeTests` keeps a small compiled smoke test instead.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph.ExhaustiveTests

/-! ## Naive list specifications

A graph is a list of edges over `0, …, n - 1`.  A set of vertices is a sublist
of `List.range n`, which makes it sorted and duplicate-free, so it compares
directly with a tree's element list. -/

/-- Distance levels by repeated scanning.  The fuel is explicit because the
naive version proves nothing about its own termination. -/
private def naiveLevelsGo (n : ℕ) (edges : List (ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | k + 1, seen, frontier =>
      let discovered := seen ++ frontier
      let next := (List.range n).filter fun v =>
        !discovered.contains v && frontier.any fun u => edges.contains (u, v)
      frontier :: naiveLevelsGo n edges k discovered next

/-- The distance levels from a list of sources.  Each nonempty level consumes
a vertex, so `n + 1` rounds are more than enough. -/
private def naiveLevels (n : ℕ) (edges : List (ℕ × ℕ)) (srcs : List ℕ) :
    List (List ℕ) :=
  naiveLevelsGo n edges (n + 1) [] ((List.range n).filter fun v => srcs.contains v)

/-- Everything reachable from the sources, in order. -/
private def naiveReachable (n : ℕ) (edges : List (ℕ × ℕ)) (srcs : List ℕ) : List ℕ :=
  (List.range n).filter fun v => (naiveLevels n edges srcs).any fun l => l.contains v

/-- Whether some edge touches a vertex: membership in `dVs`, in list language. -/
private def incident (edges : List (ℕ × ℕ)) (s : ℕ) : Bool :=
  edges.any fun e => e.1 == s || e.2 == s

/-- Whether a list is a walk with distinct vertices from `s` to `t`. -/
private def walkCheck (edges : List (ℕ × ℕ)) (s : ℕ) (p : List ℕ) (t : ℕ) : Bool :=
  p.head? == some s && p.getLast? == some t && decide p.Nodup &&
    (p.zip p.tail).all fun e => edges.contains e

/-- Depth-first search from every incident vertex, against every target.

Success needs a real distinct walk and a seen set inside the reachable set.
Failure needs an empty stack and a seen set that's exactly the reachable set,
which is stronger than the correctness theorem and a good way to catch a
search that stops early.  Sources that no edge touches are skipped, since no
context forms for them. -/
private def checkDFS (n : ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  let G := treeGraphOfEdges edges
  (List.range n).all fun s =>
    !incident edges s ||
    let reach := naiveReachable n edges [s]
    (List.range n).all fun t =>
      let run := treeDFSRun G s t
      if reach.contains t then
        decide (run.ret = .reachable) &&
          walkCheck edges s run.stack.reverse t &&
          run.seen.toList.all fun v => reach.contains v
      else
        decide (run.ret = .notReachable) && run.stack.isEmpty &&
          run.seen.toList == reach

/-- Breadth-first search from a list of sources, when a context would form.

Three things meet the naive levels: the frontier after every number of fueled
steps, the final visited set with its empty frontier, and the parents DAG. -/
private def checkBFS (n : ℕ) (edges : List (ℕ × ℕ)) (srcs : List ℕ) : Bool :=
  if srcs.isEmpty || !(srcs.all (incident edges)) then true else
  let G := treeGraphOfEdges edges
  let srcSet := Std.ExtTreeSet.ofList srcs
  let levels := naiveLevels n edges srcs
  let run := treeBFSRun G srcSet
  let levelsOk := (List.range (levels.length + 1)).all fun k =>
    ((treeBFSData G srcSet).bfsFuel k
      (treeBFSData G srcSet).initialState).current.toList == levels.getD k []
  let dists := (List.range n).map fun v => levels.findIdx? fun l => l.contains v
  let dag := (List.range n).flatMap fun u => (List.range n).filterMap fun v =>
    if edges.contains (u, v) &&
        (match dists.getD u none, dists.getD v none with
         | some a, some b => b == a + 1
         | _, _ => false)
    then some (u, v) else none
  levelsOk && run.current.toList.isEmpty &&
    run.visited.toList == naiveReachable n edges srcs &&
    treeGraphEdges run.parents == dag

/-- All ordered pairs over `n` vertices, loops included. -/
private def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u => (List.range n).map fun v => (u, v)

/-- The graph whose edges are the set bits of a mask.  Masks below `2 ^ (n * n)`
enumerate every directed graph on `n` vertices exactly once. -/
private def edgesOfMask (n mask : ℕ) : List (ℕ × ℕ) :=
  ((pairs n).zipIdx.filter fun p => mask.testBit p.2).map (·.1)

/-- Both searches on one enumerated graph.  Breadth-first search runs from one
source and from two, so multi-source levels get covered too. -/
private def checkGraph (n mask : ℕ) : Bool :=
  let edges := edgesOfMask n mask
  checkDFS n edges && checkBFS n edges [0] && checkBFS n edges [0, 1]

-- Every directed graph on three vertices.  The recursion-depth limit is the
-- only accommodation the kernel needs.
set_option maxRecDepth 8192 in
example : (List.range 64).all (checkGraph 3) = true := by decide +kernel
set_option maxRecDepth 8192 in
example : ((List.range 64).map (· + 64)).all (checkGraph 3) = true := by decide +kernel
set_option maxRecDepth 8192 in
example : ((List.range 64).map (· + 128)).all (checkGraph 3) = true := by decide +kernel
set_option maxRecDepth 8192 in
example : ((List.range 64).map (· + 192)).all (checkGraph 3) = true := by decide +kernel
set_option maxRecDepth 8192 in
example : ((List.range 64).map (· + 256)).all (checkGraph 3) = true := by decide +kernel
set_option maxRecDepth 8192 in
example : ((List.range 64).map (· + 320)).all (checkGraph 3) = true := by decide +kernel
set_option maxRecDepth 8192 in
example : ((List.range 64).map (· + 384)).all (checkGraph 3) = true := by decide +kernel
set_option maxRecDepth 8192 in
example : ((List.range 64).map (· + 448)).all (checkGraph 3) = true := by decide +kernel

/-! ## Larger graphs with cycles and chords

Exhaustive enumeration stops being possible quickly, so these give the same
checkers a graph where levels stay short and depth-first search still has
backtracking to do. -/

/-- A cycle with two kinds of chords. -/
private def chords (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u =>
    [(u, (u + 1) % n), (u, (u + 7) % n), (u, (u * u + 3) % n)]

example : checkDFS 8 (chords 8) = true ∧ checkBFS 16 (chords 16) [0, 5] = true := by
  constructor <;> decide +kernel

-- A graph with no edges, and one where every vertex only points at itself.
-- Both are inside the exhaustive check above, but they're worth seeing named.
example : checkGraph 3 0 = true := by decide +kernel

example : checkDFS 3 [(0, 0), (1, 1), (2, 2)] = true ∧
    checkBFS 3 [(0, 0), (1, 1), (2, 2)] [0, 2] = true := by
  constructor <;> decide +kernel

end Cslib.Algorithms.Lean.RepresentedGraph.ExhaustiveTests
