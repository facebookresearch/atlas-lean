/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented.StdTree

/-!
# Small directed graphs, enumerated in the kernel

The checks here compare the `Std` tree runs with naive specifications over
lists of edges, written independently of both the tree implementation and the
proofs.  That independence is the point.  A specification field proved about
the wrong operation, a fuel bound that's sufficient only for a weaker
statement than its author intended, or a definition that typechecks without
evaluating can all survive a correctness proof; agreeing with an obviously
correct scan of an edge list is harder to arrange by accident.

When its source is a vertex, depth-first search has to return a stack whose
reverse really is a distinct walk in the edge list, or fail having seen
exactly the reachable vertices.  When every breadth-first source is a
vertex, that search has to match the naive distance levels step by step,
and its parents DAG has to contain exactly the edges whose endpoints both
appear in those levels — finite naive distance on both sides — with the
destination one level farther away.  Vertices the sources can't reach get
no naive level, so an edge between them stays out.  That's the finite
content behind the abstract iterate characterization, where a parent edge
at iterate `k` also has destination distance at most `k`; the equation
alone wouldn't exclude `⊤ = ⊤ + 1`.  The DAG check would still catch an
implementation that kept only one parent.

`decide +kernel` makes the kernel do the evaluation, so these are proofs and
nothing here trusts the compiler.  The enumeration itself is exhaustive:
512 masks cover every directed graph on three vertices, loops included, in
eight blocks of 64, which keeps the kernel memory for any one declaration
modest.  The nonempty searches on each mask are conditional, though.
Depth-first search skips each source that no edge touches, and each
breadth-first check, from `[0]` and from `[0, 1]`, skips the whole run when
any listed source is absent.  So a mask such as the empty graph contributes
no nonempty search at all.  Empty sources aren't one of the per-mask source
lists; `APITests` covers them through a context, and a named example below
checks that this naive checker accepts them.  Absent and mixed raw sources
live in `StdTreeTests`, where the expected values say more than a skipped
check could.

Enumerating all 65536 masks on four vertices also passes compiled, with
the same absent-source skips, but that check isn't in the repository: it
roughly doubles the cost of this development's tests, and a compiled
`#eval` isn't a theorem anyway.  `RuntimeTests` keeps a small compiled
smoke test instead.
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
That means the empty list is checked, while a list containing a source
that no edge touches is skipped outright.

Three things meet the naive levels: the frontier after every number of fueled
steps, the final visited set with its empty frontier, and the parents DAG.
The naive DAG keeps an edge only when both endpoints have a level and the
destination sits one level above the source, so unreachable edges aren't
parent edges here either. -/
private def checkBFS (n : ℕ) (edges : List (ℕ × ℕ)) (srcs : List ℕ) : Bool :=
  if !(srcs.all (incident edges)) then true else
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

/-- Both searches on one enumerated graph, subject to the source skips in
`checkDFS` and `checkBFS`.  Breadth-first search is asked for one source
and for two, so multi-source levels get covered whenever those sources
are vertices. -/
private def checkGraph (n mask : ℕ) : Bool :=
  let edges := edgesOfMask n mask
  checkDFS n edges && checkBFS n edges [0] && checkBFS n edges [0, 1]

-- All 512 masks on three vertices.  As the module docstring says, runs
-- with absent sources are skipped, so this isn't a nonempty search on
-- every mask.  The recursion-depth limit is the only accommodation the
-- kernel needs.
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

-- The empty mask is inside the enumeration above, but every nonempty
-- source is absent there, so `checkGraph` gives it no search to run.  It's
-- worth seeing that said out loud.  Empty breadth-first sources do run,
-- here against a graph with an edge, and `APITests` has the context-level
-- version.
example : checkGraph 3 0 = true ∧ checkBFS 3 [(0, 1)] [] = true := by
  constructor <;> decide +kernel

-- One where every vertex only points at itself.
example : checkDFS 3 [(0, 0), (1, 1), (2, 2)] = true ∧
    checkBFS 3 [(0, 0), (1, 1), (2, 2)] [0, 2] = true := by
  constructor <;> decide +kernel

end Cslib.Algorithms.Lean.RepresentedGraph.ExhaustiveTests
