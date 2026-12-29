/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public meta import CSLibExt.Algorithms.Lean.Graph.Represented

/-!
# Compiled smoke tests for the represented searches

These run as compiled code and throw on a wrong answer, so a failure fails
the build.  They aren't theorems, and nothing else rests on them: the kernel
proofs in `StdTreeTests` and `ExhaustiveTests` carry the evidence, while this
file only shows that the same definitions also go through the compiler, on
vertex types and sizes the kernel checks don't reach.

`String` vertices belong here for a concrete reason.  String comparison
doesn't reduce far enough in the kernel for a `decide` proof about a search,
so the compiled run is the check that's actually available.

The compiled check enumerating all 65536 masks on four vertices, with the
same absent-source skips as `ExhaustiveTests`, is deliberately absent.  It
passes, but it took about a minute on its own while this file was being
written, which is more than the rest of these tests together.
-/

public meta section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph.RuntimeTests

private def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw (IO.userError s!"represented graph runtime test failed: {name}")

private def diamond : TreeAdjMap ℕ :=
  treeGraphOfEdges [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (5, 6)]

/-- A cycle with two kinds of chords, as in the exhaustive tests. -/
private def chords (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u =>
    [(u, (u + 1) % n), (u, (u + 7) % n), (u, (u * u + 3) % n)]

private def runAll : IO Unit := do
  check "diamond DFS stack" ((treeDFSRun diamond 0 4).stack == [4, 3, 1, 0])
  check "diamond DFS failure" ((treeDFSRun diamond 0 5).ret == .notReachable)
  check "diamond BFS visited"
    ((treeBFSRun diamond {0}).visited.toList == [0, 1, 2, 3, 4])
  check "diamond BFS DAG"
    (treeGraphEdges (treeBFSRun diamond {0}).parents ==
      [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)])
  check "string DFS"
    ((treeDFSRun (treeGraphOfEdges [("a", "b"), ("a", "c"), ("b", "d"), ("c", "d")] :
      TreeAdjMap String) "a" "d").stack == ["d", "b", "a"])
  let big := treeGraphOfEdges (chords 32)
  check "chord BFS reaches everything"
    ((treeBFSRun big {0, 5}).visited.toList == List.range 32)
  check "chord BFS frontier empties" ((treeBFSRun big {0, 5}).current.toList == [])
  check "chord DFS stack" ((treeDFSRun big 0 31).stack == (List.range 32).reverse)
  check "reflexive closure"
    ((rtranclTreeImpl [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (5, 6)]
      [0]).toList == [0, 1, 2, 3, 4])
  check "strict closure"
    ((tranclTreeImpl [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (5, 6)]
      [0]).toList == [1, 2, 3, 4])
  -- A source that starts no listed edge is still in the reflexive closure.
  check "closure of an isolated source" ((rtranclTreeImpl [(0, 1)] [9]).toList == [9])
  check "directed adjacency vertices"
    ((treeToDirectedAdjacency diamond).vertices.map Subtype.val ==
      [0, 1, 2, 3, 4, 5, 6])
  IO.println "represented graph runtime tests passed"

#eval runAll

end Cslib.Algorithms.Lean.RepresentedGraph.RuntimeTests
