/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeColoringDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# BIPARTITE EDGE COLORING WITH CONFLICT PARTITION: definitions

Instances, well-formedness, feasibility and the canonical bitstring decision problem for
BIPARTITE EDGE COLORING WITH CONFLICT PARTITION.

INSTANCE: a bipartite graph `G = (V, E)`, a partition of `E` into disjoint sets, and a positive
integer `K`.
QUESTION: can the edges of `G` be colored with at most `K` colors so that no two edges sharing an
endpoint get the same color, and no two edges in the same set of the partition get the same
color?

The graph and `K` are a CHROMATIC INDEX instance of `EdgeColoring`
(`EdgeColoring.EdgeColoringInstance`: vertex count `n`, edge list, `K`) with its well-formedness
`EdgeColoring.WellFormed` (a simple edge list on `Fin n`), and a coloring is given as there: a
list with one color below `K` per listed edge, distinct on edges at distinct positions that share
an endpoint. The partition is a second list giving each edge, by position, the label of its set:
edges with equal labels form one set of the partition (every partition of `E` arises this way).
Bipartiteness is Mathlib's `SimpleGraph.IsBipartite` of the graph
`Cslib.Complexity.Karp.edgeGraph`, and `0 < K` is the positivity condition on `K`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

## References

* D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 5 (1984), 147-160,
  doi:10.1016/0196-6774(84)90045-2, Section 2, entry CHROMATIC INDEX (not read; unverified).
* A. A. Bertossi, "An NP-complete coloring problem in bipartite graphs", manuscript (1983)
  (not read; unverified).
* D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 2 (1981), 393-405,
  doi:10.1016/0196-6774(81)90037-7, problem [5] CHROMATIC INDEX (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartition

open EdgeColoring (EdgeColoringInstance)

/-- An instance: a CHROMATIC INDEX instance (vertex count, edge list, bound `K`) and the list of
partition labels, one per listed edge. -/
abbrev BipartiteEdgeColoringConflictPartitionInstance := EdgeColoringInstance × List ℕ

/-- Well-formedness of an instance: the edge list is a simple edge list on `Fin n`, the graph is
bipartite, there is one partition label per edge, and `K` is positive. -/
def WellFormed (i : BipartiteEdgeColoringConflictPartitionInstance) : Prop :=
  EdgeColoring.WellFormed i.1 ∧ (Cslib.Complexity.Karp.edgeGraph i.1.1 i.1.2.1).IsBipartite ∧
    i.2.length = i.1.2.1.length ∧ 0 < i.1.2.2

/-- A coloring of the edges with colors below `K` in which two edges at distinct positions get
distinct colors whenever they share an endpoint or have the same partition label. -/
def BipartiteEdgeColoringConflictPartitionFeasible
    (i : BipartiteEdgeColoringConflictPartitionInstance) : Prop :=
  ∃ coloring : List ℕ, coloring.length = i.1.2.1.length ∧ (∀ c ∈ coloring, c < i.1.2.2) ∧
    ∀ a < i.1.2.1.length, ∀ b < i.1.2.1.length, a ≠ b →
      ((i.1.2.1.getD a (0, 0)).1 = (i.1.2.1.getD b (0, 0)).1 ∨
        (i.1.2.1.getD a (0, 0)).1 = (i.1.2.1.getD b (0, 0)).2 ∨
        (i.1.2.1.getD a (0, 0)).2 = (i.1.2.1.getD b (0, 0)).1 ∨
        (i.1.2.1.getD a (0, 0)).2 = (i.1.2.1.getD b (0, 0)).2 ∨
        i.2.getD a 0 = i.2.getD b 0) →
      coloring.getD a 0 ≠ coloring.getD b 0

open Classical in
/-- BIPARTITE EDGE COLORING WITH CONFLICT PARTITION as a decision problem over bitstrings. -/
noncomputable def bipartiteEdgeColoringConflictPartitionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := BipartiteEdgeColoringConflictPartitionInstance) x with
  | some i => decide (WellFormed i ∧ BipartiteEdgeColoringConflictPartitionFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartition
