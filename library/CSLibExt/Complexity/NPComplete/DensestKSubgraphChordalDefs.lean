/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.DensestKSubgraph.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs: definitions

INSTANCE: a chordal graph `G = (V, E)`, that is, a graph in which every cycle of length at least
`4` has a chord, and positive integers `k` and `J`.
QUESTION: is there a set `V' ⊆ V` with `|V'| = k` such that the subgraph `G[V']` induced by `V'`
has at least `J` edges?

This module defines well-formedness and the canonical bitstring decision problem for K-CLUSTER
(DENSEST k-SUBGRAPH) on chordal graphs, building on the instance type and feasibility predicate of
`CSLibExt.Computability.Complexity.DensestKSubgraph.Defs`.

Source:
D. G. Corneil and Y. Perl, "Clustering and domination in perfect graphs", Discrete Applied
Mathematics 9(1) (1984), 27-39, doi:10.1016/0166-218X(84)90088-X (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DensestKSubgraphChordal

open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph
  (DensestKSubgraphInstance DensestKSubgraphFeasible)

/-- Well-formedness of an instance: the parent's (a simple edge list on `0, ..., n - 1`), the
graph is chordal (no induced cycle of length at least `4`), and `0 < k`, `0 < J`. -/
def WellFormed (i : DensestKSubgraphInstance) : Prop :=
  DensestKSubgraph.WellFormed i ∧
    (∀ m, 4 ≤ m →
      ¬ (SimpleGraph.cycleGraph m).IsIndContained (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1)) ∧
      0 < i.2.2.1 ∧ 0 < i.2.2.2

open Classical in
/-- K-CLUSTER on chordal graphs as a decision problem over bitstrings. -/
noncomputable def densestKSubgraphChordalDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := DensestKSubgraphInstance) x with
  | some i => decide (WellFormed i ∧ DensestKSubgraphFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.DensestKSubgraphChordal
