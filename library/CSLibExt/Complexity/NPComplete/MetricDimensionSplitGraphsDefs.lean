/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricDimensionDefs
public import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsDefs

/-!
# METRIC DIMENSION for split graphs: definitions

INSTANCE: a connected split graph `G = (V, E)` and a positive integer `K ≤ |V|`. QUESTION: is
there a subset `V' ⊆ V` with `|V'| ≤ K` such that for each pair `u, v` of distinct vertices
there is a vertex `w ∈ V'` with `d(u, w) ≠ d(w, v)`?

This is the restriction of METRIC DIMENSION ([GT61], `MetricDimensionDefs`) to split graphs, the
graphs whose vertex set splits into a clique and an independent set
(`DominatingSetSplitGraphs.IsSplitGraph`). The instance type and the question are the parent's
(`MetricDimension.MetricDimensionInstance`, `MetricDimension.MetricDimensionFeasible`, with
Mathlib's `SimpleGraph.dist`); `WellFormed` is the parent's (a simple edge list, a connected
graph, `0 < K ≤ |V|`) plus the restriction.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT61] METRIC DIMENSION (not read; unverified);
L. Epstein, A. Levin and G. J. Woeginger, "The (weighted) metric dimension of graphs: hard and
easy cases", Algorithmica 72 (2015), 1130-1171, doi:10.1007/s00453-014-9896-2 (not read;
unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MetricDimensionSplitGraphs

/-- Well-formedness of an instance: the parent's (a simple edge list on `Fin n`, a connected
graph, `0 < K ≤ n`), and the graph is a split graph. -/
def WellFormed (i : MetricDimension.MetricDimensionInstance) : Prop :=
  MetricDimension.WellFormed i ∧ DominatingSetSplitGraphs.IsSplitGraph (MetricDimension.Graph i)

open Classical in
/-- METRIC DIMENSION for split graphs as a decision problem over bitstrings. -/
noncomputable def metricDimensionSplitGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MetricDimension.MetricDimensionInstance) x with
  | some i => decide (WellFormed i ∧ MetricDimension.MetricDimensionFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MetricDimensionSplitGraphs
