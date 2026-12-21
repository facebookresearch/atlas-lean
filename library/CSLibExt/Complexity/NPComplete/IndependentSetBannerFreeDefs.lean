/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# INDEPENDENT SET on banner-free graphs: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.IndependentSetBannerFreeWanted` use, moved here so that their
proofs can import them.

INSTANCE: a graph `G = (V, E)` with no induced subgraph isomorphic to the banner `graphP` (a cycle
on four vertices with one pendant vertex attached to a vertex of the cycle), and a positive integer
`K ≤ |V|`.
QUESTION: does `G` contain an independent set of size `K` or more?

The instance type (vertex count `n`, edge list, bound `K`), the graph
(`Cslib.Complexity.Karp.edgeGraph` on `Fin n`) and the question (a `Finset` of at least `K`
vertices whose coercion is Mathlib's `SimpleGraph.IsIndepSet`) are those of the edge-list
INDEPENDENT SET statements (`IndependentSetDefs`). `WellFormed` asks for a simple edge
list on `Fin n`, `0 < K ≤ |V|`, and no induced banner, that is, Mathlib's
`graphP.IsIndContained (Graph i)` (an embedding that preserves adjacency and non-adjacency) fails.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT20] INDEPENDENT SET, the problem
restricted here (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBannerFree

open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-- ISGCI's small graph `P` (the banner, graph6 `DrG`): the cycle `0, 1, 3, 2` with the pendant
vertex `4` attached at `2`. -/
def graphP : SimpleGraph (Fin 5) :=
  Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4)]

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range) with no induced `P`,
and `0 < K ≤ |V|`. -/
def WellFormed (i : TriangleFreeIndependentSetInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    ¬ graphP.IsIndContained (Graph i) ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- INDEPENDENT SET on `P`-free graphs as a decision problem over bitstrings. -/
noncomputable def independentSetBannerFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TriangleFreeIndependentSetInstance) x with
  | some i => decide (WellFormed i ∧ TriangleFreeIndependentSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBannerFree
