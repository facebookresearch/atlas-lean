/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import CSLibExt.Complexity.NPComplete.DirectedBandwidthDefs

/-!
# DIRECTED BANDWIDTH for rooted directed trees with out-degree at most 2: definitions

INSTANCE: a rooted directed tree `G = (V, A)` with maximum in-degree 1 and maximum out-degree at
most 2, and a positive integer `K ≤ |V|`. QUESTION: is there a one-to-one function
`f : V → {1, 2, ..., |V|}` such that, for all `(u, v) ∈ A`, `f(u) < f(v)` and
`f(v) - f(u) ≤ K`?

This is DIRECTED BANDWIDTH (`CSLibExt.Complexity.NPComplete.DirectedBandwidthDefs`) restricted to
rooted directed trees with maximum in-degree 1 and maximum out-degree at most 2. The instance
type, `DirectedBandwidth.WellFormed` (arcs in range, no self-loops, no repeated arcs, acyclic,
`0 < K ≤ |V|`) and `DirectedBandwidth.DirectedBandwidthFeasible` are reused unchanged;
`WellFormed` adds:

* tree: the underlying undirected graph, Mathlib's `Digraph.toSimpleGraphInclusive` of the
  digraph `Graph i` (an edge `{u, v}` whenever `u → v` or `v → u` is an arc), is a tree
  (`SimpleGraph.IsTree`);
* every vertex has in-degree at most 1 and out-degree at most 2, counted as the numbers of
  distinct in- and out-neighbours.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT41] DIRECTED BANDWIDTH, p. 200
(not read; unverified);
M. R. Garey, R. L. Graham, D. S. Johnson, and D. E. Knuth, "Complexity results for bandwidth
minimization", SIAM Journal on Applied Mathematics 34 (1978), 477-495, doi:10.1137/0134037,
Section 9 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedBandwidthRootedTrees

open MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth (DirectedBandwidthInstance)

/-- The digraph of the instance on `Fin n`: an arc `u → v` when `(u, v)` is listed. -/
def Graph (i : DirectedBandwidthInstance) : Digraph (Fin i.1) where
  Adj u v := ((u : ℕ), (v : ℕ)) ∈ i.2.1

/-- Well-formedness of an instance: a well-formed DIRECTED BANDWIDTH instance whose underlying
undirected graph is a tree, in which every vertex has at most 1 distinct in-neighbour and at most
2 distinct out-neighbours. -/
def WellFormed (i : DirectedBandwidthInstance) : Prop :=
  DirectedBandwidth.WellFormed i ∧ (Graph i).toSimpleGraphInclusive.IsTree ∧
    ∀ v, ((Finset.range i.1).filter fun u => (u, v) ∈ i.2.1).card ≤ 1 ∧
      ((Finset.range i.1).filter fun w => (v, w) ∈ i.2.1).card ≤ 2

open Classical in
/-- DIRECTED BANDWIDTH for rooted directed trees with out-degree at most 2, as a decision
problem over bitstrings. -/
noncomputable def directedBandwidthRootedTreesDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := DirectedBandwidthInstance) x with
  | some i => decide (WellFormed i ∧ DirectedBandwidth.DirectedBandwidthFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.DirectedBandwidthRootedTrees
