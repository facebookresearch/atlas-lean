/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MaxCutDefs
public import CSLibExt.Complexity.NPComplete.PathwidthCircleGraphsDefs

/-!
# SIMPLE MAX CUT for circle graphs: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.SimpleMaxCutCircleGraphsWanted` use, moved here unchanged so that
their proofs can import them.

INSTANCE: a circle graph `G = (V, E)` (the intersection graph of a family of chords of a circle)
and a positive integer `K`.
QUESTION: is there a partition of `V` into disjoint sets `V₁` and `V₂` such that at least `K`
edges of `E` have one endpoint in `V₁` and one endpoint in `V₂`?

This is the unweighted MAXIMUM CUT problem restricted to circle graphs. The
instance, the simple-edge-list conditions and the question are those of MAXIMUM CUT
(`MaxCutDefs`, whose question counts edges); the restriction adds that
`Cslib.Complexity.Karp.edgeGraph` is a circle graph, and `0 < K`, to `WellFormed`. Circle graphs
are `PathwidthCircleGraphs.IsCircleGraph` (from `PathwidthCircleGraphsDefs`): isomorphic to the
circle graph of a chord model, chords `(a, b)` with `a < b`, all endpoints distinct, two chords
adjacent when their endpoints interleave.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The sources are credited in `WantedExt.Complexity.NPComplete.SimpleMaxCutCircleGraphsWanted`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphs

open MaxCut (MaxCutInstance MaxCutFeasible)

/-- Well-formedness of an instance: a well-formed MAXIMUM CUT instance (a simple edge list on
the vertices `0, ..., n - 1`) whose graph is a circle graph, and `0 < K`. -/
def WellFormed (i : MaxCutInstance) : Prop :=
  MaxCut.WellFormed i ∧
    PathwidthCircleGraphs.IsCircleGraph (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧ 0 < i.2.2

open Classical in
/-- SIMPLE MAX CUT for circle graphs as a decision problem over bitstrings. -/
noncomputable def simpleMaxCutCircleGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MaxCutInstance) x with
  | some i => decide (WellFormed i ∧ MaxCutFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphs
