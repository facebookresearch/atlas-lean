/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntervalNumberAtMostKDefs
public import CSLibExt.Complexity.NPComplete.MaxCutDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# SIMPLE MAX CUT on 2-interval graphs: definitions

Definitions for SIMPLE MAX CUT on 2-interval graphs, used by the statements of
`WantedExt.Complexity.NPComplete.SimpleMaxCutTwoIntervalWanted` and by
`CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoIntervalMemNP`.

INSTANCE: a 2-interval graph `G = (V, E)` and an integer `K` with `1 ≤ K ≤ |E|`, given as a
MAXIMUM CUT instance `(n, E, K)` (`MaxCut.MaxCutInstance`).
QUESTION: is there a partition of `V` into sets `A`, `B` such that at least `K` edges have one
endpoint in `A` and the other in `B` (`MaxCut.MaxCutFeasible`)?

A 2-interval graph is `IntervalNumberAtMostK.IsMultipleIntervalGraph 2`: each vertex gets two
closed intervals, possibly equal, and distinct vertices are adjacent exactly when their unions
meet.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoInterval

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.IntervalNumberAtMostK (IsMultipleIntervalGraph)

/-- Well-formedness of an instance: a well-formed MAXIMUM CUT instance (a simple edge list on
the vertices `0, ..., n - 1`) whose graph is a 2-interval graph, and `1 ≤ K ≤ |E|`. -/
def WellFormed (i : MaxCutInstance) : Prop :=
  MaxCut.WellFormed i ∧ IsMultipleIntervalGraph 2 (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧
    1 ≤ i.2.2 ∧ i.2.2 ≤ i.2.1.length

/-- A partition `A = S`, `B = V - S` with at least `K` edges between the two sets (the MAXIMUM
CUT question). -/
def SimpleMaxCutTwoIntervalFeasible (i : MaxCutInstance) : Prop :=
  MaxCutFeasible i

open Classical in
/-- SIMPLE MAX CUT on 2-interval graphs as a decision problem over bitstrings. -/
noncomputable def simpleMaxCutTwoIntervalDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MaxCutInstance) x with
  | some i => decide (WellFormed i ∧ SimpleMaxCutTwoIntervalFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoInterval
