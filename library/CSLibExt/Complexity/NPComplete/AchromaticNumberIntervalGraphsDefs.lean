/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberDefs
public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# ACHROMATIC NUMBER OF INTERVAL GRAPHS: definitions

Definitions for ACHROMATIC NUMBER OF INTERVAL GRAPHS, used by the statements of
`WantedExt.Complexity.NPComplete.AchromaticNumberIntervalGraphsWanted` and by
`CSLibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphsMemNP`.

INSTANCE: an interval graph `G = (V, E)` and a positive integer `K`, given as an
ACHROMATIC NUMBER instance `(n, E, K)` (`AchromaticNumber.AchromaticNumberInstance`).
QUESTION: does `G` have a complete proper coloring with at least `K` colors
(`AchromaticNumber.AchromaticNumberFeasible`)?

An interval graph is the intersection graph of closed intervals on the real line
(`IntervalGraphCompletion.IsIntervalGraph`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs

open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber (AchromaticNumberInstance)
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion (IsIntervalGraph)

/-- Well-formedness of an instance: a well-formed ACHROMATIC NUMBER instance whose graph is
an interval graph, with `0 < K`. -/
def WellFormed (i : AchromaticNumberInstance) : Prop :=
  AchromaticNumber.WellFormed i ∧
    IsIntervalGraph (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧ 0 < i.2.2

open Classical in
/-- ACHROMATIC NUMBER OF INTERVAL GRAPHS as a decision problem over bitstrings. -/
noncomputable def achromaticNumberIntervalGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := AchromaticNumberInstance) x with
  | some i => decide (WellFormed i ∧ AchromaticNumber.AchromaticNumberFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs
