/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# ACHROMATIC NUMBER OF TREES: definitions

INSTANCE: a tree `G = (V, E)` and a positive integer `K`.
QUESTION: does `G` have a complete proper coloring with at least `K` colors, i.e., is the
achromatic number of `G` at least `K`?

The instance and the question are those of `AchromaticNumberDefs`: vertex count, edge list on
`Fin n` and bound `K`, with `AchromaticNumber.WellFormed` and
`AchromaticNumber.AchromaticNumberFeasible`. Well-formedness adds that the graph
`Cslib.Complexity.Karp.edgeGraph n E` is a tree (`SimpleGraph.IsTree`: connected and acyclic),
and that `K` is positive.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees

open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber (AchromaticNumberInstance)

/-- Well-formedness of an instance: a well-formed ACHROMATIC NUMBER instance whose graph is
a tree, with `0 < K`. -/
def WellFormed (i : AchromaticNumberInstance) : Prop :=
  AchromaticNumber.WellFormed i ∧
    (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).IsTree ∧ 0 < i.2.2

open Classical in
/-- ACHROMATIC NUMBER OF TREES as a decision problem over bitstrings. -/
noncomputable def achromaticNumberTreesDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := AchromaticNumberInstance) x with
  | some i => decide (WellFormed i ∧ AchromaticNumber.AchromaticNumberFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees
