/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCutDefs
public import CSLibExt.Complexity.NPComplete.TwoSubdivisionDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# SIMPLE MAX CUT on 2-subdivision graphs

The instance, the simple-edge-list conditions and the question are those of MAXIMUM CUT
(`CSLibExt.Complexity.NPComplete.MaxCutDefs`), with the class `IsTwoSubdivision`
(`CSLibExt.Complexity.NPComplete.TwoSubdivisionDefs`) and `0 < K` added to well-formedness. The
definitions are used by `CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionMemNP` and
`CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionHardness`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivision

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar
  (IsTwoSubdivision)

/-- Well-formedness of an instance: a well-formed MAXIMUM CUT instance (a simple edge list on
the vertices `0, ..., n - 1`) whose graph is a 2-subdivision, and `0 < K`. -/
def WellFormed (i : MaxCutInstance) : Prop :=
  MaxCut.WellFormed i ∧ IsTwoSubdivision (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧
    0 < i.2.2

open Classical in
/-- SIMPLE MAX CUT on 2-subdivision graphs as a decision problem over bitstrings. -/
noncomputable def simpleMaxCutTwoSubdivisionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := MaxCutInstance) x with
  | some i => decide (WellFormed i ∧ MaxCutFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivision

end
