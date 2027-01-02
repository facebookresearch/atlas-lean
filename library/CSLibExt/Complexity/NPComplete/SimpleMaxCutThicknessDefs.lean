/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphThicknessDefs
public import CSLibExt.Complexity.NPComplete.MaxCutDefs

/-!
# SIMPLE MAX CUT on graphs of bounded thickness: definitions

The maximum cut question has a positive cut threshold. The separate thickness bound is a
parameter of the language, not a field of the encoded instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutThickness

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)

/-- An instance: the vertex count `n`, the edge list, and the bound `K`; this is the MAXIMUM
CUT instance type. -/
abbrev SimpleMaxCutThicknessInstance := MaxCutInstance

/-- The GRAPH THICKNESS instance with the same vertex count and edge list and the bound `k`. -/
def withThickness (k : ℕ) (i : SimpleMaxCutThicknessInstance) :
    GraphThickness.GraphThicknessInstance :=
  (i.1, i.2.1, k)

/-- Well-formedness of an instance for the fixed thickness bound `k`: a well-formed MAXIMUM CUT
instance (a simple edge list on the vertices `0, ..., n - 1`) whose graph has thickness at most
`k`, and `0 < K`. -/
def WellFormed (k : ℕ) (i : SimpleMaxCutThicknessInstance) : Prop :=
  MaxCut.WellFormed i ∧ GraphThickness.GraphThicknessFeasible (withThickness k i) ∧ 0 < i.2.2

/-- A partition `V₁ = S`, `V₂ = V - S` with at least `K` edges between the two sets (the
MAXIMUM CUT question). -/
def SimpleMaxCutThicknessFeasible (i : SimpleMaxCutThicknessInstance) : Prop :=
  MaxCutFeasible i

open Classical in
/-- SIMPLE MAX CUT on graphs of thickness at most `k`, for the fixed `k`, as a decision problem
over bitstrings. -/
noncomputable def simpleMaxCutThicknessDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SimpleMaxCutThicknessInstance) x with
  | some i => decide (WellFormed k i ∧ SimpleMaxCutThicknessFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutThickness
