/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.DominatingSetDefs
public import CSLibExt.Complexity.NPComplete.GraphThicknessDefs

/-!
# Definitions moved from `DominatingSetThicknessWanted`

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.DominatingSetThicknessWanted` use, moved here from that module so
that their proofs can import them from `CSLibExt`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetThickness

open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-- The GRAPH THICKNESS instance with the same vertex count and edge list and the bound `k`. -/
def withThickness (k : ℕ) (i : DominatingSetInstance) : GraphThickness.GraphThicknessInstance :=
  (i.1, i.2.1, k)

/-- Well-formedness of an instance for the fixed thickness bound `k`: a well-formed DOMINATING
SET instance (a simple edge list on `Fin n`) whose graph has thickness at most `k`, with
`0 < K ≤ |V| = n`. -/
def WellFormed (k : ℕ) (i : DominatingSetInstance) : Prop :=
  DominatingSet.WellFormed i ∧ GraphThickness.GraphThicknessFeasible (withThickness k i) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- DOMINATING SET on graphs of thickness at most `k`, for the fixed `k`, as a decision problem
over bitstrings. -/
noncomputable def dominatingSetThicknessDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := DominatingSetInstance) x with
  | some i => decide (WellFormed k i ∧ DominatingSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.DominatingSetThickness
