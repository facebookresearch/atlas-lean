/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCutUnitDiskGraphsDefs

/-!
# MAX CUT on unit disk graphs as a decision problem

The cut uses the listed edges. Well-formedness requires these edges to agree with the
unit disk graph of the supplied centers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutFeasible)

/-- A partition of the vertices with at least `K` edges between the two sets (the MAXIMUM CUT
question on `(|P|, E, K)`). -/
def MaxCutUnitDiskGraphsFeasible (i : MaxCutUnitDiskGraphsInstance) : Prop :=
  MaxCutFeasible (toMaxCut i)

open Classical in
/-- MAX CUT on unit disk graphs as a decision problem over bitstrings. -/
noncomputable def maxCutUnitDiskGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MaxCutUnitDiskGraphsInstance) x with
  | some i => decide (WellFormed i ∧ MaxCutUnitDiskGraphsFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs
