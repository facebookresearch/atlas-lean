/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCutUnitDiskGraphsDefs
public import CSLibExt.Complexity.NPComplete.MinBisectionDefs

/-!
# MINIMUM BISECTION on unit disk graphs

The disk representation gives the vertex count. We reuse the bisection condition but not the
requirement that the count be even.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs

open MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs
  (MaxCutUnitDiskGraphsInstance toMaxCut)
open MetaMathlibExt.Complexity.NPComplete.MinBisection (MinBisectionFeasible)

open Classical in
/-- MINIMUM BISECTION on unit disk graphs as a decision problem over bitstrings. -/
noncomputable def minBisectionUnitDiskGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MaxCutUnitDiskGraphsInstance) x with
  | some i => decide (MaxCutUnitDiskGraphs.WellFormed i ∧ MinBisectionFeasible (toMaxCut i))
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs
