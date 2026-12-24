/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxBisectionPlanarDefs
public import CSLibExt.Complexity.NPComplete.MaxCutUnitDiskGraphsDefs
public import MathlibExt.Computability.Complexity

/-!
# Definitions moved from `MaxBisectionUnitDiskWanted`

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.MaxBisectionUnitDiskWanted` and the modules
importing it use, moved here from that module so that their proofs can import them from
`CSLibExt`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxBisectionUnitDisk

open MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs

/-- A bisection of the graph with at least `K` edges between its two sides. -/
def MaxBisectionUnitDiskFeasible (i : MaxCutUnitDiskGraphsInstance) : Prop :=
  MaxBisectionPlanar.MaxBisectionFeasible (toMaxCut i)

open Classical in
/-- MAXIMUM BISECTION on unit disk graphs as a decision problem over bitstrings. -/
noncomputable def maxBisectionUnitDiskDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MaxCutUnitDiskGraphsInstance) x with
  | some i => decide (MaxCutUnitDiskGraphs.WellFormed i ∧ MaxBisectionUnitDiskFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MaxBisectionUnitDisk
