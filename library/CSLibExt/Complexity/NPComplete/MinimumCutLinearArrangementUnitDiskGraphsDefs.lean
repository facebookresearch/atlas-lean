/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementMemNP
public import CSLibExt.Complexity.NPComplete.UnitDiskDominatingSetDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# Definitions moved from `MinimumCutLinearArrangementUnitDiskGraphsWanted`

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphsWanted` use, moved here
from that module so that their proofs can import them from `CSLibExt`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphs

open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
  (MinimumCutLinearArrangementInstance MinimumCutLinearArrangementFeasible)
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet (unitDiskGraph)

/-- An instance: the disk centers (pairs of rational coordinates), the edge list of the graph,
and the bound `K`. -/
abbrev MinimumCutLinearArrangementUnitDiskGraphsInstance :=
  List (RatCode × RatCode) × List (ℕ × ℕ) × ℕ

/-- The MINIMUM CUT LINEAR ARRANGEMENT instance `(|P|, E, K)` of the graph. -/
def toMinimumCutLinearArrangement (i : MinimumCutLinearArrangementUnitDiskGraphsInstance) :
    MinimumCutLinearArrangementInstance :=
  (i.1.length, i.2.1, i.2.2)

/-- Well-formedness of an instance: positive denominators; distinct centers; a well-formed
MINIMUM CUT LINEAR ARRANGEMENT instance on the vertices `0, ..., |P| - 1`; and the edge list is
the unit disk graph of the centers. -/
def WellFormed (i : MinimumCutLinearArrangementUnitDiskGraphsInstance) : Prop :=
  (∀ p ∈ i.1, 0 < p.1.2 ∧ 0 < p.2.2) ∧ (i.1.map fun p => (p.1.val, p.2.val)).Nodup ∧
    MinimumCutLinearArrangement.WellFormed (toMinimumCutLinearArrangement i) ∧
    Cslib.Complexity.Karp.edgeGraph i.1.length i.2.1 = unitDiskGraph i.1

/-- The MINIMUM CUT LINEAR ARRANGEMENT question on `(|P|, E, K)` for the supplied edge list
`E`, which counts its entries; for a well-formed instance, `E` is the simple edge list of the unit
disk graph and this says its cutwidth is at most `K`. -/
def MinimumCutLinearArrangementUnitDiskGraphsFeasible
    (i : MinimumCutLinearArrangementUnitDiskGraphsInstance) : Prop :=
  MinimumCutLinearArrangementFeasible (toMinimumCutLinearArrangement i)

open Classical in
/-- MINIMUM CUT LINEAR ARRANGEMENT on unit disk graphs as a decision problem over bitstrings. -/
noncomputable def minimumCutLinearArrangementUnitDiskGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumCutLinearArrangementUnitDiskGraphsInstance) x with
  | some i => decide (WellFormed i ∧ MinimumCutLinearArrangementUnitDiskGraphsFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphs
