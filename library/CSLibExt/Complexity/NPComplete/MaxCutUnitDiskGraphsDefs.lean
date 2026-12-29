/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCutDefs
public import CSLibExt.Complexity.NPComplete.UnitDiskDominatingSetDefs
public import CSLibExt.Computability.Complexity.Karp.Color

/-!
# Definitions moved from `MaxCutUnitDiskGraphsWanted`

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.MaxCutUnitDiskGraphsWanted` and the modules
importing it use, moved here from that module so that their proofs can import them from
`CSLibExt`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs

open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet (unitDiskGraph)

/-- An instance: the disk centers (pairs of rational coordinates), the edge list of the graph,
and the bound `K`. -/
abbrev MaxCutUnitDiskGraphsInstance := List (RatCode × RatCode) × List (ℕ × ℕ) × ℕ

/-- The MAXIMUM CUT instance `(|P|, E, K)` of the graph. -/
def toMaxCut (i : MaxCutUnitDiskGraphsInstance) : MaxCut.MaxCutInstance :=
  (i.1.length, i.2.1, i.2.2)

/-- Well-formedness of an instance: positive denominators; distinct centers; a well-formed
MAXIMUM CUT instance on the vertices `0, ..., |P| - 1`; the edge list is the unit disk graph of
the centers; and `0 < K`. -/
def WellFormed (i : MaxCutUnitDiskGraphsInstance) : Prop :=
  (∀ p ∈ i.1, 0 < p.1.2 ∧ 0 < p.2.2) ∧ (i.1.map fun p => (p.1.val, p.2.val)).Nodup ∧
    MaxCut.WellFormed (toMaxCut i) ∧
    Cslib.Complexity.Karp.edgeGraph i.1.length i.2.1 = unitDiskGraph i.1 ∧ 0 < i.2.2

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs
