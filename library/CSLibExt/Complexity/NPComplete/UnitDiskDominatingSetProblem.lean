/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitDiskDominatingSetDefs
public import MathlibExt.Combinatorics.SimpleGraph.Domination

/-!
# Dominating set in unit disk graphs

The common instance and solution predicate for unit disk and penny graphs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet

open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode)

/-- An instance: the points of `P` (pairs of rational coordinates) and the bound `K`. -/
abbrev UnitDiskDominatingSetInstance := List (RatCode × RatCode) × ℕ

/-- Well-formedness of an instance: all denominators are positive, the points are distinct (as
points of the plane), and `1 ≤ K ≤ |P|`. -/
def WellFormed (i : UnitDiskDominatingSetInstance) : Prop :=
  (∀ p ∈ i.1, 0 < p.1.2 ∧ 0 < p.2.2) ∧ (i.1.map fun p => (p.1.val, p.2.val)).Nodup ∧
    1 ≤ i.2 ∧ i.2 ≤ i.1.length

/-- The unit disk graph of `P` has a dominating set of at most `K` points. -/
def UnitDiskDominatingSetFeasible (i : UnitDiskDominatingSetInstance) : Prop :=
  ∃ D : Finset (Fin i.1.length), D.card ≤ i.2 ∧ (unitDiskGraph i.1).IsDominating ↑D

end MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet
