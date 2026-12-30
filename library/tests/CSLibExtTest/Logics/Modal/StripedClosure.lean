/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.StripedClosure

/-! # Tests for striped closure on a chain of three points -/

namespace Cslib.Modal.Spatiotemporal.Tests

open Topology.WithUpperSet

private abbrev Point := Topology.WithUpperSet (Fin 3)

private def left : Point := toUpperSet 0
private def middle : Point := toUpperSet 1
private def right : Point := toUpperSet 2

private def stripe : Set Point := {p | p ≠ middle}

private def chain : Model Bool ℕ Point where
  flow := Flow.ofLinearOrder ℕ
  nonemptySpace := ⟨left⟩
  valuation
    | true, t => if t ≤ 1 then stripe else ∅
    | false, t => if t = 1 then {right} else ∅

private theorem stable (i : ℕ) (hi : i ≤ 1) : chain.valuation true i = stripe := by
  simp [chain, hi]

/-- The two endpoints are both in the stripe. The intermediate point is outside. -/
example : left ∈ stripe ∧ right ∈ stripe ∧
    left ∈ chain.region (Term.stripedClosure true (.atom false)) 1 := by
  have hl : left ∈ stripe := by change (0 : Fin 3) ≠ 1; decide
  have hr : right ∈ stripe := by change (2 : Fin 3) ≠ 1; decide
  refine ⟨hl, hr, ?_⟩
  rw [chain.mem_region_stripedClosure_iff rfl true stripe 1 le_rfl stable _ 1 le_rfl]
  refine ⟨right, ⟨middle, ?_, ?_, fun h => h.mp hl rfl⟩, ?_⟩
  · change (0 : Fin 3) ≤ 1
    decide
  · change (1 : Fin 3) ≤ 2
    decide
  · exact Set.mem_singleton _

/-- From outside the stripe the path can end with a reflexive second edge. -/
example : middle ∈ chain.region (Term.stripedClosure true (.atom false)) 1 := by
  rw [chain.mem_region_stripedClosure_iff rfl true stripe 1 le_rfl stable _ 1 le_rfl]
  have hr : right ∈ stripe := by change (2 : Fin 3) ≠ 1; decide
  refine ⟨right, ⟨right, ?_, le_rfl, fun h => h.mpr hr rfl⟩, Set.mem_singleton _⟩
  change (1 : Fin 3) ≤ 2
  decide

/-- At the maximal point no first edge can change stripe. -/
example : right ∉ chain.region (Term.stripedClosure true (.atom false)) 1 := by
  rw [chain.mem_region_stripedClosure_iff rfl true stripe 1 le_rfl stable _ 1 le_rfl]
  rintro ⟨y, ⟨z, hz, _, hchange⟩, _⟩
  apply hchange
  have he : z = right := by
    change (2 : Fin 3) ≤ ofUpperSet z at hz
    exact ofUpperSet_inj.mp (le_antisymm (Fin.le_last _) hz)
  rw [he]

/-- At time zero the target atom is empty, even though the stripe is unchanged. -/
example : left ∉ chain.region (Term.stripedClosure true (.atom false)) 0 := by
  rw [chain.mem_region_stripedClosure_iff rfl true stripe 1 le_rfl stable _ 0 (by decide)]
  simp [Model.region, chain]

end Cslib.Modal.Spatiotemporal.Tests
