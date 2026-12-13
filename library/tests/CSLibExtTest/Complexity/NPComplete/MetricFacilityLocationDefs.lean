/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MetricFacilityLocationDefs

namespace MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MetricFacilityLocationInstance) :
    metricFacilityLocationDec (bitEncode i) = true ↔
      WellFormed i ∧ MetricFacilityLocationFeasible i := by
  simp [metricFacilityLocationDec, bitDecode_bitEncode]

/-- One location, cost matrix `[[c]]`, the candidate `(0, f)`, demand `d`, and the bound `K`. -/
private abbrev oneLoc (c f d K : ℕ) : MetricFacilityLocationInstance := (1, [[c]], [(0, f)], [d], K)

/-- Building the only facility costs `1`. -/
private theorem oneLoc_feasible : MetricFacilityLocationFeasible (oneLoc 0 1 1 1) :=
  ⟨[(0, 1)], List.Sublist.refl _, [0], rfl, by decide, by decide⟩

/-- Every location must be served, so the facility costing `2` is built, over the bound `1`. -/
private theorem oneLoc_infeasible : ¬ MetricFacilityLocationFeasible (oneLoc 0 2 1 1) := by
  rintro ⟨F', hsub, a, -, hmem, hc⟩
  rcases List.sublist_singleton.mp hsub with rfl | rfl
  · simpa using hmem 0 (by decide)
  · simp at hc
    omega

/-- The decision problem accepts the encoding of `oneLoc 0 1 1 1`. -/
example : metricFacilityLocationDec (bitEncode (oneLoc 0 1 1 1)) = true := by
  have hw : WellFormed (oneLoc 0 1 1 1) := by unfold WellFormed cost; decide
  simp [metricFacilityLocationDec, bitDecode_bitEncode, hw, oneLoc_feasible]

/-- It rejects the encoding of the well-formed instance `oneLoc 0 2 1 1`. -/
example : WellFormed (oneLoc 0 2 1 1) ∧
    metricFacilityLocationDec (bitEncode (oneLoc 0 2 1 1)) = false := by
  refine ⟨by unfold WellFormed cost; decide, ?_⟩
  simp [metricFacilityLocationDec, bitDecode_bitEncode, oneLoc_infeasible]

/-- Malformed: the diagonal cost `5` is not `0`. With demand `0` the feasibility predicate alone
accepts the instance. -/
example : MetricFacilityLocationFeasible (oneLoc 5 1 0 1) ∧ ¬ WellFormed (oneLoc 5 1 0 1) ∧
    metricFacilityLocationDec (bitEncode (oneLoc 5 1 0 1)) = false := by
  have hw : ¬ WellFormed (oneLoc 5 1 0 1) := by unfold WellFormed cost; decide
  exact ⟨⟨[(0, 1)], List.Sublist.refl _, [0], rfl, by decide, by decide⟩, hw,
    by simp [metricFacilityLocationDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the triangle inequality fails, `c(0, 2) = 5 > c(0, 1) + c(1, 2) = 2`. -/
example : ¬ WellFormed ((3, [[0, 1, 5], [1, 0, 1], [5, 1, 0]], [(0, 1)], [1, 1, 1], 1) :
    MetricFacilityLocationInstance) := by
  unfold WellFormed cost; decide

/-- Convention: a missing cost entry reads as `0` (`getD`). -/
example : cost (oneLoc 0 1 1 1) 3 3 = 0 := rfl

/-- A lone continuation bit is a truncated instance encoding. -/
example : metricFacilityLocationDec [true] = false := by
  have h : bitDecode (α := MetricFacilityLocationInstance) [true] = none := rfl
  simp [metricFacilityLocationDec, h]

end MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation
