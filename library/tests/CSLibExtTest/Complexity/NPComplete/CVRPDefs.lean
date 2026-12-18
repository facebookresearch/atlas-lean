/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CVRPDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.CVRP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CVRPInstance) : cvrpDec (bitEncode i) = true ↔ WellFormed i ∧ CVRPFeasible i := by
  simp [cvrpDec, bitDecode_bitEncode]

/-- Distances between the customers `0`, `1` and the depot `2`. -/
private abbrev dist : List (List ℕ) := [[0, 1, 2], [1, 0, 2], [2, 2, 0]]

/-- Two customers of demand `1`, `m` vehicles of capacity `C`, and the length bound `K`. -/
private abbrev twoCustomers (m C K : ℕ) : CVRPInstance := (2, [1, 1], dist, m, C, K)

/-- `RouteLength` runs from the depot through the route and back: `2 + 1 + 2 = 5` either way
round, `2 + 2 = 4` for a single customer, `0` for the empty route, and a missing entry reads as
`0`. -/
example : RouteLength dist 2 [0, 1] = 5 ∧ RouteLength dist 2 [1, 0] = 5 ∧
    RouteLength dist 2 [0] = 4 ∧ RouteLength dist 2 [] = 0 ∧ RouteLength [] 2 [0, 1] = 0 := by
  decide

/-- Every instance with two customers and this distance matrix is well formed. -/
private theorem twoCustomers_wellFormed (m C K : ℕ) : WellFormed (twoCustomers m C K) :=
  ⟨rfl, rfl, by dsimp only; decide⟩

/-- One vehicle of capacity `2` serves both customers on a route of length `5`. -/
private theorem one_vehicle_feasible : CVRPFeasible (twoCustomers 1 2 5) := by
  refine ⟨[[0, 1]], by decide, by decide, fun c hc => ⟨[0, 1], by simp, ?_, by simp⟩, by decide,
    by decide⟩
  change c < 2 at hc
  interval_cases c <;> simp

/-- A route without repeats through both customers carries their demand `1 + 1`. -/
private theorem demand_ge_two (r : List ℕ) (hnd : r.Nodup) (h0 : 0 ∈ r) (h1 : 1 ∈ r) :
    2 ≤ (r.map fun c => ([1, 1] : List ℕ).getD c 0).sum := by
  rw [← List.sum_toFinset _ hnd]
  calc 2 = ∑ c ∈ ({0, 1} : Finset ℕ), ([1, 1] : List ℕ).getD c 0 := by decide
    _ ≤ _ := Finset.sum_le_sum_of_subset fun c hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simpa

/-- One vehicle of capacity `1` cannot serve both customers: they would share its one route,
of demand `2`. -/
private theorem one_vehicle_infeasible : ¬ CVRPFeasible (twoCustomers 1 1 9) := by
  rintro ⟨routes, hm, hroute, hcov, hcap, -⟩
  obtain ⟨r0, hr0, h0, -⟩ := hcov 0 (by decide)
  obtain ⟨r1, hr1, h1, -⟩ := hcov 1 (by decide)
  rcases routes with _ | ⟨r, _ | ⟨r', rs⟩⟩
  · simp at hr0
  · simp only [List.mem_singleton] at hr0 hr1
    rw [hr0] at h0
    rw [hr1] at h1
    have hc := hcap r (by simp)
    have := demand_ge_two r (hroute r (by simp)).1 h0 h1
    change (r.map fun c => ([1, 1] : List ℕ).getD c 0).sum ≤ 1 at hc
    omega
  · simp at hm

/-- Two vehicles of capacity `1` serve one customer each, at length `4 + 4 = 8`. -/
example : CVRPFeasible (twoCustomers 2 1 8) := by
  refine ⟨[[0], [1]], by decide, by decide, fun c hc => ?_, by decide, by decide⟩
  change c < 2 at hc
  interval_cases c
  · exact ⟨[0], by simp, by simp, by simp⟩
  · exact ⟨[1], by simp, by simp, by simp⟩

/-- A customer may not be split between two different routes. -/
example : ¬ (∀ c < 2, ∃ route ∈ [[0, 1], [1]], c ∈ route ∧
    ∀ route' ∈ [[0, 1], [1]], c ∈ route' → route' = route) := by
  intro h
  obtain ⟨r, hr, -, huniq⟩ := h 1 (by decide)
  have a := huniq [0, 1] (by simp) (by simp)
  have b := huniq [1] (by simp) (by simp)
  rw [← b] at a
  simp at a

/-- The decision problem accepts one vehicle of capacity `2` with the bound `5`. -/
example : cvrpDec (bitEncode (twoCustomers 1 2 5)) = true := by
  simp [cvrpDec, bitDecode_bitEncode, twoCustomers_wellFormed, one_vehicle_feasible]

/-- It rejects the well-formed instance with one vehicle of capacity `1`. -/
example : WellFormed (twoCustomers 1 1 9) ∧ cvrpDec (bitEncode (twoCustomers 1 1 9)) = false :=
  ⟨twoCustomers_wellFormed 1 1 9, by
    simp [cvrpDec, bitDecode_bitEncode, one_vehicle_infeasible]⟩

/-- Malformed but feasible: with the demand of customer `1` missing it reads as `0`, so one
vehicle of capacity `1` serves both; the decision problem rejects the instance only through
`WellFormed`. -/
example : CVRPFeasible (2, [1], dist, 1, 1, 5) ∧
    cvrpDec (bitEncode ((2, [1], dist, 1, 1, 5) : CVRPInstance)) = false := by
  have hw : ¬ WellFormed ((2, [1], dist, 1, 1, 5) : CVRPInstance) :=
    fun h => absurd h.1 (by decide)
  refine ⟨⟨[[0, 1]], by decide, by decide, fun c hc => ⟨[0, 1], by simp, ?_, by simp⟩, by decide,
    by decide⟩, by simp [cvrpDec, bitDecode_bitEncode, hw]⟩
  change c < 2 at hc
  interval_cases c <;> simp

/-- Malformed: a missing distance row, or a short row. -/
example : ¬ WellFormed ((2, [1, 1], [[0, 1, 2], [1, 0, 2]], 1, 2, 5) : CVRPInstance) ∧
    ¬ WellFormed ((2, [1, 1], [[0, 1, 2], [1, 0], [2, 2, 0]], 1, 2, 5) : CVRPInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cvrpDec [true] = false := by
  have h : bitDecode (α := CVRPInstance) [true] = none := rfl
  simp [cvrpDec, h]

end MetaMathlibExt.Complexity.NPComplete.CVRP
