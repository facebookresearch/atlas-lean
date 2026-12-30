/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Stages

/-!
# Transferring finite covers to the truncations

If the limiting cost of a clopen at level `k` is less than `r`, its cost at stage `(k,p)` is
less than `r` for almost every truncation `p` in the level ultrafilter. Any lower bound that
holds at almost every such stage is a lower bound on the limiting cost.

## References

* [M. Talagrand, *Maharam's problem* (§6, Lemma 6.1 and Corollary 6.2)][talagrand2006maharam]
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- A mark in a limiting class is present at almost every truncation. -/
theorem eventually_mem_stage {k : ℕ} {x : Mark Event} (hx : x ∈ limitFamily k) :
    ∀ᶠ p in levels.toFilter, x ∈ stage k p := by
  obtain hx | hx := hx
  · exact Eventually.of_forall fun p ↦ base_subset_stage k p hx
  · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hkr, hx⟩ := Set.mem_iUnion.mp hr
    refine hx.mono fun p hp ↦ stage_antitone p hkr ?_
    change x ∈ stage r p
    rw [stage_eq_union]
    exact Or.inr hp

/-- Strict upper bounds on the limiting price hold at almost every finite stage. -/
theorem eventually_stage_cost_lt {k : ℕ} {X : Event} {r : ℝ≥0∞} (h : limitCost k X < r) :
    ∀ᶠ p in levels.toFilter, coverCost (stage k p) X < r := by
  obtain ⟨F, hF, hw⟩ := coverCost_lt_iff.mp h
  have he := (eventually_all_finset F).mpr fun x hx ↦ eventually_mem_stage (hF.1 hx)
  exact he.mono fun _ hp ↦ (coverCost_le ⟨fun _ hx ↦ hp _ hx, hF.2⟩).trans_lt hw

/-- A lower bound that holds for almost every finite stage holds for the limiting cost. -/
theorem le_limitCost_of_eventually {k : ℕ} {X : Event} {r : ℝ≥0∞}
    (h : ∀ᶠ p in levels.toFilter, r ≤ coverCost (stage k p) X) : r ≤ limitCost k X := by
  by_contra! hlt
  obtain ⟨_, hl, hu⟩ := (h.and (eventually_stage_cost_lt hlt)).exists
  exact hu.not_ge hl

end MathlibExt.MeasureTheory.Talagrand
