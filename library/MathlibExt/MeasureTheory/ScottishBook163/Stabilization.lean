/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.BaseEstimate
public import MathlibExt.MeasureTheory.ScottishBook163.Limit

/-!
# Stabilization of cheap marks

For any mark of weight less than `32`, membership in `limitFamily k` is equivalent to
membership in `stage k p` for almost every truncation `p` in the level ultrafilter.

## References

* [M. Talagrand, *Maharam's problem* (§4, (4.3)–(4.4))][talagrand2006maharam]
-/

@[expose] public section

open Filter

namespace MathlibExt.MeasureTheory.Talagrand

/-- Every non-base mark in a finite stage was introduced at one specific thinner layer. -/
theorem exists_layer_of_mem_stage {x : Mark Event} (hb : x ∉ baseFamily) (k p : ℕ)
    (hx : x ∈ stage k p) : ∃ r, k ≤ r ∧ r < p ∧ x ∈ thinFamily r (coverCost (stage (r + 1) p)) := by
  by_cases h : k < p
  · rw [stage_eq_union] at hx
    obtain hx | hx := hx
    · obtain ⟨r, hr, hrp, hm⟩ := exists_layer_of_mem_stage hb (k + 1) p hx
      exact ⟨r, Nat.le_of_lt hr, hrp, hm⟩
    · exact ⟨k, le_rfl, h, by simpa only [newMarks, ite_eq_left h] using hx⟩
  · have he : stage k p = baseFamily := by
      simp only [stage, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h), stages]
    exact (hb (he ▸ hx)).elim
termination_by p - k

/-- A fixed mark with price below `32` is in the limiting class if and only if it is in the
finite class at almost every truncation. -/
theorem cheap_mem_limitFamily_iff {x : Mark Event} {k : ℕ} (hw : x.weight < 32) :
    x ∈ limitFamily k ↔ ∀ᶠ p in levels.toFilter, x ∈ stage k p := by
  refine ⟨eventually_mem_stage, fun hx ↦ ?_⟩
  by_cases hb : x ∈ baseFamily
  · exact Or.inl hb
  have he : ∀ᶠ p in levels.toFilter, ∃ r : Fin x.indices.card, k ≤ r.val ∧ x ∈ newMarks r p := by
    refine hx.mono fun p hp ↦ ?_
    obtain ⟨r, hkr, hrp, hm⟩ := exists_layer_of_mem_stage hb k p hp
    exact ⟨⟨r, level_lt_card_of_cheap_thin hm hw⟩, hkr,
      by simpa only [newMarks, ite_eq_left hrp] using hm⟩
  obtain ⟨r, h⟩ := Ultrafilter.eventually_exists_iff.mp he
  obtain ⟨p, hkr, _⟩ := h.exists
  exact Or.inr (Set.mem_iUnion.mpr ⟨r.val, Set.mem_iUnion.mpr ⟨hkr, h.mono fun _ hp ↦ hp.2⟩⟩)

end MathlibExt.MeasureTheory.Talagrand
