/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.RationalSelectorSubsets

open MeasureTheory Set
open scoped ENNReal

-- A singleton is a partial selector: the nullity theorem does not require meeting every coset.
example {B : Set ℝ} (hB : B ⊆ {Real.pi}) (hm : NullMeasurableSet B volume) : volume B = 0 := by
  exact volume_eq_zero_of_subset_rational_selector (V := {Real.pi})
    (fun x hx y hy _ _ ↦ (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm) hB hm

-- Inside the open unit interval the forward direction gives a non-Lebesgue-measurable subset.
example : ∃ V ⊆ Ioo (0 : ℝ) 1, ¬NullMeasurableSet V volume := by
  have hp : 0 < volume (Ioo (0 : ℝ) 1) := by simp
  obtain ⟨V, hV, hn, _⟩ := (volume_pos_iff_exists_nonmeasurable_rational_selector _).mp hp
  exact ⟨V, hV, hn⟩

-- The cover and difference condition together give exactly one representative for each x.
example (A : Set ℝ) (hA : 0 < volume A) : ∃ V ⊆ A, ¬NullMeasurableSet V volume ∧
    ∀ x ∈ A, ∃! v : ℝ, v ∈ V ∧ ∃ q : ℚ, v = x + (q : ℝ) := by
  obtain ⟨V, hV, hn, hdiff, hcover⟩ := (volume_pos_iff_exists_nonmeasurable_rational_selector A).mp hA
  refine ⟨V, hV, hn, fun x hx ↦ ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover hx)
  refine ⟨x + (q : ℝ), ⟨hq, q, rfl⟩, ?_⟩
  rintro v ⟨hv, p, rfl⟩
  apply hdiff _ hv _ hq (p - q)
  rw [Rat.cast_sub, add_sub_add_left_eq_sub]

-- In the reverse direction a singleton cannot contain a nonmeasurable selector, even though
-- it has a representative of every coset it meets.
example : ¬∃ V ⊆ ({0} : Set ℝ), ¬NullMeasurableSet V volume ∧
    (∀ x ∈ V, ∀ y ∈ V, ∀ q : ℚ, x - y = q → x = y) ∧
    {0} ⊆ ⋃ q : ℚ, (fun x : ℝ ↦ x + (q : ℝ)) ⁻¹' V := by
  intro h
  have hp := (volume_pos_iff_exists_nonmeasurable_rational_selector ({0} : Set ℝ)).mpr h
  simp at hp
