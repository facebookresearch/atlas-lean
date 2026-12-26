/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.PackingCovering

namespace MatroidPackingCoveringTest

open Matroid Set

private def onThree (b : Bool) : Matroid (Option Bool) :=
  uniqueBaseOn {some b, none} univ

private def packingPart : Set (Option Bool) := range some

private lemma covering_part : (onThree false).E \ packingPart = {none} := by
  ext x
  cases x <;> simp [onThree, packingPart]

private lemma packing_singleton (b : Bool) : ((onThree b) ↾ packingPart).Spanning {some b} := by
  apply IsBase.spanning
  rw [onThree, uniqueBaseOn_restrict (subset_univ _), uniqueBaseOn_isBase_iff inter_subset_right]
  ext x
  cases x <;> simp [packingPart]

private lemma covering_singleton (b : Bool) : ((onThree b).dual ↾ {none}).dual.Indep {none} := by
  rw [onThree, uniqueBaseOn_dual_eq, uniqueBaseOn_restrict sdiff_subset,
    uniqueBaseOn_dual_eq, uniqueBaseOn_indep_iff sdiff_subset]
  simp

-- Check directly that the two nonempty packing sets are disjoint and span their restrictions.
example : Disjoint ({some false} : Set (Option Bool)) {some true} ∧
    ((onThree false) ↾ packingPart).Spanning {some false} ∧
    ((onThree true) ↾ packingPart).Spanning {some true} :=
  ⟨by simp, packing_singleton false, packing_singleton true⟩

-- Check directly that the covering sets can coincide and still cover the retained part.
example : ¬ Disjoint ({none} : Set (Option Bool)) {none} ∧
    ({none} : Set (Option Bool)) ∪ {none} = (onThree false).E \ packingPart ∧
    ((onThree false).dual ↾ {none}).dual.Indep {none} ∧
    ((onThree true).dual ↾ {none}).dual.Indep {none} :=
  ⟨by simp, by rw [covering_part, union_self], covering_singleton false, covering_singleton true⟩

-- Client example: assemble the checked witnesses using the public API.
example : (onThree false).HasPackingCovering (onThree true) := by
  refine hasPackingCovering_iff.mpr ⟨by simp [onThree], packingPart, by simp [onThree],
    ⟨{some false}, {some true}, by simp, packing_singleton false, packing_singleton true⟩,
    {none}, {none}, ?_, ?_, ?_⟩
  · rw [covering_part, union_self]
  · rw [covering_part]
    exact covering_singleton false
  · rw [covering_part]
    exact covering_singleton true

-- The empty ground set is permitted even on an infinite ambient type.
example : (emptyOn ℕ).HasPackingCovering (emptyOn ℕ) := by
  refine hasPackingCovering_iff.mpr ⟨rfl, ∅, empty_subset _, ⟨∅, ∅, by simp, ?_, ?_⟩,
    ∅, ∅, by simp, by simp, by simp⟩ <;>
    simpa using (emptyOn ℕ).ground_spanning

-- The ground set itself can also be infinite: cover the whole free matroid on ℕ.
example : (freeOn (univ : Set ℕ)).HasPackingCovering (freeOn univ) := by
  refine hasPackingCovering_iff.mpr ⟨rfl, ∅, empty_subset _, ⟨∅, ∅, by simp, ?_, ?_⟩,
    univ, ∅, by simp, ?_, (Matroid.empty_indep _)⟩
  · simpa using (emptyOn ℕ).ground_spanning
  · simpa using (emptyOn ℕ).ground_spanning
  · simp

-- Equal ambient types are not enough: the actual ground sets must coincide.
example : ¬ (emptyOn ℕ).HasPackingCovering (loopyOn {0}) := by
  intro h
  have he : (∅ : Set ℕ) = {0} := (hasPackingCovering_iff.mp h).1
  have hzero : (0 : ℕ) ∈ ({0} : Set ℕ) := Set.mem_singleton _
  exact Set.notMem_empty 0 (he.symm ▸ hzero)

end MatroidPackingCoveringTest
