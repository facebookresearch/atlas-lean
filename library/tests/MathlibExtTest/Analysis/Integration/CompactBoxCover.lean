/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.CompactBoxCover
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open CompactBoxCover BoxIntegral Metric MeasureTheory Set

private abbrev Plane := Fin 2 → ℝ
private def square : Box (Fin 2) := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩

-- For an empty compact set the requirement that each selected cell meet it forces no cells.
example : ∃ (I : Box (Fin 2)) (π : Prepartition I), π.boxes = ∅ := by
  obtain ⟨I, π, -, hπ⟩ := exists_fine_prepartition (K := (∅ : Set Plane)) isCompact_empty
    isOpen_empty (Subset.rfl) (η := 1/10) (by norm_num)
  refine ⟨I, π, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro J hJ
  obtain ⟨x, -, hx⟩ := (hπ J hJ).1
  exact hx

-- The closed square, including all of its faces, is covered within its open unit neighbourhood.
example : ∃ s : Finset (Box (Fin 2)), Box.Icc square ⊆ ⋃ J ∈ s, Box.Icc J ∧
    (∀ J ∈ s, Box.Icc J ⊆ thickening 1 (Box.Icc square)) ∧ (s : Set (Box (Fin 2))).Pairwise
      (fun A B => Disjoint (interior (Box.Icc A)) (interior (Box.Icc B))) :=
  exists_closed_rectangle_cover square.isCompact_Icc isOpen_thickening
    (self_subset_thickening zero_lt_one _)

-- This is a positive-area approximation, not just a null-set cover.
example : ∃ (I : Box (Fin 2)) (π : Prepartition I), Box.Icc square ⊆ π.iUnion ∧
    (∑ J ∈ π.boxes, volume (Box.Icc J)) < 2 := by
  have hV : volume (Box.Icc square) < 2 := by
    rw [Box.Icc_def, Real.volume_Icc_pi]; norm_num [square]
  obtain ⟨I, π, h, -, hsum⟩ := exists_prepartition_volume_lt square.isCompact_Icc
    isOpen_univ (subset_univ _) hV
  exact ⟨I, π, h, hsum⟩
