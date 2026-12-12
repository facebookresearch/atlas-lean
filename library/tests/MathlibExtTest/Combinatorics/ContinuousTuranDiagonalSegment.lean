/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Measure.Real
import MathlibExt.Combinatorics.ContinuousTuran

open MetaMathlibExt MeasureTheory Set

/-! Regression checks for the continuous Turán number of a diagonal segment. -/

-- With a = 1, b = 2, n = 4 and t = -2, the line enters the square at x = 1.
-- The bottom rectangle covers the section up to x = 2, beyond the left rectangle's cutoff.
example :
    volume.real ((fun x : ℝ => (x, (2 : ℝ) * x + (-2))) ⁻¹'
      (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 4 ∪ Ioo 0 4 ×ˢ Ioo 0 2)) = 1 := by
  have h := diagonal_section_union_rectangles (k := 2) (a := 1) (n := 4)
    (by norm_num) (by norm_num) (by norm_num) (-2)
  norm_num at h
  rw [← preimage_union] at h
  rw [h, measureReal_def, Real.volume_Ioo]
  norm_num

-- When a = b = n = 2, the witness covers the entire open square. The line y = x + 1
-- exits at x = 1, so the limiting cutoff is the square's edge, not the length cap.
example :
    volume.real ((fun x : ℝ => (x, x + 1)) ⁻¹' (Ioo (0 : ℝ) 2 ×ˢ Ioo 0 2)) = 1 := by
  have h := diagonal_section_union_rectangles (k := 1) (a := 2) (n := 2)
    (by norm_num) le_rfl (by norm_num) 1
  norm_num at h
  rw [h, measureReal_def, Real.volume_Ioo]
  norm_num

-- Independently certify the lower bound 10 = 8 + 4 - 2 using two disjoint rectangles.
example : 10 ≤ opx 4 (segment ℝ ((0 : ℝ), (0 : ℝ)) (2, 1)) := by
  let A : Set (ℝ × ℝ) := Ioo (0 : ℝ) 2 ×ˢ Ioo 0 4
  let B : Set (ℝ × ℝ) := Ioo (0 : ℝ) 4 ×ˢ Ioo 0 1
  let P := segment ℝ ((0 : ℝ), (0 : ℝ)) (2, 1)
  have hO : IsOpen (A ∪ B) := (isOpen_Ioo.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo)
  have hQ : A ∪ B ⊆ Icc 0 4 ×ˢ Icc 0 4 :=
    union_subset
      (prod_mono (fun _ h => ⟨h.1.le, h.2.le.trans (by norm_num)⟩) Ioo_subset_Icc_self)
      (prod_mono Ioo_subset_Icc_self (fun _ h => ⟨h.1.le, h.2.le.trans (by norm_num)⟩))
  have hF : ¬ PointSetContainsPattern (A ∪ B) P := by
    rw [pointSetContainsPattern_iff_monotoneOn]
    rintro ⟨f, g, hf, hg, hmaps⟩
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ P := left_mem_segment ℝ _ _
    have h1 : ((2 : ℝ), (1 : ℝ)) ∈ P := right_mem_segment ℝ _ _
    have hf' : f 0 - 0 ≤ f 2 - 2 := hf (mem_image_of_mem Prod.fst h0)
      (mem_image_of_mem Prod.fst h1) (by norm_num)
    have hg' : g 0 - 0 ≤ g 1 - 1 := hg (mem_image_of_mem Prod.snd h0)
      (mem_image_of_mem Prod.snd h1) (by norm_num)
    have hlo : 0 < f 0 ∧ 0 < g 0 := by
      rcases hmaps h0 with h | h <;> exact ⟨h.1.1, h.2.1⟩
    rcases hmaps h1 with h | h
    · have : f 2 < 2 := h.1.2
      linarith [hlo.1]
    · have : g 1 < 1 := h.2.2
      linarith [hlo.2]
  let D : Set (ℝ × ℝ) := Ico (2 : ℝ) 4 ×ˢ Ioo 0 1
  have hAD : Disjoint A D := by
    rw [Set.disjoint_left]
    exact fun _ ha hd => (not_lt_of_ge hd.1.1) ha.1.2
  have hsub : A ∪ D ⊆ A ∪ B := by
    refine union_subset_union_right _ ?_
    exact prod_mono (fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1, h.2⟩) Subset.rfl
  have hfin : volume (A ∪ B) ≠ ⊤ :=
    measure_ne_top_of_subset hQ (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hvol : volume.real (A ∪ D) = 10 := by
    rw [measureReal_union hAD (measurableSet_Ico.prod measurableSet_Ioo)
      (measure_ne_top_of_subset subset_union_left hfin)
      (measure_ne_top_of_subset (subset_union_right.trans hsub) hfin)]
    norm_num [A, D, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ico]
  rw [← hvol]
  exact (measureReal_mono hsub hfin).trans ((opx_le_iff (opx_nonneg 4 _)).1 le_rfl hO hQ hF)

-- Client example: strict interior cutoff and full-width boundary in the same API.
example : opx 4 (segment ℝ ((0 : ℝ), (0 : ℝ)) (2, 1)) = 10 ∧
    opx 2 (segment ℝ ((0 : ℝ), (0 : ℝ)) (2, 1)) = 4 := by
  constructor
  · rw [opx_diagonal_segment (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [opx_diagonal_segment (by norm_num) (by norm_num) le_rfl (by norm_num)]
    norm_num
