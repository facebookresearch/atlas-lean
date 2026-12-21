/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

open Set MeasureTheory MetaMathlibExt

-- At the boundary c = n, the area of the square is an independent upper bound.
example : opx 2 (Icc (3 : ℝ) 5 ×ˢ ({7} : Set ℝ)) = 4 := by
  let P := Icc (3 : ℝ) 5 ×ˢ ({7} : Set ℝ)
  let R := Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 2
  have hp : ((3 : ℝ), (7 : ℝ)) ∈ P := by norm_num [P]
  have hq : ((5 : ℝ), (7 : ℝ)) ∈ P := by norm_num [P]
  have hfree : ¬ PointSetContainsPattern R P := by
    rw [pointSetContainsPattern_iff_monotoneOn]
    rintro ⟨f, g, hf, -, hfg⟩
    have hmono : f 3 - 3 ≤ f 5 - 5 := hf
      (mem_image_of_mem Prod.fst hp) (mem_image_of_mem Prod.fst hq) (by norm_num)
    have h₀ : 0 < f 3 := (hfg hp).1.1
    have h₁ : f 5 < 2 := (hfg hq).1.2
    linarith
  have harea : volume.real R = 4 := by
    rw [show R = Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 2 from rfl, measureReal_def,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    norm_num [← ENNReal.ofReal_mul]
  have hclosed : volume.real (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) = 4 := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num [← ENNReal.ofReal_mul]
  apply le_antisymm
  · apply (opx_le_iff (by norm_num : (0 : ℝ) ≤ 4)).2
    intro S _ hS _
    have hfinite : volume (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) ≠ ⊤ :=
      (isCompact_Icc.prod isCompact_Icc).measure_ne_top
    simpa only [hclosed] using measureReal_mono hS hfinite
  · rw [← harea]
    exact (opx_le_iff (opx_nonneg 2 P)).1 le_rfl (isOpen_Ioo.prod isOpen_Ioo)
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hfree

-- A length-zero segment is a singleton, even when it is not located in the square.
example : opx 2 (Icc (3 : ℝ) (3 + 0) ×ˢ ({7} : Set ℝ)) = 0 := by
  simpa using (osat_singleton_and_opx_singleton 2 (3, 7)).2

example : opx 3 (Icc (5 : ℝ) (5 + 2) ×ˢ ({-1} : Set ℝ)) = 6 := by
  convert opx_horizontal_segment (a := 5) (b := -1) (c := 2) (n := 3)
    (by norm_num) (by norm_num) using 1
  norm_num

-- A width-two open rectangle avoids the translated closed segment of length two.
private theorem width_two_rectangle_segment_free :
    ¬ PointSetContainsPattern (Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 3)
      (Icc (5 : ℝ) (5 + 2) ×ˢ ({-1} : Set ℝ)) := by
  rw [pointSetContainsPattern_iff_monotoneOn]
  rintro ⟨f, g, hf, -, hmem⟩
  have hp : ((5 : ℝ), (-1 : ℝ)) ∈ Icc (5 : ℝ) (5 + 2) ×ˢ ({-1} : Set ℝ) := by norm_num
  have hq : ((7 : ℝ), (-1 : ℝ)) ∈ Icc (5 : ℝ) (5 + 2) ×ˢ ({-1} : Set ℝ) := by norm_num
  have hgap : f 5 - 5 ≤ f 7 - 7 :=
    hf (mem_image_of_mem Prod.fst hp) (mem_image_of_mem Prod.fst hq) (by norm_num)
  have hlo : 0 < f 5 := (hmem hp).1.1
  have hhi : f 7 < 2 := (hmem hq).1.2
  linarith

-- Its section at height one has length exactly two, by the interval volume formula.
example : volume {x : ℝ | (x, (1 : ℝ)) ∈ Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 3} = 2 := by
  rw [show {x : ℝ | (x, (1 : ℝ)) ∈ Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 3} = Ioo 0 2 by
    ext x
    simp [show (1 : ℝ) ∈ Ioo 0 3 by norm_num], Real.volume_Ioo]
  norm_num

example : volume {x : ℝ | (x, (1 : ℝ)) ∈ Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 3} ≤
    ENNReal.ofReal 2 :=
  volume_section_le_of_segment_free (by norm_num) (isOpen_Ioo.prod isOpen_Ioo)
    (prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num)))
      Ioo_subset_Icc_self) width_two_rectangle_segment_free 1 (by norm_num)
