/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.ContinuousTuranMonotonicity
import MathlibExt.Combinatorics.ContinuousTuranPlanarIncrement

open MetaMathlibExt

example {d : ℕ} (P : Set (Fin d → ℝ)) : Monotone (fun n => opxD d n P) :=
  fun _ _ hmn => opxD_mono_left P hmn

-- Both side lengths may be negative.
example (P : Set (Fin 3 → ℝ)) : opxD 3 (-2) P ≤ opxD 3 (-1) P :=
  opxD_mono_left P (by norm_num)

-- Dimension zero is allowed, including at the zero endpoint.
example (P : Set (Fin 0 → ℝ)) : opxD 0 (-1) P ≤ opxD 0 0 P :=
  opxD_mono_left P (by norm_num)

-- For the empty pattern, there are no admissible open sets in either cube.
example : opxD 3 1 ∅ ≤ opxD 3 2 ∅ :=
  opxD_mono_left ∅ (by norm_num)

-- A single point forbids every nonempty competitor in both squares, so both areas are zero.
example : opx 2 {(0, 0)} ≤ opx 3 {(0, 0)} ∧ opx 3 {(0, 0)} < opx 2 {(0, 0)} + 6 := by
  rw [(osat_singleton_and_opx_singleton 2 (0, 0)).2,
    (osat_singleton_and_opx_singleton 3 (0, 0)).2]
  norm_num

example (P : Set (ℝ × ℝ)) : opx 2 P ≤ opx 3 P ∧ opx 3 P < opx 2 P + 6 := by
  have h := opx_add_lt P (n := 2) (δ := 1) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

open Set MeasureTheory

-- A coordinate gap larger than the side length lets the whole open square avoid the pattern.
private theorem opx_two_eq_four_of_gap {P : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hp : p ∈ P) (hq : q ∈ P) (hgap : q.1 + 2 < p.1 ∨ q.2 + 2 < p.2) :
    opx 2 P = 4 := by
  let closedSquare : Set (ℝ × ℝ) := Icc 0 2 ×ˢ Icc 0 2
  let openSquare : Set (ℝ × ℝ) := Ioo 0 2 ×ˢ Ioo 0 2
  have hClosed : (volume closedSquare).toReal = 4 := by
    change (volume (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2)).toReal = 4
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    norm_num [Real.volume_Icc]
  have hOpen : (volume openSquare).toReal = 4 := by
    norm_num [openSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  have hle {S : Set (ℝ × ℝ)} (hS : S ⊆ closedSquare) : (volume S).toReal ≤ 4 :=
    hClosed ▸ measureReal_mono hS (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have avoids : ¬ PointSetContainsPattern openSquare P := by
    intro h
    obtain ⟨f, g, hf, hg, hmem⟩ := pointSetContainsPattern_iff_monotoneOn.mp h
    have hmp : f p.1 ∈ Ioo (0 : ℝ) 2 ∧ g p.2 ∈ Ioo (0 : ℝ) 2 := mem_prod.mp (hmem hp)
    have hmq : f q.1 ∈ Ioo (0 : ℝ) 2 ∧ g q.2 ∈ Ioo (0 : ℝ) 2 := mem_prod.mp (hmem hq)
    rcases hgap with hx | hy
    · have hx' := hf (mem_image_of_mem Prod.fst hq) (mem_image_of_mem Prod.fst hp) (by linarith)
      linarith [(mem_Ioo.mp hmp.1).2, (mem_Ioo.mp hmq.1).1]
    · have hy' := hg (mem_image_of_mem Prod.snd hq) (mem_image_of_mem Prod.snd hp) (by linarith)
      linarith [(mem_Ioo.mp hmp.2).2, (mem_Ioo.mp hmq.2).1]
  apply le_antisymm
  · exact (opx_le_iff (by norm_num)).2 fun _ _ hS _ => hle hS
  · rw [← hOpen]
    exact (opx_le_iff (opx_nonneg 2 P)).1 le_rfl (isOpen_Ioo.prod isOpen_Ioo)
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) avoids

-- The four concrete values are each computed without using invariance.
example :
    opx 2 ({(1, 2), (4, 2)} : Set (ℝ × ℝ)) = 4 ∧
    opx 2 ((fun p : ℝ × ℝ => (-p.2, p.1)) '' {(1, 2), (4, 2)}) = 4 ∧
    opx 2 ((fun p : ℝ × ℝ => (-p.1, p.2)) '' {(1, 2), (4, 2)}) = 4 ∧
    opx 2 ((fun p : ℝ × ℝ => (p.1, -p.2)) '' {(1, 2), (4, 2)}) = 4 := by
  simp only [image_insert_eq, image_singleton]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact opx_two_eq_four_of_gap (p := (4, 2)) (q := (1, 2)) (by simp) (by simp) (by norm_num)
  · exact opx_two_eq_four_of_gap (p := (-2, 4)) (q := (-2, 1)) (by simp) (by simp) (by norm_num)
  · exact opx_two_eq_four_of_gap (p := (-1, 2)) (q := (-4, 2)) (by simp) (by simp) (by norm_num)
  · exact opx_two_eq_four_of_gap (p := (4, -2)) (q := (1, -2)) (by simp) (by simp) (by norm_num)

-- A client can extract the quarter-turn equality from the public conjunction.
example :
    opx 2 ((fun p : ℝ × ℝ => (-p.2, p.1)) '' {(1, 2), (4, 2)}) =
      opx 2 ({(1, 2), (4, 2)} : Set (ℝ × ℝ)) :=
  (opx_rotate_reflect 2 {(1, 2), (4, 2)}).1

-- Near n = 1, the exact area for this segment is n/2 on both sides of 1.
example : ContinuousAt (fun n : ℝ => opx n (Icc 0 (1 / 2) ×ˢ ({0} : Set ℝ))) 1 := by
  have h : ContinuousAt (fun n : ℝ => (1 / 2 : ℝ) * n) 1 :=
    (continuous_const.mul continuous_id).continuousAt
  apply h.congr
  filter_upwards [lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with n hn
  symm
  simpa only [zero_add] using
    opx_horizontal_segment (a := 0) (b := 0) (c := 1 / 2) (by norm_num) hn.le

example : ContinuousWithinAt (fun n : ℝ => opx n (Icc 0 (1 / 2) ×ˢ ({0} : Set ℝ))) (Ioi 0) 1 :=
  opx_continuousOn _ 1 (by norm_num : (1 : ℝ) ∈ Ioi 0)

private def affineGraph : Set (ℝ × ℝ) := (fun t : ℝ => (t, 2 * t + 3)) '' Icc 0 2

-- The graph has horizontal span 2, so even a height-5 strip of width 2 cannot contain it.
example : ¬ PointSetContainsPattern (Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 5) affineGraph := by
  rw [pointSetContainsPattern_iff_monotoneOn]
  rintro ⟨f, g, hf, _, hmaps⟩
  have h0 : ((0 : ℝ), (3 : ℝ)) ∈ affineGraph := ⟨0, by norm_num, by norm_num⟩
  have h2 : ((2 : ℝ), (7 : ℝ)) ∈ affineGraph := ⟨2, by norm_num, by norm_num⟩
  have hgap : f 0 - 0 ≤ f 2 - 2 :=
    hf (mem_image_of_mem Prod.fst h0) (mem_image_of_mem Prod.fst h2) (by norm_num)
  have hlo : 0 < f 0 := (hmaps h0).1.1
  have hhi : f 2 < 2 := (hmaps h2).1.2
  linarith

-- At side length 5, translating the (2,4) diagonal gives the exact value 6·5 - 8 = 22.
example : opx 5 affineGraph = 22 := by
  let D := segment ℝ ((0 : ℝ), (0 : ℝ)) (2, 4)
  have hD : D = (fun u : ℝ => (2 * u, 4 * u)) '' Icc 0 1 := by
    rw [show D = _ from segment_eq_image ℝ _ _]
    congr 1
    funext u
    ext <;> simp [Prod.smul_mk, smul_eq_mul, mul_comm]
  have hGraph : affineGraph = (fun p => p + ((0 : ℝ), (3 : ℝ))) '' D := by
    rw [hD, image_image]
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      exact Prod.ext (by simp; ring) (by simp; ring)
    · rintro ⟨u, hu, rfl⟩
      refine ⟨2 * u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      exact Prod.ext (by simp) (by simp; ring)
  rw [hGraph, opx_translate]
  have h := opx_diagonal_segment (a := 2) (b := 4) (n := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

example : (fun n : ℝ => opx n affineGraph) =Θ[Filter.atTop] (fun n : ℝ => n) := by
  apply opx_increasing_graph_isTheta (a := 2) (b := 2) (by norm_num)
  · intro s _ t _ hst
    dsimp
    linarith
  · intro s _ t _ hst
    apply (div_le_iff₀ (sub_pos.mpr hst)).2
    linarith
