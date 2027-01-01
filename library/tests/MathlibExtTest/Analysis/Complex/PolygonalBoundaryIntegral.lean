/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.PolygonalBoundaryIntegral
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the oriented boundary integral of a closed polygonal set

* The closed unit square is a closed polygonal set, and its four edges taken counterclockwise,
  `0 → 1 → 1 + i → i → 0`, form a directed subdivision of its boundary.
* The oriented boundary integral of the constant `1` over the unit square is `0`, and that of the
  complex conjugate is `2 i`, twice `i` times the area of the square.
* An edge from `1` to `0` has the interior of the unit square on its right, so no directed
  subdivision of its boundary contains it.
-/

open Set Complex MathlibExt.Analysis.Complex

namespace MathlibExtTest.Analysis.Complex.PolygonalBoundaryIntegral

-- A horizontal segment at height `c` from `a` to `b > a`.
private theorem segment_horizontal (a b c : ℝ) (hab : a < b) :
    segment ℝ ((a : ℂ) + c * I) ((b : ℂ) + c * I) = Icc a b ×ℂ {c} := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  ext z
  rw [segment_eq_image', mem_image, mem_reProdIm, mem_Icc, mem_singleton_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> nlinarith
  · rintro ⟨⟨hza, hzb⟩, hzc⟩
    set t := (z.re - a) / (b - a) with ht
    refine ⟨t, ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, Complex.ext ?_ ?_⟩
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, real_smul, sub_re, zero_mul, sub_zero]
      rw [ht, div_mul_cancel₀ _ hba]
      ring
    · simp [hzc]

-- A vertical segment at abscissa `c` from `a i` to `b i` with `b > a`.
private theorem segment_vertical (a b c : ℝ) (hab : a < b) :
    segment ℝ ((c : ℂ) + a * I) ((c : ℂ) + b * I) = {c} ×ℂ Icc a b := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  ext z
  rw [segment_eq_image', mem_image, mem_reProdIm, mem_Icc, mem_singleton_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> nlinarith
  · rintro ⟨hzc, hza, hzb⟩
    set t := (z.im - a) / (b - a) with ht
    refine ⟨t, ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, Complex.ext ?_ ?_⟩
    · simp [hzc]
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, real_smul, sub_im, zero_mul]
      rw [ht, div_mul_cancel₀ _ hba]
      ring

-- The closed unit square `[0, 1] × [0, 1]`.
private abbrev unitSquare : Set ℂ := Icc 0 1 ×ℂ Icc 0 1

-- Its four edges, counterclockwise.
private noncomputable abbrev squareEdges : Finset (ℂ × ℂ) :=
  {(0, 1), (1, 1 + I), (1 + I, I), (I, 0)}

private theorem segment_bottom : segment ℝ (0 : ℂ) 1 = Icc 0 1 ×ℂ {0} := by
  convert segment_horizontal 0 1 0 zero_lt_one using 2 <;> simp

private theorem segment_right : segment ℝ (1 : ℂ) (1 + I) = {1} ×ℂ Icc 0 1 := by
  convert segment_vertical 0 1 1 zero_lt_one using 2 <;> simp

private theorem segment_top : segment ℝ (1 + I) I = Icc 0 1 ×ℂ {1} := by
  rw [segment_symm]
  convert segment_horizontal 0 1 1 zero_lt_one using 2 <;> simp

private theorem segment_left : segment ℝ I (0 : ℂ) = {0} ×ℂ Icc 0 1 := by
  rw [segment_symm]
  convert segment_vertical 0 1 0 zero_lt_one using 2 <;> simp

private theorem frontier_unitSquare :
    frontier unitSquare = ⋃ e ∈ squareEdges, segment ℝ e.1 e.2 := by
  rw [frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one]
  simp only [squareEdges, Finset.set_biUnion_insert, Finset.set_biUnion_singleton,
    segment_bottom, segment_right, segment_top, segment_left]
  ext z
  simp only [mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2⟩) <;> simp [h1, h2] at *
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2] at *

private theorem unitSquare_polygonal : IsClosedPolygonalSet unitSquare := by
  refine ⟨isClosed_Icc.reProdIm isClosed_Icc, ?_, ?_, squareEdges, frontier_unitSquare⟩
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
    rw [mem_reProdIm, mem_Icc, mem_Icc] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im z
      _ ≤ 2 := by rw [abs_of_nonneg hz.1.1, abs_of_nonneg hz.2.1]; linarith [hz.1.2, hz.2.2]
  · rw [interior_reProdIm, interior_Icc, closure_reProdIm, closure_Ioo zero_ne_one]

private theorem squareEdges_subdivision : IsDirectedEdgeSubdivision unitSquare squareEdges := by
  refine ⟨?_, frontier_unitSquare, ?_, ?_⟩
  · simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton]
    rintro e (rfl | rfl | rfl | rfl) <;> simp [Complex.ext_iff]
  · simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton]
    rintro e he e' he' hne
    rcases he with rfl | rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl <;>
      (try exact absurd rfl hne) <;>
      simp only [segment_bottom, segment_right, segment_top, segment_left] <;>
      rintro z ⟨h1, h2⟩ <;>
      simp only [mem_reProdIm, mem_Icc, mem_singleton_iff] at h1 h2 <;>
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, Complex.ext_iff, zero_re,
        zero_im, one_re, one_im, add_re, add_im, I_re, I_im] <;>
      first
        | (exfalso; linarith)
        | (constructor <;> first
            | (left; constructor <;> linarith)
            | (right; constructor <;> linarith))
  · simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton]
    rintro e (rfl | rfl | rfl | rfl) <;> refine ⟨1, one_pos, fun z hz _ => ?_⟩ <;>
      rw [interior_reProdIm, interior_Icc, mem_reProdIm, mem_Ioo, mem_Ioo] at hz <;>
      simp [Complex.div_im, Complex.normSq_apply] <;>
      linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]

example : IsOrientedBoundaryIntegral unitSquare (fun _ => 1) 0 := by
  refine ⟨unitSquare_polygonal, continuousOn_const, squareEdges, squareEdges_subdivision, ?_⟩
  rw [directedEdgeSum, Finset.sum_insert (by simp [Prod.ext_iff, Complex.ext_iff]),
    Finset.sum_insert (by simp [Prod.ext_iff, Complex.ext_iff]),
    Finset.sum_insert (by simp [Prod.ext_iff, Complex.ext_iff]), Finset.sum_singleton]
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, one_smul]
  ring

-- The integral of the complex conjugate along the edge from `a` to `b`.
private theorem integral_conj_edge (a b : ℂ) :
    ∫ t in (0 : ℝ)..1, (starRingEnd ℂ) (a + t * (b - a)) * (b - a) =
      ((starRingEnd ℂ) a + (starRingEnd ℂ) (b - a) / 2) * (b - a) := by
  have h : ∀ t : ℝ, (starRingEnd ℂ) (a + t * (b - a)) * (b - a) =
      (t : ℂ) * ((starRingEnd ℂ) (b - a) * (b - a)) + (starRingEnd ℂ) a * (b - a) := by
    intro t
    simp only [map_add, map_mul, conj_ofReal]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, integral_id, intervalIntegral.integral_const]
  · simp only [sub_zero, one_smul]
    push_cast
    ring
  · exact (continuous_ofReal.mul continuous_const).intervalIntegrable _ _
  · exact intervalIntegrable_const

example : IsOrientedBoundaryIntegral unitSquare (starRingEnd ℂ) (2 * I) := by
  refine ⟨unitSquare_polygonal, Complex.continuous_conj.continuousOn, squareEdges,
    squareEdges_subdivision, ?_⟩
  rw [directedEdgeSum, Finset.sum_insert (by simp [Prod.ext_iff, Complex.ext_iff]),
    Finset.sum_insert (by simp [Prod.ext_iff, Complex.ext_iff]),
    Finset.sum_insert (by simp [Prod.ext_iff, Complex.ext_iff]), Finset.sum_singleton]
  simp only [integral_conj_edge]
  apply Complex.ext <;> simp <;> norm_num

example (E : Finset (ℂ × ℂ)) (hE : ((1 : ℂ), (0 : ℂ)) ∈ E) :
    ¬ IsDirectedEdgeSubdivision unitSquare E := by
  rintro ⟨-, -, -, hleft⟩
  obtain ⟨ε, hε, h⟩ := hleft _ hE
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hz : ((1 / 2 : ℝ) : ℂ) + δ * I ∈ interior unitSquare := by
    rw [interior_reProdIm, interior_Icc, mem_reProdIm, mem_Ioo, mem_Ioo]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    exact ⟨⟨by norm_num, by norm_num⟩, hδ0, by linarith⟩
  have hd : dist (((1 / 2 : ℝ) : ℂ) + δ * I) (midpoint ℝ (1 : ℂ) 0) < ε := by
    rw [midpoint_eq_smul_add, dist_eq_norm]
    have : ((1 / 2 : ℝ) : ℂ) + δ * I - (⅟2 : ℝ) • ((1 : ℂ) + 0) = δ * I := by
      rw [invOf_eq_inv, Complex.real_smul]
      push_cast
      ring
    rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
    exact hδε
  have := h _ hz hd
  simp [Complex.div_im, Complex.normSq_apply] at this
  linarith

end MathlibExtTest.Analysis.Complex.PolygonalBoundaryIntegral
