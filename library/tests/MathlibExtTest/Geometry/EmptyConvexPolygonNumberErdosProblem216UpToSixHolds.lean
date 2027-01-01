/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.EmptyConvexPolygonNumberErdosProblem216UpToSixHolds
import Mathlib.Tactic.FinCases

/-!
# Tests for empty convex polygons with at most six vertices

The theorem gives empty convex hexagons. The four points `(±1, ±1)` are an empty convex `4`-gon of
themselves, but not of the set with the centre added; three collinear points are not an empty convex
`3`-gon of themselves.
-/

open Finset

namespace MathlibExt.Geometry.EmptyConvexPolygonNumberErdosProblem216Wanted

/-- Every large enough point set in general position contains an empty convex hexagon. -/
example : ∃ N : ℕ, ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ s.card →
    EuclideanGeometry.NonTrilinear (s : Set (EuclideanSpace ℝ (Fin 2))) →
    ∃ t, IsEmptyConvexPolygon s t 6 :=
  emptyConvexPolygonNumberExistsUpToSix_holds 6 (by decide) le_rfl

private noncomputable def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

private theorem pt_inj {x y x' y' : ℝ} : pt x y = pt x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨by simpa [pt] using congrArg (· 0) h, by simpa [pt] using congrArg (· 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The vertices of a square with centre `0`. -/
private noncomputable def square : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {pt 1 1, pt 1 (-1), pt (-1) 1, pt (-1) (-1)}

private theorem mem_square {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ square ↔ ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ v = pt a b := by
  simp only [square, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨1, 1, by simp⟩, ⟨1, -1, by simp⟩, ⟨-1, 1, by simp⟩, ⟨-1, -1, by simp⟩]
  · rintro ⟨a, b, rfl | rfl, rfl | rfl, rfl⟩ <;> simp

private theorem card_square : square.card = 4 := by
  have h : (1 : ℝ) ≠ -1 := by norm_num
  rw [square, card_insert_of_notMem, card_insert_of_notMem, card_pair] <;>
    simp [pt_inj, h, h.symm]

/-- The square is an empty convex `4`-gon of its own vertices. -/
example : IsEmptyConvexPolygon square square 4 := by
  refine ⟨subset_rfl, card_square, fun p hp hm => ?_, fun p hp hm => ?_⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_square.mp hp
    have hC : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | a * v 0 + b * v 1 ≤ 0} := by
      intro u hu v hv r s hr hs _
      have hu' : a * u 0 + b * u 1 ≤ 0 := hu
      have hv' : a * v 0 + b * v 1 ≤ 0 := hv
      have : a * (r * u 0 + s * v 0) + b * (r * u 1 + s * v 1) ≤ 0 := by nlinarith
      simpa using this
    have h : a * pt a b 0 + b * pt a b 1 ≤ 0 := convexHull_min (fun v hv => by
      obtain ⟨hne, hv⟩ := mem_erase.mp hv
      obtain ⟨c, d, hc, hd, rfl⟩ := mem_square.mp hv
      rw [Ne, pt_inj] at hne
      have : a * c + b * d ≤ 0 := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
          rcases hd with rfl | rfl <;> first | exact absurd ⟨rfl, rfl⟩ hne | norm_num
      simpa [pt] using this) hC hm
    have : a * a + b * b ≤ 0 := by simpa [pt] using h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at this
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_square.mp hp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hm)
    have hq : pt (a + a * (ε / 2)) b ∈
        convexHull ℝ (square : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine hball ?_
      rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have h2 : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
      rcases ha with rfl | rfl <;> simpa [pt, Real.sqrt_sq_eq_abs, abs_of_pos hε] using h2
    have hC : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | a * v 0 ≤ 1} := by
      intro u hu v hv r s hr hs hrs
      have hu' : a * u 0 ≤ 1 := hu
      have hv' : a * v 0 ≤ 1 := hv
      have : a * (r * u 0 + s * v 0) ≤ 1 := by nlinarith
      simpa using this
    have h : a * pt (a + a * (ε / 2)) b 0 ≤ 1 :=
      convexHull_min (fun v hv => by
        obtain ⟨c, d, hc, hd, rfl⟩ := mem_square.mp hv
        have : a * c ≤ 1 := by
          rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num
        simpa [pt] using this) hC hq
    have : a * (a + a * (ε / 2)) ≤ 1 := by simpa [pt] using h
    rcases ha with rfl | rfl <;> linarith

/-- With the centre added, the square is no longer an empty `4`-gon. -/
example : ¬ IsEmptyConvexPolygon (insert (pt 0 0) square) square 4 := by
  rintro ⟨-, -, -, h⟩
  refine h _ (mem_insert_self _ _) (mem_interior.mpr ⟨Metric.ball (pt 0 0) 1, fun v hv => ?_,
    Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩)
  have hn : ‖v‖ < 1 := by
    have h0 : pt 0 0 = 0 := by ext i; fin_cases i <;> simp [pt]
    simpa [h0] using hv
  have hx := abs_le.mp ((PiLp.norm_apply_le v 0).trans hn.le)
  have hy := abs_le.mp ((PiLp.norm_apply_le v 1).trans hn.le)
  have hc := convex_convexHull ℝ (square : Set (EuclideanSpace ℝ (Fin 2)))
  have side {b : ℝ} (hb : b = 1 ∨ b = -1) :
      pt (v 0) b ∈ convexHull ℝ (square : Set (EuclideanSpace ℝ (Fin 2))) := by
    have h1 := subset_convexHull ℝ _ (mem_coe.mpr (mem_square.mpr ⟨1, b, Or.inl rfl, hb, rfl⟩))
    have h2 := subset_convexHull ℝ _ (mem_coe.mpr (mem_square.mpr ⟨-1, b, Or.inr rfl, hb, rfl⟩))
    have := hc h1 h2 (a := (1 + v 0) / 2) (b := (1 - v 0) / 2) (by linarith [hx.1])
      (by linarith [hx.2]) (by ring)
    convert this using 1
    ext i
    fin_cases i <;> simp [pt] <;> ring
  have := hc (side (Or.inl rfl)) (side (Or.inr rfl)) (a := (1 + v 1) / 2) (b := (1 - v 1) / 2)
    (by linarith [hy.1]) (by linarith [hy.2]) (by ring)
  convert this using 1
  ext i
  fin_cases i <;> simp [pt] <;> ring

/-- Three collinear points are not an empty convex `3`-gon of themselves. -/
example : ¬ IsEmptyConvexPolygon {pt 0 0, pt 1 0, pt 2 0} {pt 0 0, pt 1 0, pt 2 0} 3 := by
  rintro ⟨-, -, h, -⟩
  refine h (pt 1 0) (by simp) ?_
  have h1 : pt 0 0 ∈ (({pt 0 0, pt 1 0, pt 2 0} : Finset _).erase (pt 1 0)) := by
    simp [pt_inj]
  have h2 : pt 2 0 ∈ (({pt 0 0, pt 1 0, pt 2 0} : Finset _).erase (pt 1 0)) := by
    simp [pt_inj]
  have := convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_coe.mpr h1))
    (subset_convexHull ℝ _ (mem_coe.mpr h2)) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  convert this using 1
  ext i
  fin_cases i <;> simp [pt]

end MathlibExt.Geometry.EmptyConvexPolygonNumberErdosProblem216Wanted
