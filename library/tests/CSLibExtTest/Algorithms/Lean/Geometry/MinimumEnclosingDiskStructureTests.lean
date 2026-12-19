/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.MinimumEnclosingDiskStructure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the structure of the minimum enclosing disk

The unit disk is the minimum enclosing disk of two antipodal points (first case), of the vertices of
a right triangle inscribed in it, whose hypotenuse is a diameter, and of an equilateral triangle
inscribed in it (second case). For the right triangle, the theorem bounds the arc between the ends
of the hypotenuse by `π`, and that arc has angle exactly `π`, so the bound is attained. For the
equilateral triangle, the count under the general-position hypothesis gives three boundary
points. -/

namespace Cslib.Algorithms.Lean.Geometry

open Finset Real
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private def unitDisk : EnclosingDisk := ⟨point 0 0, 1, zero_le_one⟩

private theorem point_ne {x y a b : ℝ} (h : x ≠ a ∨ y ≠ b) : point x y ≠ point a b := by
  intro hp
  have h0 := congrArg (fun v : Plane => v 0) hp
  have h1 := congrArg (fun v : Plane => v 1) hp
  simp only [point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  tauto

private theorem dist_center_sq (x y : ℝ) :
    dist (point x y) unitDisk.center ^ 2 = x ^ 2 + y ^ 2 := by
  simp [unitDisk, point, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

private theorem dist_center {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    dist (point x y) unitDisk.center = unitDisk.radius :=
  (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [dist_center_sq, h]; simp)

private theorem dist_center_le {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    dist (point x y) unitDisk.center ≤ unitDisk.radius :=
  (sq_le_sq₀ dist_nonneg zero_le_one).mp (by rw [dist_center_sq]; simpa [unitDisk] using h)

private theorem inner_point (x y : ℝ) (u : Plane) :
    ⟪point x y - unitDisk.center, u⟫ = x * u 0 + y * u 1 := by
  simp [unitDisk, point, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

private theorem arg_point (x y : ℝ) :
    Complex.arg ⟨(point x y - unitDisk.center) 0, (point x y - unitDisk.center) 1⟩ =
      Complex.arg ⟨x, y⟩ := by
  simp [unitDisk, point]

-- A finite set in the unit disk with two antipodal points on its boundary circle has the unit
-- disk as its minimum enclosing disk.
private theorem isMinimum_of_antipodal {S : Finset Plane}
    (hS : ∀ s ∈ S, dist s unitDisk.center ≤ unitDisk.radius) {x y : ℝ}
    (hxy : x ^ 2 + y ^ 2 = 1) (h₁ : point x y ∈ S) (h₂ : point (-x) (-y) ∈ S) :
    unitDisk.IsMinimum S ∅ := by
  refine (EnclosingDisk.isMinimum_iff_halfplanes ⟨_, h₁⟩).2 ⟨⟨hS, by simp⟩, fun u => ?_⟩
  rcases le_total (x * u 0 + y * u 1) 0 with h | h
  · exact ⟨_, h₁, dist_center hxy, by rw [inner_point]; exact h⟩
  · refine ⟨_, h₂, dist_center (by rw [neg_sq, neg_sq]; exact hxy), ?_⟩
    rw [inner_point]
    linarith

/-! ### Two points -/

private noncomputable def pair : Finset Plane := {point 1 0, point (-1) 0}

private theorem pair_isMinimum : unitDisk.IsMinimum pair ∅ := by
  refine isMinimum_of_antipodal (x := 1) (y := 0) ?_ (by norm_num) (by simp [pair])
    (by simp [pair])
  intro s hs
  simp only [pair, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl <;> exact dist_center_le (by norm_num)

/-- Two points are the two boundary points of their minimum enclosing disk, diametrically
opposite. -/
example : ∃ p q, p ≠ q ∧ {x ∈ pair | dist x unitDisk.center = unitDisk.radius} = {p, q} ∧
    midpoint ℝ p q = unitDisk.center := by
  have hcard : #pair = 2 := card_pair (point_ne (Or.inl (by norm_num)))
  rcases pair_isMinimum.boundary_structure (by omega)
      (fun s hs h4 => by have := card_le_card hs; omega) with h | ⟨h3, -⟩
  · exact h
  · have := card_filter_le pair (fun x => dist x unitDisk.center = unitDisk.radius)
    omega

/-! ### A right triangle -/

private noncomputable def rightTriangle : Finset Plane := {point 1 0, point (-1) 0, point 0 1}

private theorem rightTriangle_isMinimum : unitDisk.IsMinimum rightTriangle ∅ := by
  refine isMinimum_of_antipodal (x := 1) (y := 0) ?_ (by norm_num) (by simp [rightTriangle])
    (by simp [rightTriangle])
  intro s hs
  simp only [rightTriangle, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> exact dist_center_le (by norm_num)

/-- The vertices of a right triangle lie on the boundary circle of their minimum enclosing disk, so
the theorem is in its second case. It bounds by `π` the arc from one end of the hypotenuse,
`(-1, 0)`, to the next vertex counterclockwise, the other end `(1, 0)`. That arc crosses the jump of
`Complex.arg` at `π` and has angle exactly `π`, so the bound is attained. -/
example :
    let arc (p q : Plane) : ℝ := toIcoMod two_pi_pos 0
      (Complex.arg ⟨(q - unitDisk.center) 0, (q - unitDisk.center) 1⟩ -
        Complex.arg ⟨(p - unitDisk.center) 0, (p - unitDisk.center) 1⟩)
    arc (point (-1) 0) (point 1 0) ≤ π ∧ arc (point (-1) 0) (point 1 0) = π := by
  intro arc
  have hmem {x y : ℝ} (h : point x y ∈ rightTriangle) (hxy : x ^ 2 + y ^ 2 = 1) :
      point x y ∈ {x ∈ rightTriangle | dist x unitDisk.center = unitDisk.radius} :=
    mem_filter.mpr ⟨h, dist_center hxy⟩
  have h₁ := hmem (x := 1) (y := 0) (by simp [rightTriangle]) (by norm_num)
  have h₂ := hmem (x := -1) (y := 0) (by simp [rightTriangle]) (by norm_num)
  have h₃ := hmem (x := 0) (y := 1) (by simp [rightTriangle]) (by norm_num)
  have hne₁ : point 1 0 ≠ point (-1) 0 := point_ne (Or.inl (by norm_num))
  have hne₂ : point 1 0 ≠ point 0 1 := point_ne (Or.inl (by norm_num))
  have hne₃ : point (-1) 0 ≠ point 0 1 := point_ne (Or.inl (by norm_num))
  have hcard : #rightTriangle = 3 := by
    rw [rightTriangle, card_insert_of_notMem (by simp [hne₁, hne₂]), card_pair hne₃]
  -- All three vertices lie on the boundary circle.
  have h3 : 3 ≤ #{x ∈ rightTriangle | dist x unitDisk.center = unitDisk.radius} := by
    refine hcard ▸ card_le_card fun x hx => ?_
    simp only [rightTriangle, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hone : (⟨1, 0⟩ : ℂ) = 1 := Complex.ext (by simp) (by simp)
  have hneg : (⟨-1, 0⟩ : ℂ) = -1 := Complex.ext (by simp) (by simp)
  have hI : (⟨0, 1⟩ : ℂ) = Complex.I := Complex.ext (by simp) (by simp)
  have harc : arc (point (-1) 0) (point 1 0) = π := by
    simp only [arc, arg_point, hone, hneg, Complex.arg_one, Complex.arg_neg_one]
    exact (toIcoMod_eq_iff two_pi_pos).2 ⟨⟨pi_pos.le, by linarith [pi_pos]⟩, -1, by simp; ring⟩
  have harc' : arc (point (-1) 0) (point 0 1) = 3 * π / 2 := by
    simp only [arc, arg_point, hI, hneg, Complex.arg_I, Complex.arg_neg_one]
    refine (toIcoMod_eq_iff two_pi_pos).2 ⟨⟨by positivity, by linarith [pi_pos]⟩, -1, ?_⟩
    simp only [Int.reduceNeg, neg_smul, one_smul]
    ring
  rcases rightTriangle_isMinimum.boundary_structure (by omega)
      (fun s hs h4 => by have := card_le_card hs; omega) with ⟨p, q, -, hT, -⟩ | ⟨-, h⟩
  · -- Three boundary points are not two.
    rw [hT] at h3
    have := card_le_two (a := p) (b := q)
    omega
  · -- `(1, 0)` is the next vertex after `(-1, 0)`: the third vertex is at angle `3π / 2`.
    refine ⟨h _ h₂ _ h₁ hne₁ fun t ht htp => ?_, harc⟩
    have ht' := (mem_filter.mp ht).1
    simp only [rightTriangle, mem_insert, mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    · exact le_rfl
    · exact absurd rfl htp
    · change arc _ _ ≤ arc _ _
      rw [harc, harc']
      linarith [pi_pos]

/-! ### An equilateral triangle -/

private noncomputable def equilateral : Finset Plane :=
  {point 1 0, point (-1 / 2) (√3 / 2), point (-1 / 2) (-(√3 / 2))}

private theorem sqrt_three_sq : (√3 / 2) ^ 2 = 3 / 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private theorem equilateral_on_circle :
    ∀ s ∈ equilateral, dist s unitDisk.center = unitDisk.radius := by
  intro s hs
  simp only [equilateral, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact dist_center (by norm_num)
  · exact dist_center (by rw [sqrt_three_sq]; norm_num)
  · exact dist_center (by rw [neg_sq, sqrt_three_sq]; norm_num)

private theorem equilateral_boundary :
    {x ∈ equilateral | dist x unitDisk.center = unitDisk.radius} = equilateral :=
  filter_true_of_mem equilateral_on_circle

private theorem equilateral_card : #equilateral = 3 := by
  have hne₁ : point 1 0 ≠ point (-1 / 2) (√3 / 2) := point_ne (Or.inl (by norm_num))
  have hne₂ : point 1 0 ≠ point (-1 / 2) (-(√3 / 2)) := point_ne (Or.inl (by norm_num))
  have hne₃ : point (-1 / 2) (√3 / 2) ≠ point (-1 / 2) (-(√3 / 2)) :=
    point_ne (Or.inr (by have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3); linarith))
  rw [equilateral, card_insert_of_notMem (by simp [hne₁, hne₂]), card_pair hne₃]

private theorem equilateral_isMinimum : unitDisk.IsMinimum equilateral ∅ := by
  have hS := equilateral_on_circle
  refine (EnclosingDisk.isMinimum_iff_halfplanes ⟨point 1 0, by simp [equilateral]⟩).2
    ⟨⟨fun s hs => (hS s hs).le, by simp⟩, fun u => ?_⟩
  -- The three vertices sum to the centre, so their inner products with `u` sum to zero.
  by_cases h₁ : u 0 ≤ 0
  · refine ⟨point 1 0, by simp [equilateral], hS _ (by simp [equilateral]), ?_⟩
    rw [inner_point]
    linarith
  by_cases h₂ : -1 / 2 * u 0 + √3 / 2 * u 1 ≤ 0
  · refine ⟨point (-1 / 2) (√3 / 2), by simp [equilateral], hS _ (by simp [equilateral]), ?_⟩
    rw [inner_point]
    exact h₂
  refine ⟨point (-1 / 2) (-(√3 / 2)), by simp [equilateral], hS _ (by simp [equilateral]), ?_⟩
  rw [inner_point]
  linarith

/-- The vertices of an equilateral triangle all lie on the boundary circle of their minimum
enclosing disk, so the theorem gives the second case: they cut the circle into arcs of angle at
most `π`. -/
example :
    let T := {x ∈ equilateral | dist x unitDisk.center = unitDisk.radius}
    let arc (p q : Plane) : ℝ := toIcoMod two_pi_pos 0
      (Complex.arg ⟨(q - unitDisk.center) 0, (q - unitDisk.center) 1⟩ -
        Complex.arg ⟨(p - unitDisk.center) 0, (p - unitDisk.center) 1⟩)
    ∀ p ∈ T, ∀ q ∈ T, q ≠ p → (∀ t ∈ T, t ≠ p → arc p q ≤ arc p t) → arc p q ≤ π := by
  have hcard := equilateral_card
  rcases equilateral_isMinimum.boundary_structure (by omega)
      (fun s hs h4 => by have := card_le_card hs; omega) with ⟨p, q, -, hT, -⟩ | ⟨-, h⟩
  · -- The boundary has the three vertices, not two points.
    have h2 := card_le_two (a := p) (b := q)
    rw [← hT, equilateral_boundary, hcard] at h2
    omega
  · exact h

/-- No four of the three vertices of an equilateral triangle lie on a common circle, vacuously, so
the boundary circle of their minimum enclosing disk carries exactly two or exactly three of them;
since all three lie on it, it carries three. -/
example : #{x ∈ equilateral | dist x unitDisk.center = unitDisk.radius} = 3 := by
  have hcard := equilateral_card
  rcases equilateral_isMinimum.card_boundary_eq_two_or_three (by omega)
      (fun s hs h4 => by have := card_le_card hs; omega) with h | h
  · rw [equilateral_boundary, hcard] at h
    omega
  · exact h

end Cslib.Algorithms.Lean.Geometry
