/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.EllipseFocusDirectrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the focus–directrix property of an ellipse

The first focus is the origin, and the directrix is the line `x = -16/3`.
The eccentricity is `3/5`, so the other focus is `(6, 0)` and the major axis is `10`.
-/

open EuclideanGeometry
open scoped RealInnerProductSpace

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]
private def u : Plane := pt 1 0
private def f : Plane := pt 0 0
private def x : Plane := pt 3 4

private theorem hu : ‖u‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  norm_num [u, pt, Fin.sum_univ_two]

private theorem hfirst : dist x f = 5 := by
  rw [EuclideanSpace.dist_eq]
  norm_num [x, f, pt, Fin.sum_univ_two]
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]

-- The actual infimum distance to the affine directrix, not just the normal coordinate.
example : Metric.infDist x (ellipseDirectrix f u (16 / 3) : Set Plane) = 25 / 3 := by
  rw [infDist_ellipseDirectrix f x hu]
  norm_num [x, f, u, pt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, vsub_eq_sub]

private theorem hsemimajor : ellipseSemiMajor (3 / 5) (16 / 3) = 5 := by
  rw [ellipseSemiMajor_eq]
  norm_num

private theorem hother : ellipseOtherFocus f u (3 / 5) (16 / 3) = pt 6 0 := by
  rw [ellipseOtherFocus_eq_vadd, hsemimajor, show 2 * (3 / 5 : ℝ) * 5 = 6 by norm_num]
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [f, u, pt, vadd_eq_add]

private theorem hsecond : dist x (pt 6 0) = 5 := by
  rw [EuclideanSpace.dist_eq]
  norm_num [x, pt, Fin.sum_univ_two, Real.dist_eq]
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]

-- The focal interpretation yields the same ratio at an off-axis point.
example : dist x f = (3 / 5) * Metric.infDist x (ellipseDirectrix f u (16 / 3) : Set Plane) := by
  apply (ellipse_focus_directrix_iff f x hu (by norm_num) (by norm_num) (by norm_num)).2
  rw [hother, hsemimajor, hfirst, hsecond]
  norm_num

-- The focal separation is 6 and is strictly shorter than the major axis, 10.
example : dist f (ellipseOtherFocus f u (3 / 5) (16 / 3)) = 6 ∧
    dist f (ellipseOtherFocus f u (3 / 5) (16 / 3)) < 10 := by
  simpa only [hsemimajor, show (2 : ℝ) * 5 = 10 by norm_num,
    show (3 / 5 : ℝ) * 10 = 6 by norm_num] using
    dist_ellipseOtherFocus f hu (e := 3 / 5) (p := 16 / 3)
      (by norm_num) (by norm_num) (by norm_num)

-- Recover the directrix parameters and placement from two independently chosen foci.
example : ∃ n : Plane, ‖n‖ = 1 ∧ (6 : ℝ) • n = pt 6 0 -ᵥ f ∧
    ellipseDirectrix f n (16 / 3) =
      AffineSubspace.mk' ((-(25 / 3 : ℝ)) • n +ᵥ midpoint ℝ f (pt 6 0)) (ℝ ∙ n)ᗮ ∧
    dist x f = (3 / 5) * Metric.infDist x (ellipseDirectrix f n (16 / 3) : Set Plane) := by
  have hsep : dist f (pt 6 0) = 6 := by
    rw [EuclideanSpace.dist_eq]
    norm_num [f, pt, Fin.sum_univ_two, Real.dist_eq]
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
  have hne : f ≠ pt 6 0 := by
    intro h
    rw [h, dist_self] at hsep
    norm_num at hsep
  obtain ⟨n, hn, haxis, _, _, _, hline, h⟩ :=
    exists_ellipseDirectrix_of_foci f (pt 6 0) (a := 5) hne (by rw [hsep]; norm_num)
  rw [hsep] at haxis
  refine ⟨n, hn, haxis, ?_, ?_⟩
  · have hd : (5 : ℝ) ^ 2 / (6 / 2) = 25 / 3 := by norm_num
    have hp : (25 / 3 : ℝ) - 6 / 2 = 16 / 3 := by norm_num
    simpa only [hsep, hd, hp] using hline
  · have he : ((6 : ℝ) / 2) / 5 = 3 / 5 := by norm_num
    have hp : (5 : ℝ) ^ 2 / (6 / 2) - 6 / 2 = 16 / 3 := by norm_num
    simpa only [hsep, he, hp] using (h x).2 (by rw [hfirst, hsecond]; norm_num)

-- A line point belongs to the actual directrix, so its distance to it is zero.
example : dist (pt (-(16 / 3)) 0) f ≠
    (3 / 5) * Metric.infDist (pt (-(16 / 3)) 0) (ellipseDirectrix f u (16 / 3) : Set Plane) := by
  rw [infDist_ellipseDirectrix f _ hu, EuclideanSpace.dist_eq]
  norm_num [f, u, pt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, vsub_eq_sub]

-- The bundled statement: the point `(3, 4)` lies on the focus–directrix locus of the example.
example : x ∈ {X : Plane |
    dist X f = (3 / 5) * Metric.infDist X (ellipseDirectrix f u (16 / 3) : Set Plane)} := by
  rw [((ellipse_focus_directrix (E := Plane) (P := Plane)).1 f u (3 / 5) (16 / 3) hu
    (by norm_num) (by norm_num) (by norm_num)).2.1, Set.mem_ofPred_eq, hother, hfirst, hsecond,
    hsemimajor]
  norm_num

-- The eccentricity is the ratio of the focal separation to the major axis: `3/5 = 6/10`.
private theorem hfocal : dist f (pt 6 0) = 6 := by
  have h := ((ellipse_focus_directrix (E := Plane) (P := Plane)).1 f u (3 / 5) (16 / 3) hu
    (by norm_num) (by norm_num) (by norm_num)).2.2
  rw [hother, hsemimajor] at h
  linarith

-- The converse part for the foci `(0, 0)` and `(6, 0)` and major axis `10` gives back
-- eccentricity `3/5` and directrix distance `16/3`, and `(3, 4)` satisfies the property.
example : ∃ v : Plane, ‖v‖ = 1 ∧
    dist x f = (3 / 5) * Metric.infDist x (ellipseDirectrix f v (16 / 3) : Set Plane) := by
  have hne : f ≠ pt 6 0 := by
    intro h
    have := hfocal
    rw [h, dist_self] at this
    norm_num at this
  obtain ⟨v, hv, -, -, -, -, -, hiff⟩ :=
    (ellipse_focus_directrix (E := Plane) (P := Plane)).2 f (pt 6 0) 5 hne
      (by rw [hfocal]; norm_num)
  refine ⟨v, hv, ?_⟩
  have h := (hiff x).2 (by rw [hfirst, hsecond]; norm_num)
  simp only [hfocal] at h
  norm_num at h ⊢
  exact h
