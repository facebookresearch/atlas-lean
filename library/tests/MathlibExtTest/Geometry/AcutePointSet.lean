/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.AcutePointSet

/-!
# Tests for acute point sets

- The empty set is acute.
- The three points `(1, 0)`, `(0, 0)` and `(0, 1)` of `ℝ²` are not acute: they make a right angle
  at the origin.
- The three standard basis vectors of `ℝ³` are acute: at each vertex of the triangle they span,
  the two edge vectors have inner product `1 > 0`, so the angle is less than `π / 2`.
-/

namespace MathlibExtTest.Geometry.AcutePointSet

open EuclideanGeometry

example {d : ℕ} : IsAcuteSet (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  unfold IsAcuteSet
  intro x hx
  simp at hx

example :
    ¬ IsAcuteSet ({!₂[(1 : ℝ), 0], 0, !₂[(0 : ℝ), 1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  unfold IsAcuteSet at h
  have hlt := h !₂[(1 : ℝ), 0] (by simp) 0 (by simp) !₂[(0 : ℝ), 1] (by simp)
    (fun h => by simpa using congrArg (· 0) h)
    (fun h => by simpa using congrArg (· 1) h)
    (fun h => by simpa using congrArg (· 0) h)
  have hright : ∠ !₂[(1 : ℝ), 0] 0 !₂[(0 : ℝ), 1] = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  exact lt_irrefl _ (hright ▸ hlt)

-- An angle whose edge vectors have positive inner product is less than a right angle.
private theorem angle_lt_pi_div_two_of_inner_pos {x y z : EuclideanSpace ℝ (Fin 3)}
    (h : 0 < inner ℝ (x - y) (z - y)) : ∠ x y z < Real.pi / 2 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  exact lt_of_not_ge fun h' =>
    (not_le.mpr h) (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mpr h')

example :
    IsAcuteSet ({!₂[(1 : ℝ), 0, 0], !₂[(0 : ℝ), 1, 0], !₂[(0 : ℝ), 0, 1]} :
      Set (EuclideanSpace ℝ (Fin 3))) := by
  unfold IsAcuteSet
  intro x hx y hy z hz hxy hyz hxz
  apply angle_lt_pi_div_two_of_inner_pos
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hxy
      | exact absurd rfl hyz
      | exact absurd rfl hxz
      | simp [EuclideanSpace.inner_eq_star_dotProduct]

end MathlibExtTest.Geometry.AcutePointSet
