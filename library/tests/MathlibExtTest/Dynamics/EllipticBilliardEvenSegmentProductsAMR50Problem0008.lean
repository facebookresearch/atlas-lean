/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.EllipticBilliardEvenSegmentProductsAMR50Problem0008

open MathlibExt.Dynamics.EllipticBilliardPonceletShared
open MathlibExt.Dynamics.EllipticBilliardEvenSegmentProductsAMR50Problem0008Wanted

/-!
# Tests for the segment-length product invariant

The axis vertices of the ellipse with semiaxes two and one form a quadrilateral tangent
to the confocal caustic with parameter `4 / 5`.
-/

/-- The eccentric anomaly of the axis vertex at index `i`. -/
private noncomputable def axisAnomaly (i : ℕ) : ℝ := (i : ℝ) * (Real.pi / 2)

/-- The four caustic contacts in cyclic order. -/
private noncomputable def axisContact (i : ℕ) : ℝ × ℝ :=
  match i % 4 with
  | 0 => (8 / 5, 1 / 5)
  | 1 => (-8 / 5, 1 / 5)
  | 2 => (-8 / 5, -1 / 5)
  | _ => (8 / 5, -1 / 5)

private lemma axisVertex_mod (i : ℕ) :
    ellipsePoint 2 1 (axisAnomaly i) = ellipsePoint 2 1 (axisAnomaly (i % 4)) := by
  have h : (i : ℝ) = (i % 4 : ℕ) + 4 * (i / 4 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div i 4).symm
  have ht : axisAnomaly i = axisAnomaly (i % 4) + (i / 4 : ℕ) * (2 * Real.pi) := by
    unfold axisAnomaly
    rw [h]
    ring
  rw [ht]
  simp [ellipsePoint]

private lemma remainder_cases (i : ℕ) : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by
  omega

private lemma axis_vertices (i : ℕ) :
    ellipsePoint 2 1 (axisAnomaly i) =
      match i % 4 with
      | 0 => (2, 0)
      | 1 => (0, 1)
      | 2 => (-2, 0)
      | _ => (0, -1) := by
  rw [axisVertex_mod]
  rcases remainder_cases i with h | h | h | h <;> rw [h]
  · norm_num [axisAnomaly, ellipsePoint]
  · norm_num [axisAnomaly, ellipsePoint]
  · rw [show axisAnomaly 2 = Real.pi by unfold axisAnomaly; push_cast; ring]
    norm_num [ellipsePoint]
  · rw [show axisAnomaly 3 = Real.pi + Real.pi / 2 by unfold axisAnomaly; push_cast; ring]
    simp [ellipsePoint, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- The quadrilateral through the four axis vertices, starting at the given vertex. -/
private noncomputable def axisOrbit (start : ℕ) : PonceletOrbit 2 1 (4 / 5) 4 where
  anomaly i := axisAnomaly (start + i)
  anomaly_strictMono := by
    intro i j hij
    unfold axisAnomaly
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_left hij start)
      (by positivity)
  anomaly_add_period i := by
    simp only [axisAnomaly, Nat.cast_add, Nat.cast_ofNat]
    ring
  contact i := axisContact (start + i)
  contact_onCaustic i := by
    unfold axisContact OnCaustic
    rcases remainder_cases (start + i) with h | h | h | h <;> norm_num [h]
  contact_mem_side i := by
    let j := start + i
    change axisContact j ∈ openSegment ℝ (ellipsePoint 2 1 (axisAnomaly j))
      (ellipsePoint 2 1 (axisAnomaly (start + (i + 1))))
    rw [← Nat.add_assoc, axis_vertices, axis_vertices]
    rw [show start + i = j by rfl, Nat.add_mod j 1 4]
    unfold axisContact
    rcases remainder_cases j with h | h | h | h <;> rw [h]
    · refine ⟨4 / 5, 1 / 5, by norm_num, by norm_num, by norm_num, ?_⟩
      change ((4 / 5 : ℝ) * 2 + 1 / 5 * 0, (4 / 5 : ℝ) * 0 + 1 / 5 * 1) =
        ((8 / 5 : ℝ), (1 / 5 : ℝ))
      norm_num
    · refine ⟨1 / 5, 4 / 5, by norm_num, by norm_num, by norm_num, ?_⟩
      change ((1 / 5 : ℝ) * 0 + 4 / 5 * (-2), (1 / 5 : ℝ) * 1 + 4 / 5 * 0) =
        ((-8 / 5 : ℝ), (1 / 5 : ℝ))
      norm_num
    · refine ⟨4 / 5, 1 / 5, by norm_num, by norm_num, by norm_num, ?_⟩
      change ((4 / 5 : ℝ) * (-2) + 1 / 5 * 0, (4 / 5 : ℝ) * 0 + 1 / 5 * (-1)) =
        ((-8 / 5 : ℝ), (-1 / 5 : ℝ))
      norm_num
    · refine ⟨1 / 5, 4 / 5, by norm_num, by norm_num, by norm_num, ?_⟩
      change ((1 / 5 : ℝ) * 0 + 4 / 5 * 2, (1 / 5 : ℝ) * (-1) + 4 / 5 * 0) =
        ((8 / 5 : ℝ), (-1 / 5 : ℝ))
      norm_num
  side_tangent i := by
    simp only [← Nat.add_assoc, axis_vertices, axisContact,
      Nat.add_mod (start + i) 1 4]
    rcases remainder_cases (start + i) with h | h | h | h <;> norm_num [h]

/-- Both products agree for the axis quadrilateral started at two different vertices. -/
example :
    (∏ i ∈ Finset.range 4, (axisOrbit 0).l i) = (∏ i ∈ Finset.range 4, (axisOrbit 1).l i) ∧
      (∏ i ∈ Finset.range 4, (axisOrbit 0).r i) = (∏ i ∈ Finset.range 4, (axisOrbit 1).r i) :=
  evenSegmentProductsInvariant_holds 2 1 (4 / 5) 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide) (axisOrbit 0) (axisOrbit 1)
