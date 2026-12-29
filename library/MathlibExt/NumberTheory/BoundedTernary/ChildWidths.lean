/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.Cylinders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Widths and endpoints of child cylinders

The successive endpoint distances telescope. The first child occupies between
one third and one half of the parent. The widths decay quadratically in the digit.
-/

namespace MathlibExt.NumberTheory.BoundedTernary.Cylinder

open Finset

variable (M : Cylinder) (k : ℕ)

private noncomputable def span : ℝ :=
  1 / ((M.C : ℝ) * (M.child k).C)

private lemma span_eq : M.span k = |(M.child k).center - M.center| := by
  have hc := M.c_pos
  have hk := (M.child k).c_pos
  unfold center span
  rw [div_sub_div _ _ hk.ne' hc.ne', abs_div, abs_of_pos (mul_pos hk hc), mul_comm (M.C : ℝ)]
  simp only [child, Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_mul]
  rw [show ((k + 1 : ℝ) * M.A + M.B) * M.C - ((k + 1 : ℝ) * M.C + M.D) * M.A =
    -((M.A : ℝ) * M.D - M.B * M.C) by ring, abs_neg, M.real_det]

private lemma next : ((M.child (k + 1)).C : ℝ) = (M.child k).C + (M.C : ℝ) := by
  simp [child]
  ring

private lemma step : (M.child k).width = M.span k - M.span (k + 1) := by
  have hc := M.c_pos
  have hk := (M.child k).c_pos
  unfold span width
  rw [M.next, show (M.child k).D = M.C by rfl]
  field_simp
  ring

private lemma first : M.span 0 = M.width := by simp [span, child, width]

/-- The first `m` child widths sum to at most the parent width. -/
public theorem sum_width (m : ℕ) : ∑ j ∈ range m, (M.child j).width ≤ M.width := by
  simp_rw [M.step]
  rw [sum_range_sub', M.first]
  have := M.c_pos
  have := (M.child m).c_pos
  exact sub_le_self _ (by unfold span; positivity)

private lemma lower : ((k : ℝ) + 1) * M.C ≤ (M.child k).C := by
  simpa [child] using M.d_nonneg

private lemma square : (M.C : ℝ) * (M.C + (M.D : ℝ)) ≤ 2 * (M.C : ℝ) ^ 2 := by
  have h : (M.D : ℝ) ≤ M.C := by exact_mod_cast M.le
  nlinarith [M.c_pos]

/-- The child for digit `k+1` has width at most `2/(k+1)²` times the parent width. -/
public theorem child_decay :
    (M.child k).width ≤ 2 / ((k : ℝ) + 1) ^ 2 * M.width := by
  have hc := M.c_pos
  have hd := M.d_nonneg
  have hk := (M.child k).c_pos
  unfold width
  rw [show (M.child k).D = M.C by rfl, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hl := M.lower k
  calc
    _ ≤ 1 * (((k : ℝ) + 1) ^ 2 * (2 * (M.C : ℝ) ^ 2)) := by
      gcongr 1 * (_ * ?_)
      exact M.square
    _ = 2 * 1 * ((((k : ℝ) + 1) * M.C) * (((k : ℝ) + 1) * M.C)) := by ring
    _ ≤ _ := by gcongr; linarith

/-- Every point of child `k` is within `4 width / (k+1)` of the parent's endpoint. -/
public theorem child_dist {x : ℝ} (hx : (M.child k).Contains x) :
    |x - M.center| ≤ 4 * M.width / ((k : ℝ) + 1) := by
  have hc := M.c_pos
  have hd := M.d_nonneg
  have hk := (M.child k).c_pos
  have h : (M.child k).width ≤ M.span k := by
    rw [M.step]
    exact sub_le_self _ (by rw [span_eq]; exact abs_nonneg _)
  refine (abs_sub_le _ _ _).trans (add_le_add ((dist_center _ hx).trans h) (M.span_eq k).ge
    |>.trans ?_)
  unfold span width
  rw [← two_mul, mul_one_div, mul_one_div, div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (M.square) (by positivity : 0 ≤ (k : ℝ) + 1),
    mul_le_mul_of_nonneg_left (M.lower k) hc.le]

/-- The first child has at least a third of the parent width. -/
public theorem first_width : M.width / 3 ≤ (M.child 0).width := by
  have hc := M.c_pos
  have hd := M.d_nonneg
  have h : (M.D : ℝ) ≤ M.C := by exact_mod_cast M.le
  simp only [width, child, Nat.cast_zero, Int.cast_add, zero_add, one_mul]
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (add_pos_of_pos_of_nonneg hc hd).le]

/-- Each child has at most half of the parent width. -/
public theorem half_width : (M.child k).width ≤ M.width / 2 := by
  have hc := M.c_pos
  have hd := M.d_nonneg
  have hk := (M.child k).c_pos
  have h : (M.C : ℝ) + M.D ≤ (M.child k).C := by
    simp only [child, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  unfold width
  rw [show (M.child k).D = M.C by rfl, div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul h (show 2 * (M.C : ℝ) ≤ (M.child k).C + (M.C : ℝ) by linarith)
    (by positivity) hk.le]

end MathlibExt.NumberTheory.BoundedTernary.Cylinder
