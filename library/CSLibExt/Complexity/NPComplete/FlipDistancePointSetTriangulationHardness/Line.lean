/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Tangent

/-!
# Distance from a target line in the lifting

The additional height is the absolute sheared ordinate away from the target line.
We use the sign at the macro point so that each group still lies on a single plane.
A group on the target line pays zero, at a cost of at most the end height in the
supporting-plane inequality.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

variable {n : ℕ} {t : Coeff n} {e : Slot n} {p : Vertex n}

/-- The line contribution using the side of the specified macro point. -/
def fee (t : Coeff n) (e : Slot n) (a : Mark n) (p : Vertex n) :=
  (residual t e a).sign * dy t e p

/-- The contribution with the sign chosen at any macro point is at most the absolute
sheared height. -/
theorem fee_le (t : Coeff n) (e : Slot n) (a : Mark n) (p : Vertex n) :
    fee t e a p ≤ |dy t e p| := by
  unfold fee
  by_cases h : residual t e a = 0
  · simp [h]
  · exact (le_abs_self _).trans_eq (by rw [abs_mul, Int.abs_sign_of_ne_zero h, one_mul])

/-- A macro point strictly off the line pays at least half a scaled unit, and pays
the exact absolute height in the sheared frame. -/
theorem fee_far (h : residual t e (mark p) ≠ 0) :
    unit n ^ 6 ≤ 2 * fee t e (mark p) p ∧ fee t e (mark p) p = |dy t e p| := by
  have hu := unit_pos n
  have hb := hundred n
  have hm := dominates n
  have h₀ := slope_bounds e
  have h₁ := mul_le_mul h₀.2 (shift_bounds p).1 (abs_nonneg _) (by positivity)
  rw [← abs_of_nonneg h₀.1, ← abs_mul] at h₁
  have h₂ := abs_le.mp h₁
  have h₃ := abs_le.mp (shift_bounds p).2
  have h₄ := mul_lt_mul_of_pos_right (show 4 + 4 * (bound n : ℤ) < unit n by omega)
    (by positivity : 0 < unit n ^ 5)
  have he : dy t e p = unit n ^ 6 * residual t e (mark p) +
      (shift p).2 - slope e * (shift p).1 := by
    simp only [dy, dx, residual, site, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have hp : 0 < unit n ^ 6 := pow_pos hu _
  unfold fee
  rcases lt_or_gt_of_ne h with h | h
  · have hl := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt h) hp.le
    have hn : 2 * dy t e p < -(unit n ^ 6) := by linarith
    rw [Int.sign_eq_neg_one_of_neg h,neg_one_mul,abs_of_neg (by omega : dy t e p < 0)]
    omega
  · have hl := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt h) hp.le
    have hn : unit n ^ 6 < 2 * dy t e p := by linarith
    rw [Int.sign_eq_one_of_pos h,one_mul,abs_of_pos (by omega : 0 < dy t e p)]
    omega

/-- At a macro point on the line the uncharged ordinate is at most the end height,
provided the choice of coefficients is clean. -/
theorem fee_near (ht : Clean t) (h : residual t e (mark p) = 0) : |dy t e p| ≤ unit n ^ 5 := by
  by_cases hp : mark p = .inr e
  · obtain ⟨r,i,rfl⟩ := row_of_mark hp
    have hx := (rise_bounds i).2
    have hi := rise_pos i
    have ⟨ha,hb⟩ := view_row t e true i
    simp only [view, Bool.not_true, ↓reduceIte, Prod.mk.injEq] at ha hb
    rw [abs_le]
    cases r <;> omega
  · rw [hub_height t (on_line ht hp h),abs_zero]
    exact (pow_pos (unit_pos n) _).le

/-- The line contribution of another group can exceed the chosen contribution by at
most the end height in a clean configuration. -/
theorem fee_gap (ht : Clean t) (e : Slot n) (a : Mark n) (p : Vertex n) :
    fee t e a p - fee t e (mark p) p ≤ unit n ^ 5 := by
  by_cases h : residual t e (mark p) = 0
  · rw [show fee t e (mark p) p = 0 by simp [fee,h],sub_zero]
    exact (fee_le _ _ _ _).trans (fee_near ht h)
  · rw [(fee_far h).2]
    exact (sub_nonpos.mpr (fee_le _ _ _ _)).trans (pow_pos (unit_pos n) _).le

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
