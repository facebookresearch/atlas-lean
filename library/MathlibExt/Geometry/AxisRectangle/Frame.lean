/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Axis-aligned rectangles with empty interiors

A rectangle is a pair of axis intervals, first horizontal and then vertical. Its four
coordinates are retained even for zero area. Containment refers to the closed bounding
box; emptiness excludes only points in the *open* interior. This is the planar model in
T. M. Chan, *Faster Algorithms for Largest Empty Rectangles and Boxes*, arXiv:2103.08043v1 (2021),
§1, p. 1.
-/

@[expose] public section
namespace AxisRectangle

/-- **Horizontal and vertical endpoint pairs.** The first pair is `(left,right)` and
the second `(bottom,top)`. The representation can store a raw input with reversed sides;
`Ordered` separates such inputs from actual rectangles.

Source: coordinate representation here of the axis-parallel rectangles in T. M. Chan,
*Faster Algorithms for Largest Empty Rectangles and Boxes*, arXiv:2103.08043v1 (2021), §1, p. 1,
https://arxiv.org/abs/2103.08043v1. -/
abbrev Frame (α : Type*) := (α × α) × (α × α)

/-- **Both side lengths are nonnegative**, including segments and points.

Source: ordered-endpoint convention used here. -/
def Ordered {α : Type*} [LE α] (R : Frame α) := R.1.1 ≤ R.1.2 ∧ R.2.1 ≤ R.2.2

/-- **Endpoint containment of an inner rectangle in an outer rectangle.** For ordered
sides in a linear order this is ordinary inclusion of the closed rectangles.

Source: coordinate inequalities for the bounding-box condition in T. M. Chan, *Faster
Algorithms for Largest Empty Rectangles and Boxes*, arXiv:2103.08043v1 (2021), §1, p. 1. -/
def Encloses {α : Type*} [LE α] (B R : Frame α) :=
  B.1.1 ≤ R.1.1 ∧ R.1.2 ≤ B.1.2 ∧ B.2.1 ≤ R.2.1 ∧ R.2.2 ≤ B.2.2

/-- **A point lies strictly inside both axis intervals.** For a strict linear order (in
particular ℚ or ℝ), no obstacle on a side or at a corner lies inside, and a rectangle
of zero width or height has empty interior.

Source: T. M. Chan, *Faster Algorithms for Largest Empty Rectangles and Boxes*,
arXiv:2103.08043v1 (2021), §1, p. 1, https://arxiv.org/abs/2103.08043v1; only the problem
definition is used. -/
def Inside {α : Type*} [LT α] (R : Frame α) (p : α × α) :=
  R.1.1 < p.1 ∧ p.1 < R.1.2 ∧ R.2.1 < p.2 ∧ p.2 < R.2.2

/-- **Area of an ordered rectangle**, as width times height, with its sign unsimplified
on raw malformed coordinates. Only ordered rectangles are compared in the optimization.

Source: planar area objective of T. M. Chan, *Faster Algorithms for Largest Empty Rectangles
and Boxes*, arXiv:2103.08043v1 (2021), §1, p. 1. -/
def area {α : Type*} [Sub α] [Mul α] (R : Frame α) := (R.1.2-R.1.1)*(R.2.2-R.2.1)

/-- **Real rectangle given by four rational coordinates.** This is the embedding used
for comparison of a computed rectangle with arbitrary real-sided competitors.

Source: coordinate map here. -/
def lift (R : Frame ℚ) : Frame ℝ := (((R.1.1 : ℝ),R.1.2),((R.2.1 : ℝ),R.2.2))

/-- **Feasibility against rational obstacles with arbitrary real side locations.** All
interior tests are on the original points; points outside or on the bounding box do not
need any perturbation or general-position convention.

Source: T. M. Chan, *Faster Algorithms for Largest Empty Rectangles and Boxes*,
arXiv:2103.08043v1 (2021), §1, p. 1, https://arxiv.org/abs/2103.08043v1; rational input and
degeneracies are handled here. -/
def Feasible (B : Frame ℚ) (P : Finset (ℚ × ℚ)) (R : Frame ℝ) :=
  Ordered R ∧ Encloses (lift B) R ∧ ∀ p ∈ P, ¬Inside R ((p.1 : ℝ),(p.2 : ℝ))

/-- **Exact real area of the lifted rational answer.** No numerical precision or
rounding is lost when the optimum is certified in the real plane.

Source: rational embedding arithmetic. -/
theorem area_lift (R : Frame ℚ) : area (lift R) = ((area R : ℚ) : ℝ) := by simp [lift,area]

/-- **Area is monotone for nested ordered rectangles.** This compares actual side
lengths, not numbers of coordinate ranks or occupied grid cells.

Source: elementary product inequality proved here. -/
theorem area_mono {S T : Frame ℝ} (s : Ordered S) (inc : Encloses T S) : area S ≤ area T := by
  obtain ⟨a,b,c,d⟩ := inc
  exact mul_le_mul (sub_le_sub b a) (sub_le_sub d c) (sub_nonneg.mpr s.2)
    (sub_nonneg.mpr (a.trans (s.1.trans b)))

/-- **A positive-area rectangle cannot be enlarged at equal area.** Hence a positive
real optimum contained in an attaining rational rectangle has exactly its four sides.

Source: strict product monotonicity proved here. -/
theorem eq_of_area_eq {S T : Frame ℝ} (w : S.1.1 < S.1.2) (h : S.2.1 < S.2.2)
    (inc : Encloses T S) (eq : area S = area T) : S = T := by
  obtain ⟨a,b,c,d⟩ := inc
  have x := sub_le_sub b a; have y := sub_le_sub d c
  have xeq : S.1.2-S.1.1 = T.1.2-T.1.1 := by
    by_contra! ne; exact (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (lt_of_le_of_ne x ne) y
      (sub_pos.mpr h) (sub_nonneg.mpr (a.trans (w.le.trans b)))).ne eq
  have yeq : S.2.2-S.2.1 = T.2.2-T.2.1 := by
    unfold area at eq; rw [← xeq] at eq; exact mul_left_cancel₀ (sub_pos.mpr w).ne' eq
  exact Prod.ext (Prod.ext (by linarith) (by linarith)) (Prod.ext (by linarith) (by linarith))

end AxisRectangle
