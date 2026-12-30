/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Bands

/-!
# Integer coordinates for rectangle layouts

The integer comparisons for nondegeneracy, separation, avoidance and side attachments
imply the corresponding conditions on real rectangles. This lets us build layouts from
intervals with integer endpoints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal

/-- An axis-parallel rectangle with integer coordinates `(x₁, x₂, y₁, y₂)`. -/
abbrev IRect := ℤ × ℤ × ℤ × ℤ

/-- The real rectangle with the same coordinates. -/
def IRect.toRect (r : IRect) : Rect := ((r.1 : ℝ), (r.2.1 : ℝ), (r.2.2.1 : ℝ), (r.2.2.2 : ℝ))

/-- Integer non-degeneracy. -/
def IRect.Valid (r : IRect) : Prop := r.1 < r.2.1 ∧ r.2.2.1 < r.2.2.2

/-- Strict separation along one axis, equivalent to disjointness for valid rectangles. -/
def IRect.Apart (a b : IRect) : Prop :=
  a.2.1 < b.1 ∨ b.2.1 < a.1 ∨ a.2.2.2 < b.2.2.1 ∨ b.2.2.2 < a.2.2.1

/-- Weak separation along one axis: for valid rectangles `a` misses the interior of `b`. -/
def IRect.Avoids (a b : IRect) : Prop :=
  a.2.1 ≤ b.1 ∨ b.2.1 ≤ a.1 ∨ a.2.2.2 ≤ b.2.2.1 ∨ b.2.2.2 ≤ a.2.2.1

/-- Integer form of `HBand`. -/
def IRect.HB (a b B : IRect) : Prop :=
  B.1 = a.2.1 ∧ B.2.1 = b.1 ∧ a.2.2.1 ≤ B.2.2.1 ∧ B.2.2.2 ≤ a.2.2.2 ∧
    b.2.2.1 ≤ B.2.2.1 ∧ B.2.2.2 ≤ b.2.2.2

/-- Integer form of `VBand`. -/
def IRect.VB (a b B : IRect) : Prop :=
  B.2.2.1 = a.2.2.2 ∧ B.2.2.2 = b.2.2.1 ∧ a.1 ≤ B.1 ∧ B.2.1 ≤ a.2.1 ∧
    b.1 ≤ B.1 ∧ B.2.1 ≤ b.2.1

/-- A valid integer rectangle gives a nondegenerate rectangle. -/
theorem IRect.valid_toRect {r : IRect} (h : r.Valid) : r.toRect.NonDegenerate := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨by simpa [IRect.toRect] using h₁, by simpa [IRect.toRect] using h₂⟩

/-- Separated integer rectangles give disjoint regions. -/
theorem IRect.apart_toRect {a b : IRect} (ha : a.Valid) (hb : b.Valid) (h : a.Apart b) :
    Disjoint a.toRect.region b.toRect.region := by
  rw [region_disjoint_region (IRect.valid_toRect ha) (IRect.valid_toRect hb)]
  simp only [IRect.toRect, Int.cast_lt]
  exact h

/-- Avoidance of integer rectangles gives disjointness from the interior. -/
theorem IRect.avoids_toRect {a b : IRect} (ha : a.Valid) (hb : b.Valid) (h : a.Avoids b) :
    Disjoint a.toRect.region b.toRect.interiorRegion := by
  rw [region_disjoint_interior (IRect.valid_toRect ha) (IRect.valid_toRect hb)]
  simp only [IRect.toRect, Int.cast_le]
  exact h

/-- Integer horizontal attachments give the same real attachments. -/
theorem IRect.hb_toRect {a b B : IRect} (h : a.HB b B) : HBand a.toRect b.toRect B.toRect := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  simp only [HBand, IRect.toRect, Int.cast_inj, Int.cast_le]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- Integer vertical attachments give the same real attachments. -/
theorem IRect.vb_toRect {a b B : IRect} (h : a.VB b B) : VBand a.toRect b.toRect B.toRect := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  simp only [VBand, HBand, Rect.swap, IRect.toRect, Int.cast_inj, Int.cast_le]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal
