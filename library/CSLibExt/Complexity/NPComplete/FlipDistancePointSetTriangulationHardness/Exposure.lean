/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Line

/-!
# Lifting around a chosen hub chord

Subtract the affine function through the two parabola values at the selected hub and
center. Translate the target group vertically so the near corners have height zero.
Add a multiple of the line contribution to separate every other group. Neither change
exhausts the margin of the original supporting planes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

variable {n : ℕ} {t : Coeff n} {I : Instance} {M : Model t I} {w : Option (Fin n)}

/-- Difference of two macro abscissae has absolute value at most the common bound. -/
theorem width (t : Coeff n) (a b : Mark n) :
    |(macroPt t a).1 - (macroPt t b).1| ≤ bound n := by
  have h := (macro_bounds t a).1
  have h' := (macro_bounds t b).1
  rw [abs_le]; omega

/-- Vertical correction for a group. Only the chosen center moves. -/
def offsetZ (t : Coeff n) (e : Slot n) (s : Bool) (a : Mark n) : ℤ :=
  if a = .inr e then ((macroPt t a).1 - (macroPt t (.inl (hub (pole e s)))).1) * runX (endAt n s)
  else 0

/-- The correction is small compared with the scale of the initial tangent gap. -/
theorem offset_bound (t : Coeff n) (e : Slot n) (s : Bool) (a : Mark n) :
    |offsetZ t e s a| ≤ 2 * bound n * unit n ^ 5 := by
  have hu := unit_pos n
  unfold offsetZ
  split
  · have h : |runX (endAt n s)| ≤ 2 * unit n ^ 5 := (shift_bounds (corner e true s)).1
    rw [abs_mul]
    exact (mul_le_mul (width _ _ _) h (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [abs_zero]; positivity

/-- The new plane for the group at `a`, evaluated at `p`, in integer units. -/
def sheet (t : Coeff n) (e : Slot n) (s : Bool) (a : Mark n) (p : Vertex n) : ℤ :=
  let x := (macroPt t (.inl (hub (pole e s)))).1
  let y := (macroPt t (.inr e)).1
  tangent t a p - (x+y) * (site t p).1 + unit n ^ 6 * x * y - offsetZ t e s a +
    20 * (bound n : ℤ)^2 * fee t e a p

/-- Height used to expose the two near spokes at the selected lens. -/
def raised (t : Coeff n) (e : Slot n) (s : Bool) (p : Vertex n) := sheet t e s (mark p) p

/-- The plane from a different group is strictly below the raised height for clean
coordinates. -/
theorem sheet_lt (ht : Clean t) (e : Slot n) (s : Bool) {a : Mark n} {p : Vertex n}
    (h : mark p ≠ a) : sheet t e s a p < raised t e s p := by
  have hg := tangent_gap ht h
  unfold floorZ at hg
  have he := mul_le_mul_of_nonneg_left (fee_gap ht e a p)
    (by positivity : 0 ≤ 20 * (bound n : ℤ)^2)
  have ha := abs_le.mp (offset_bound t e s a)
  have hb := abs_le.mp (offset_bound t e s (mark p))
  have hu := unit_pos n
  have hi : 40 * (bound n : ℤ)^2 + 8 * bound n < unit n := by
    nlinarith [hundred n,unit_large n]
  have hv := mul_lt_mul_of_pos_right hi (by positivity : 0 < unit n ^ 5)
  simp only [raised, sheet]
  linarith only [hg,he,ha,hb,hv]

/-- On any core of a clean configuration the raised heights support every group. -/
theorem Core.raised_support (C : Core M w) (ht : Clean t) (e : Slot n) (s : Bool) (a : Mark n) :
    Supported (pts C.small) (C.liftZ (raised t e s)) (C.group a) := by
  let x := (macroPt t (.inl (hub (pole e s)))).1
  let y := (macroPt t (.inr e)).1
  let k := 20 * (bound n : ℤ)^2 * (residual t e a).sign
  let z := (macroPt t a).1
  apply C.supported_of_formula (sheet t e s a) (2*z - (x+y) - k * slope e) k
    (unit n ^ 6 * (x*y - z^2 + k * (slope e * y - (macroPt t (.inr e)).2)) - offsetZ t e s a)
  · intro p
    simp only [sheet,tangent,fee,dy,dx,x,y,k,z]
    ring
  · intro p h; rw [raised,h]
  · exact fun _ h => sheet_lt ht _ _ h

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
