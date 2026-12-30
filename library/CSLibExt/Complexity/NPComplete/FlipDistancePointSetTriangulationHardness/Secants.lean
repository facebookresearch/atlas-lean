/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Shear

/-!
# The two kinds of chords within one lens

Always look at the selected row as the upper one. Its secants pass above the horizontal
axis, even when extrapolated to the most distant vertices. For clean coefficients, a bridge to the
opposite row separates all exterior vertices according to their macro abscissae.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

variable {n : ℕ} {t : Coeff n} {e : Slot n} {p : Vertex n} {i j : Step n}

/-- The two reflected versions of a chain point in local coordinates. -/
def localPt (i : Step n) (r : Bool) := (runX i, if r then rise i else -rise i)

/-- The unsigned rise of any point of either chain is positive. -/
theorem rise_pos (i : Step n) : 0 < rise i := by
  have hu := unit_pos n
  have := (rise_bounds i).1
  have : 0 < unit n ^ 5 := by positivity
  omega

/-- On the selected row the determinant factors as the Vandermonde product times the
horizontal scale. -/
theorem bend (i j k : Step n) :
    area (localPt i true) (localPt j true) (localPt k true) = unit n ^ 3 *
    ((j.val : ℤ) - i.val) * (k.val - (i.val : ℤ)) * (k.val - (j.val : ℤ)) := by
  simp only [area, localPt, ↓reduceIte, runX, rise]
  ring

private theorem error_bound (i j : Step n) {x : ℤ} (hx : |x| ≤ 2 * bound n * unit n ^ 6) :
    |unit n ^ 3 * i.val * j.val - ((i.val : ℤ) + j.val - span n) * x| < unit n ^ 8 := by
  have hu := unit_pos n
  have hm : (span n : ℤ) ≤ bound n := by unfold bound; omega
  have h₁ : |(i.val : ℤ) + j.val - span n| ≤ bound n := by rw [abs_le]; omega
  have h₂ := mul_le_mul h₁ hx (abs_nonneg _) (by positivity)
  rw [← abs_mul, abs_le] at h₂
  have h₃ : 0 ≤ unit n ^ 3 * i.val * j.val := by positivity
  have h₄ : unit n ^ 3 * i.val * j.val ≤ unit n ^ 6 * (bound n : ℤ) * bound n := by
    have hw := pow_le_pow_right₀ (by omega : 1 ≤ unit n) (by decide : 3 ≤ 6)
    have hv := mul_le_mul hw (index_bound i) (by positivity) (by positivity)
    exact mul_le_mul hv (index_bound j) (by positivity) (by positivity)
  have h₅ : 3 * (bound n : ℤ)^2 < unit n ^ 2 := by nlinarith [unit_large n]
  have h₆ := mul_lt_mul_of_pos_right h₅ (by positivity : 0 < unit n ^ 6)
  rw [abs_lt]
  constructor <;> linarith

/-- For `|x| ≤ 2 * bound n * unit n ^ 6`, an increasing upper secant passes strictly
above `(x,y)` for `y ≤ 0` and strictly below it for `2 * unit n ^ 5 < y`. -/
theorem secant (h : i < j) {x y : ℤ} (hx : |x| ≤ 2 * bound n * unit n ^ 6) :
    (y ≤ 0 → area (localPt i true) (localPt j true) (x,y) < 0) ∧
    (2 * unit n ^ 5 < y → 0 < area (localPt i true) (localPt j true) (x,y)) := by
  have hu := unit_pos n
  have h₁ := abs_lt.mp (error_bound i j hx)
  have h₂ : 0 < (j.val : ℤ) - i.val := sub_pos.mpr (Int.ofNat_lt.mpr h)
  have h₃ : area (localPt i true) (localPt j true) (x,y) = ((j.val : ℤ) - i.val) *
      (unit n ^ 3 * y - unit n ^ 8 +
        (unit n ^ 3 * i.val * j.val - ((i.val : ℤ) + j.val - span n) * x)) := by
    simp only [localPt, area, ↓reduceIte, rise, runX]
    ring
  rw [h₃]
  constructor
  · intro hy
    apply mul_neg_of_pos_of_neg h₂
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ unit n ^ 3) hy]
  · intro hy
    apply mul_pos h₂
    linarith [mul_lt_mul_of_pos_left hy (by positivity : 0 < unit n ^ 3)]

private theorem bridge_error (i j : Step n) {y : ℤ}
    (hy : |y| ≤ 4 * (bound n : ℤ) ^ 2 * unit n ^ 6) :
    2 * |(runX j - runX i) * (y - rise i)| < unit n ^ 11 := by
  have hu := unit_pos n
  have hb := hundred n
  have hi := index_bound i
  have hj := index_bound j
  have hx : |runX j - runX i| ≤ (bound n : ℤ) * unit n ^ 3 := by
    rw [runX, runX, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ unit n ^ 3)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by omega)) (by positivity)
  have h₁ : |y - rise i| ≤ 5 * (bound n : ℤ)^2 * unit n ^ 6 := by
    rw [abs_le] at hy ⊢
    have h₂ : (1 : ℤ) ≤ (bound n : ℤ)^2 := by nlinarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ unit n ^ 6)
    have h₄ := pow_le_pow_right₀ (by omega : 1 ≤ unit n) (by decide : 5 ≤ 6)
    constructor <;> linarith [rise_pos i, (rise_bounds i).2]
  have h₅ : 10 * (bound n : ℤ)^3 < unit n ^ 2 := by
    have h₆ := mul_lt_mul_of_pos_right (unit_large n) (show (0 : ℤ) < bound n by omega)
    nlinarith [dominates n]
  rw [abs_mul]
  have h₇ := mul_le_mul hx h₁ (abs_nonneg _) (by positivity)
  linarith [mul_lt_mul_of_pos_right h₅ (by positivity : 0 < unit n ^ 9)]

/-- For a clean configuration the bridge from the selected row to the other row has
negative determinant at each exterior vertex farther left and positive determinant
at each one farther right. -/
theorem bridge (ht : Clean t) (hp : mark p ≠ .inr e) (r : Bool) (i j : Step n) :
    ((macroPt t (mark p)).1 < (macroPt t (.inr e)).1 ∧
      area (localPt i true) (localPt j false) (view t e r p) < 0) ∨
    ((macroPt t (.inr e)).1 < (macroPt t (mark p)).1 ∧
      0 < area (localPt i true) (localPt j false) (view t e r p)) := by
  have hu := unit_pos n
  have h₁ : |(view t e r p).2| ≤ 4 * (bound n : ℤ)^2 * unit n ^ 6 := by
    cases r <;> simpa [view] using dy_bound t e p
  have h₂ := bridge_error i j h₁
  have h₃ := (abs_le.mp (le_refl |(runX j - runX i) * ((view t e r p).2 - rise i)|))
  have h₄ : unit n ^ 5 ≤ rise i + rise j := by linarith [(rise_bounds i).1, (rise_bounds j).1]
  have h₅ : 0 < rise i + rise j := add_pos (rise_pos _) (rise_pos _)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ unit n ^ 6)
  have ha : area (localPt i true) (localPt j false) (view t e r p) =
      (runX j - runX i) * ((view t e r p).2 - rise i) +
        (rise i + rise j) * (dx t e p - runX i) := by
    simp only [area, localPt, view, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [ha]
  rcases dx_far ht hp i with ⟨hl,h⟩ | ⟨hr,h⟩
  · refine .inl ⟨hl, ?_⟩
    linarith only [h₂, h₃, h₆, mul_le_mul_of_nonneg_left h h₅.le]
  · refine .inr ⟨hr, ?_⟩
    linarith only [h₂, h₃, h₆, mul_le_mul_of_nonneg_left h h₅.le]

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
