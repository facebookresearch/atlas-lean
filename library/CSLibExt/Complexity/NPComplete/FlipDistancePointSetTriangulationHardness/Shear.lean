/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Bounds

/-!
# Coordinates relative to a lens

Shear by the slope of the hub chord. Distinct macro abscissae differ by at least one
before scaling, as do distinct residual heights above the chord. For clean coefficients, the only
exterior marks of zero residual height are the two hubs of the lens.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

variable {n : ℕ}

/-- A designated hub of the lens, viewed as a vertex of the full configuration. -/
def Incident (e : Slot n) (p : Vertex n) := p = .inl (hub e.lo) ∨ p = .inl (hub e.hi)

/-- A point in the specified row of a lens, indexed from the left. -/
def rowPt (e : Slot n) (r : Bool) (i : Step n) : Vertex n := .inr (e,r,i)

/-- Relative abscissa of a vertex measured from the center of a fixed lens. -/
def dx (t : Coeff n) (e : Slot n) (p : Vertex n) :=
  (site t p).1 - unit n ^ 6 * (macroPt t (.inr e)).1

/-- Signed vertical displacement above the line of a lens in macro coordinates. -/
def residual (t : Coeff n) (e : Slot n) (a : Mark n) :=
  (macroPt t a).2 - (macroPt t (.inr e)).2 -
    slope e * ((macroPt t a).1 - (macroPt t (.inr e)).1)

/-- Signed vertical displacement above the line of a lens after the perturbation. -/
def dy (t : Coeff n) (e : Slot n) (p : Vertex n) :=
  (site t p).2 - unit n ^ 6 * (macroPt t (.inr e)).2 - slope e * dx t e p

/-- Coordinates obtained by translating the lens center to zero and shearing its chord
onto the horizontal axis, then reflecting vertically if the lower row is selected. -/
def view (t : Coeff n) (e : Slot n) (r : Bool) (p : Vertex n) :=
  (dx t e p, if r then dy t e p else -dy t e p)

variable {t : Coeff n} {e : Slot n} {p : Vertex n}

/-- The unit for the cleared denominators is positive. -/
theorem unit_pos (n : ℕ) : 0 < unit n := by
  have := dominates n
  omega

/-- In the selected frame both rows have abscissa `runX i` at index `i`, with height
`rise i` on the selected row and `-rise i` on the other. -/
theorem view_row (t : Coeff n) (e : Slot n) (r : Bool) (i : Step n) :
    view t e r (rowPt e r i) = (runX i, rise i) ∧
    view t e r (rowPt e (!r) i) = (runX i, -rise i) := by
  cases r <;> simp [view, dx, dy, rowPt, site, mark, shift]

/-- The change of frame preserves oriented area for the upper row and negates it for
the lower row. -/
theorem view_area (t : Coeff n) (e : Slot n) (r : Bool) (a b c : Vertex n) :
    area (view t e r a) (view t e r b) (view t e r c) =
      if r then area (site t a) (site t b) (site t c)
      else -area (site t a) (site t b) (site t c) := by
  cases r <;> simp only [area, view, dy, dx, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- In a clean configuration an exterior macro point on the line is one of the hubs. -/
theorem on_line (ht : Clean t) (hp : mark p ≠ .inr e)
    (he : residual t e (mark p) = 0) : Incident e p := by
  have eq (a : Hull n) (h : mark p = .inl a) : p = .inl a := by
    cases p <;> simp_all only [mark, Sum.inl.injEq, reduceCtorEq]
  by_cases h : mark p = .inl (hub e.lo)
  · exact .inl (eq _ h)
  have h₁ := on_chord t e e.lo (.inl rfl)
  have h₂ : area (macroPt t (.inr e)) (macroPt t (.inl (hub e.lo))) (macroPt t (mark p)) = 0 := by
    unfold area
    rw [h₁, sub_eq_zero.mp he]
    ring
  rcases ht.only e _ _ (by simp) hp.symm (Ne.symm h) h₂ with ⟨_, h'⟩ | ⟨_, h'⟩
  · exact .inr (eq _ h')
  · exact .inl (eq _ h')

/-- The actual heights of both incident hubs are zero in the sheared frame. -/
theorem hub_height (t : Coeff n) (hi : Incident e p) : dy t e p = 0 := by
  have he (i : Fin n) (h : i = e.lo ∨ i = e.hi) : dy t e (.inl (hub i)) = 0 := by
    simp only [dy, dx, site, mark, shift, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    simp only [add_zero, ← mul_sub, on_chord t e i h]
    ring
  rcases hi with rfl | rfl
  · exact he _ (.inl rfl)
  · exact he _ (.inr rfl)

/-- Abscissae of all vertices are bounded in the frame centered on the specified lens. -/
theorem dx_bound (t : Coeff n) (e : Slot n) (p : Vertex n) :
    |dx t e p| ≤ 2 * bound n * unit n ^ 6 := by
  have hu := unit_pos n
  have hs := abs_le.mp (shift_bounds p).1
  have hx := (macro_bounds t (mark p)).1
  have hy := (macro_bounds t (.inr e)).1
  have hm := dominates n
  have hn := hundred n
  have h₀ := mul_le_mul_of_nonneg_right (show 2 ≤ (bound n : ℤ) * unit n by nlinarith)
    (by positivity : 0 ≤ unit n ^ 5)
  have h₁ := mul_le_mul_of_nonneg_left (show (macroPt t (mark p)).1 -
    (macroPt t (.inr e)).1 ≤ (bound n : ℤ) by omega) (by positivity : 0 ≤ unit n ^ 6)
  have h₂ := mul_le_mul_of_nonneg_left (show (macroPt t (.inr e)).1 -
    (macroPt t (mark p)).1 ≤ (bound n : ℤ) by omega) (by positivity : 0 ≤ unit n ^ 6)
  simp only [dx, site, Prod.fst_add, Prod.smul_fst, smul_eq_mul, abs_le]
  constructor <;> linarith

/-- For clean coefficients the horizontal position of an exterior vertex differs from
that of each row index by at least half a scaled unit, in the macro order. -/
theorem dx_far (ht : Clean t) (hp : mark p ≠ .inr e) (i : Step n) :
    ((macroPt t (mark p)).1 < (macroPt t (.inr e)).1 ∧
      2 * (dx t e p - runX i) ≤ -(unit n ^ 6)) ∨
    ((macroPt t (.inr e)).1 < (macroPt t (mark p)).1 ∧
      unit n ^ 6 ≤ 2 * (dx t e p - runX i)) := by
  have hu := unit_pos n
  have h := dominates n
  have h₀ := hundred n
  have hs := abs_le.mp (shift_bounds p).1
  have hr : |runX i| ≤ 2 * unit n ^ 5 := (shift_bounds (rowPt e true i)).1
  have hc := mul_le_mul_of_nonneg_right (show 8 ≤ unit n by omega) (by positivity : 0 ≤ unit n ^ 5)
  have hx : (macroPt t (mark p)).1 ≠ (macroPt t (.inr e)).1 := fun he => hp (ht.inj he)
  rw [abs_le] at hr
  simp only [dx, site, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have hp₆ : 0 ≤ unit n ^ 6 := by positivity
  rcases lt_or_gt_of_ne hx with hlt | hlt
  · refine .inl ⟨hlt, ?_⟩
    linarith [mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hlt) hp₆]
  · refine .inr ⟨hlt, ?_⟩
    linarith [mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hlt) hp₆]

/-- Height in the sheared frame has magnitude at most four squared macro bounds in
scaled units. -/
theorem dy_bound (t : Coeff n) (e : Slot n) (p : Vertex n) :
    |dy t e p| ≤ 4 * (bound n : ℤ)^2 * unit n ^ 6 := by
  have hu := unit_pos n
  have hb := hundred n
  have h₀ := slope_bounds e
  have h₁ := mul_le_mul h₀.2 (dx_bound t e p) (abs_nonneg _) (by positivity)
  rw [← abs_of_nonneg h₀.1, ← abs_mul] at h₁
  have h₂ := abs_le.mp h₁
  have h₃ := abs_le.mp (shift_bounds p).2
  have h₄ := (macro_bounds t (mark p)).2
  have h₅ := (macro_bounds t (.inr e)).2
  have h₆ := mul_le_mul_of_nonneg_right (show (bound n : ℤ) + 2 ≤ 2 * bound n ^ 2 by nlinarith)
    (by positivity : 0 ≤ unit n ^ 6)
  have h₇ := pow_le_pow_right₀ (by omega : 1 ≤ unit n) (by decide : 5 ≤ 6)
  have h₈ := mul_le_mul_of_nonneg_left (show (macroPt t (mark p)).2 -
    (macroPt t (.inr e)).2 ≤ (bound n : ℤ) by omega) (by positivity : 0 ≤ unit n ^ 6)
  have h₉ := mul_le_mul_of_nonneg_left (show (macroPt t (.inr e)).2 -
    (macroPt t (mark p)).2 ≤ (bound n : ℤ) by omega) (by positivity : 0 ≤ unit n ^ 6)
  simp only [dy, site, Prod.snd_add, Prod.smul_snd, smul_eq_mul, abs_le]
  constructor <;> linarith

/-- For clean coefficients a nonincident exterior point retains its strict residual
sign and its sheared height has magnitude greater than twice the row end height. -/
theorem dy_far (ht : Clean t) (hp : mark p ≠ .inr e) (hi : ¬ Incident e p) :
    (0 < residual t e (mark p) ∧ 2 * unit n ^ 5 < dy t e p) ∨
      (residual t e (mark p) < 0 ∧ dy t e p < -(2 * unit n ^ 5)) := by
  have hne : residual t e (mark p) ≠ 0 := fun h => hi (on_line ht hp h)
  have hu := unit_pos n
  have hb := hundred n
  have hm := dominates n
  have h₀ := slope_bounds e
  have h₁ := mul_le_mul h₀.2 (shift_bounds p).1 (abs_nonneg _) (by positivity)
  rw [← abs_of_nonneg h₀.1, ← abs_mul] at h₁
  have h₂ := abs_le.mp h₁
  have h₃ := abs_le.mp (shift_bounds p).2
  have h₄ := mul_lt_mul_of_pos_right (show 4 + 2 * (bound n : ℤ) < unit n by omega)
    (by positivity : 0 < unit n ^ 5)
  have he : dy t e p = unit n ^ 6 * residual t e (mark p) +
      (shift p).2 - slope e * (shift p).1 := by
    simp only [dy, dx, residual, site, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have hp₆ : 0 ≤ unit n ^ 6 := by positivity
  rcases lt_or_gt_of_ne hne with h | h
  · exact .inr ⟨h, by linarith [mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt h) hp₆]⟩
  · exact .inl ⟨h, by linarith [mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt h) hp₆]⟩

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
