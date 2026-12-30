/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Rectangle

/-!
# Separating the lens from the rest of the configuration

For clean coefficients the points in the box are exactly the vertices with that center
as their macro point. Every such point other than the four corners is in the interior.
Apply the boundary criterion to a potential edge from an exterior point.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry Set

variable {n : ℕ} {t : Coeff n} {e : Slot n} {I : Instance} {p : Vertex n}

/-- The four corners of the specified lens. -/
def Corner (e : Slot n) (p : Vertex n) := ∃ r s, p = corner e r s

/-- The horizontal positions of row points increase strictly with their index. -/
theorem run_strict (n : ℕ) : StrictMono (runX (n := n)) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hij) (pow_pos (unit_pos n) _)

namespace Model

variable (M : Model t I)

/-- Exactly the row points of this lens lie in its closed box for clean coordinates. -/
theorem in_box (ht : Clean t) (e : Slot n) (p : Vertex n) :
    M.project e (M.idx p) ∈ box n ↔ mark p = .inr e := by
  have castBox (x y z h : ℤ) : ((x : ℝ),(y : ℝ)) ∈ Icc (0 : ℝ) z ×ˢ Icc (-(h : ℝ)) h ↔
      (0 ≤ x ∧ x ≤ z) ∧ (-h ≤ y ∧ y ≤ h) := by
    simp only [Set.mem_prod, Set.mem_Icc]; norm_cast
  rw [project, Equiv.symm_apply_apply, box, ← Int.cast_pow, castBox]
  have hz : runX (0 : Step n) = 0 := by simp [runX]
  have hu : 0 < unit n ^ 6 := pow_pos (unit_pos n) _
  constructor
  · rintro ⟨⟨h₁,h₂⟩,_⟩
    by_contra hm
    have hl := dx_far ht hm 0
    have hr := dx_far ht hm (Fin.last _)
    omega
  · intro hp
    obtain ⟨r,i,rfl⟩ := row_of_mark hp
    have hi : 0 ≤ runX i := by rw [← hz]; exact (run_strict n).monotone (Fin.zero_le _)
    have hj := (run_strict n).monotone (Fin.le_last i)
    have hm := (rise_bounds i).2
    have h₀ := rise_pos i
    have ⟨h,h'⟩ := view_row t e true i
    simp only [view, Bool.not_true, ↓reduceIte, Prod.mk.injEq] at h h'
    cases r <;> omega

/-- A noncorner point of a lens lies in the interior of its projected box. -/
theorem inside_box (hp : mark p = .inr e) (hn : ¬ Corner e p) :
    M.project e (M.idx p) ∈ interior (box n) := by
  obtain ⟨r,i,rfl⟩ := row_of_mark hp
  have hi : 0 < i := lt_of_le_of_ne (Fin.zero_le i) fun h =>
    hn ⟨r,false,congrArg (rowPt e r) h.symm⟩
  have hj : i < Fin.last _ := lt_of_le_of_ne (Fin.le_last i) fun h =>
    hn ⟨r,true,congrArg (rowPt e r) h⟩
  have hl := run_strict n hi
  have hr := run_strict n hj
  rw [show runX (0 : Step n) = 0 by simp [runX]] at hl
  have hm : rise i < unit n ^ 5 := add_lt_of_neg_right _
    (mul_neg_of_pos_of_neg (Int.ofNat_lt.mpr hi) (sub_neg.mpr (Int.ofNat_lt.mpr hj)))
  have h₀ := rise_pos i
  have ⟨h,h'⟩ := view_row t e true i
  simp only [view, Bool.not_true, ↓reduceIte, Prod.mk.injEq] at h h'
  have castBox (x y z h : ℤ) : ((x : ℝ),(y : ℝ)) ∈ Ioo (0 : ℝ) z ×ˢ Ioo (-(h : ℝ)) h ↔
      (0 < x ∧ x < z) ∧ (-h < y ∧ y < h) := by
    simp only [Set.mem_prod, Set.mem_Ioo, ← Int.cast_neg, Int.cast_lt, Int.cast_pos]
  rw [project, Equiv.symm_apply_apply, box, interior_prod_eq, interior_Icc, interior_Icc,
    ← Int.cast_pow, castBox]
  cases r <;> omega

/-- Crossing is unchanged by passing to the sheared frame. -/
theorem project_cross (e : Slot n) (x y a b : Fin I.1) :
    Crosses (M.project e) x y a b ↔ Crosses (pts I) x y a b := by
  simp only [Crosses, M.project_orient]

/-- Some side of a clean lens cuts a segment from any noncorner point of that lens to
an exterior point, assuming at least three vertices. -/
theorem leave (ht : Clean t) (hn : 3 ≤ I.1) (hp : mark p = .inr e) (hc : ¬ Corner e p)
    {q : Vertex n} (hq : mark q ≠ .inr e) :
    ∃ i j, M.Rim e i j ∧ Crosses (pts I) (M.idx p) (M.idx q) i j := by
  by_contra! h
  apply (M.fence e).endpoint (M.project_gp e (M.gp ht hn) hn)
    (mt (M.in_box ht e q).mp hq) _ (M.inside_box hp hc)
  intro i j hr hcr
  exact h _ _ hr ((M.project_cross e _ _ _ _).mp hcr).swap_left

/-- A segment starting outside a clean lens and crossing one of its internal chords
crosses a rim side, assuming at least three vertices. -/
theorem blocked (ht : Clean t) (hn : 3 ≤ I.1) {a b : Vertex n}
    (hp : mark p ≠ .inr e) (ha : mark a = .inr e) (hb : mark b = .inr e) {y : Fin I.1}
    (hc : Crosses (pts I) (M.idx p) y (M.idx a) (M.idx b)) :
    ∃ i j, M.Rim e i j ∧ Crosses (pts I) (M.idx p) y i j := by
  obtain ⟨i,j,h,h'⟩ := (M.fence e).blocks (M.project_gp e (M.gp ht hn) hn)
    (mt (M.in_box ht _ _).mp hp) ((M.in_box ht _ _).mpr ha) ((M.in_box ht _ _).mpr hb)
    ((M.project_cross e _ _ _ _).mpr hc)
  exact ⟨i,j,h,(M.project_cross e _ _ _ _).mp h'⟩

end Model

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
