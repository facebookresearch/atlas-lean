/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Leg

/-!
# The side of a lens from which the traversal starts

The lower-index hub is to the left of every bridge and the higher-index hub is to
the right. In both cases the hub lies on the inner side of each row secant.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {n : ℕ} {I : Instance} {t : Coeff n}

/-- Choose the low or high endpoint according to the side of the lens. -/
def pole (e : Slot n) (s : Bool) := if s then e.hi else e.lo

/-- Row indices in traversal order, from the left or from the right. -/
def travel (s : Bool) (i : Step n) : Step n := if s then i.rev else i

/-- The traversal begins at the specified end and finishes at the other one. -/
theorem travel_ends (n : ℕ) (s : Bool) : travel s (0 : Step n) = endAt n s ∧
    travel s (Fin.last (span n)) = endAt n (!s) := by
  cases s <;> simp [travel,endAt]

/-- Both orders enumerate the full row once. -/
theorem travel_bij (n : ℕ) (s : Bool) : Function.Bijective (travel (n := n) s) := by
  cases s
  · exact Function.bijective_id
  · exact Fin.rev_bijective

namespace Model

variable (M : Model t I) (e : Slot n) (s : Bool)

/-- The selected incident hub, in the ambient numbering. -/
abbrev apex := M.idx (.inl (hub (pole e s)))

private theorem between_hubs (t : Coeff n) (e : Slot n) :
    (macroPt t (.inl (hub e.lo))).1 < (macroPt t (.inr e)).1 ∧
    (macroPt t (.inr e)).1 < (macroPt t (.inl (hub e.hi))).1 := by
  have hs := scale_pos n
  have h := num_bounds t e
  have hb : num t e ≤ 3 * scale n := by omega
  have hx : baseX (hub e.lo) < baseX (hub e.hi) := by
    have hi := Nat.mul_lt_mul_of_pos_left
      (Nat.add_lt_add_right (show e.lo.val < e.hi.val from e.lt) 1)
      (show 0 < stride n by unfold stride; positivity)
    simp only [baseX,hub,Nat.zero_ne_one,↓reduceIte]
    omega
  have h₁ := mul_pos (show (0 : ℤ) < num t e by omega) (sub_pos.mpr hx)
  have h₂ := mul_pos (show (0 : ℤ) < (↑(3 * scale n : ℕ) : ℤ) - num t e by omega) (sub_pos.mpr hx)
  simp only [macroPt, parabola, Prod.fst_add, Prod.smul_mk, smul_eq_mul, Int.natCast_sub hb]
  constructor <;> linarith

/-- The bridge determinant at the left hub is negative and at the right hub positive,
for a clean model. -/
theorem apex_bridge (ht : Clean t) (i j : Step n) :
    Lens.Side (!s) (Orient (pts I) (M.atStep e true i) (M.atStep e false j) (M.apex e s)) := by
  have h := bridge (e := e) (p := .inl (hub (pole e s))) ht (by simp [mark]) true i j
  have hv := view_area t e true (rowPt e true i) (rowPt e (!true) j) (.inl (hub (pole e s)))
  rw [(view_row t e true i).1, (view_row t e true j).2, ite_eq_left rfl,Bool.not_true] at hv
  unfold localPt at h
  simp only [Bool.false_eq_true, ↓reduceIte, hv, mark] at h
  rw [atStep,atStep,apex,M.orient]
  obtain ⟨hl,hr⟩ := between_hubs t e
  cases s
  · exact Int.cast_lt_zero.mpr (h.resolve_right fun he => hl.not_ge he.1.le).2
  · exact Int.cast_pos.mpr (h.resolve_left fun he => hr.not_ge he.1.le).2

/-- Every increasing row chord sees both hubs on its inner side. -/
theorem apex_chord (r : Bool) {i j : Step n} (h : i < j) :
    Lens.Side r (Orient (pts I) (M.atStep e r i) (M.atStep e r j) (M.apex e s)) := by
  apply M.side (e := e)
  rw [(view_row t e r i).1,(view_row t e r j).1]
  have hi : Incident e (.inl (hub (pole e s))) := by
    cases s
    · exact .inl rfl
    · exact .inr rfl
  have hy : (view t e r (.inl (hub (pole e s)))).2 ≤ 0 := by simp [view,hub_height t hi]
  exact (secant h (dx_bound t e _)).1 hy

/-- A point outside a clean lens lies strictly on the same side of all upper-to-lower
bridges. -/
theorem exterior_sign (ht : Clean t) {x : Fin I.1} (hx : x ∉ M.chain e) :
    ∃ r, ∀ i j, Lens.Side r (Orient (pts I) (M.atStep e true i) (M.atStep e false j) x) := by
  obtain ⟨p,rfl⟩ := M.idx.surjective x
  change mark (M.idx.symm (M.idx p)) ≠ .inr e at hx
  rw [M.idx.symm_apply_apply] at hx
  have side (i j : Step n) := bridge ht hx true i j
  have hv (i j : Step n) := view_area t e true (rowPt e true i) (rowPt e (!true) j) p
  have turn (i j : Step n) :
      area (localPt i true) (localPt j false) (view t e true p) =
        area (site t (rowPt e true i)) (site t (rowPt e false j)) (site t p) := by
    have h := hv i j
    rw [(view_row t e true i).1,(view_row t e true j).2] at h
    exact h
  by_cases h : before t e p
  · refine ⟨true,fun i j => ?_⟩
    rw [atStep,atStep,M.orient,← turn]
    exact Int.cast_lt_zero.mpr ((side i j).resolve_right fun he => h.not_ge he.1.le).2
  · refine ⟨false,fun i j => ?_⟩
    rw [atStep,atStep,M.orient,← turn]
    exact Int.cast_pos.mpr ((side i j).resolve_left fun he => h he.1).2

end Model

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
