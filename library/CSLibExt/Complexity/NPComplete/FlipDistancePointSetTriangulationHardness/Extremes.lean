/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Rows

/-!
# Orientation of extended rows

Reflecting in the sheared frame lets us check both rows by one argument. A secant
with one virtual end is tested by looking at a bridge or an ordinary secant from the
actual end. When two exterior vertices are on the same side of a chain, compare their
heights to that of the genuine point.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

variable {n : ℕ} {t : Coeff n} {e : Slot n} {r : Bool} {a b c : Vertex n} {i j : Step n}

/-- The determinant is unchanged under a cyclic permutation. -/
theorem cycle (a b c : ℤ × ℤ) : area b c a = area a b c := by
  unfold area
  ring

/-- Interchanging two arguments reverses the determinant. -/
theorem reverse (a b c : ℤ × ℤ) : area b a c = -area a b c := by
  unfold area
  ring

private theorem side_left (ht : Clean t) (ha : mark a ≠ .inr e)
    (hr : rank t e a < i.val) (r : Bool) :
    (view t e r a).1 < runX i ∧
    ∀ j : Step n, area (localPt i true) (localPt j false) (view t e r a) < 0 := by
  have hl : before t e a := by rw [rank_ext t ha] at hr; split at hr <;> first | assumption | omega
  have hu : 0 < unit n ^ 6 := pow_pos (unit_pos n) _
  have hx := (dx_far ht ha i).resolve_right (fun h => hl.not_ge h.1.le)
  exact ⟨show dx t e a < runX i by omega,
    fun j => ((bridge ht ha r i j).resolve_right (fun h => hl.not_ge h.1.le)).2⟩

private theorem side_right (ht : Clean t) (ha : mark a ≠ .inr e)
    (hr : (i.val : ℤ) < rank t e a) (r : Bool) :
    runX i < (view t e r a).1 ∧
    ∀ j : Step n, 0 < area (localPt i true) (localPt j false) (view t e r a) := by
  have hl : ¬ before t e a := by
    rw [rank_ext t ha] at hr
    split at hr <;> first | assumption | omega
  have hu : 0 < unit n ^ 6 := pow_pos (unit_pos n) _
  have hx := (dx_far ht ha i).resolve_left (fun h => hl h.1)
  exact ⟨show runX i < dx t e a by omega,
    fun j => ((bridge ht ha r i j).resolve_left (fun h => hl h.1)).2⟩

private theorem between_high {x y z : ℤ × ℤ} (hl : x.1 < z.1) (hr : z.1 < y.1)
    (ha : z.2 < x.2) (hb : z.2 < y.2) : area x y z < 0 := by
  rw [cycle z x y, area]
  exact sub_neg.mpr ((mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sub_pos.mpr hb)).trans
    (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hr)))

private theorem same_left {x y z : ℤ × ℤ} (hl : x.1 < z.1) (hr : y.1 < z.1)
    (ha : z.2 < x.2) (hb : y.2 < z.2) : area x z y < 0 := by
  rw [← cycle x z y, area]
  exact sub_neg.mpr ((mul_neg_of_neg_of_pos (sub_neg.mpr hr) (sub_pos.mpr ha)).trans
    (mul_pos_of_neg_of_neg (sub_neg.mpr hb) (sub_neg.mpr hl)))

private theorem same_right {x y z : ℤ × ℤ} (hl : z.1 < x.1) (hr : z.1 < y.1)
    (ha : z.2 < x.2) (hb : y.2 < z.2) : area z x y < 0 := by
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr hb)).trans
    (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hr)))

private theorem real_between (ht : Clean t) (ha : row t e r a) (hb : row t e r b)
    (h₁ : rank t e a < i.val) (h₂ : (i.val : ℤ) < rank t e b) :
    area (view t e r a) (view t e r b) (localPt i true) < 0 := by
  have hi (u : Vertex n) (hu : 2 * unit n ^ 5 < (view t e r u).2) :
      (localPt i true).2 < (view t e r u).2 := by
    change rise i < _
    linarith [rise_pos i, (rise_bounds i).2]
  have hs {x y : Step n} (hxy : (x.val : ℤ) < y.val) (u : Vertex n)
      (hu : 2 * unit n ^ 5 < (view t e r u).2) :
      0 < area (localPt x true) (localPt y true) (view t e r u) :=
    (secant (i := x) (j := y) (Int.ofNat_lt.mp hxy) (dx_bound t e u)).2 hu
  rcases ha with ⟨j,rfl⟩ | ⟨ha,ha'⟩ <;> rcases hb with ⟨k,rfl⟩ | ⟨hb,hb'⟩
  · rw [rank_row] at h₁ h₂
    rw [(view_row t e r j).1, (view_row t e r k).1]
    change area (localPt j true) (localPt k true) _ < 0
    rw [bend]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (pow_pos (unit_pos n) _)
      (sub_pos.mpr (h₁.trans h₂))) (sub_pos.mpr h₁)) (sub_neg.mpr h₂)
  · rw [rank_row] at h₁
    rw [(view_row t e r j).1, cycle, reverse]
    exact neg_neg_iff_pos.mpr (hs h₁ _ hb')
  · rw [rank_row] at h₂
    rw [(view_row t e r k).1, ← cycle, reverse]
    exact neg_neg_iff_pos.mpr (hs h₂ _ ha')
  · exact between_high (side_left ht ha h₁ r).1 (side_right ht hb h₂ r).1 (hi _ ha') (hi _ hb')

private theorem real_across (ht : Clean t) (ha : row t e r a) (hb : row t e r b)
    (h : rank t e a < rank t e b) (i : Step n) :
    area (view t e r a) (view t e r b) (localPt i false) < 0 := by
  rcases ha with ⟨j,rfl⟩ | ⟨ha,ha'⟩ <;> rcases hb with ⟨k,rfl⟩ | ⟨hb,hb'⟩
  · rw [rank_row, rank_row] at h
    rw [(view_row t e r j).1, (view_row t e r k).1]
    have hx : |runX i| ≤ 2 * bound n * unit n ^ 6 := by
      have he := congrArg Prod.fst (view_row t e r i).1
      rw [← show dx t e (rowPt e r i) = runX i from he]
      exact dx_bound _ _ _
    exact (secant (i := j) (j := k) (Int.ofNat_lt.mp h) hx).1 (neg_nonpos.mpr (rise_pos i).le)
  · rw [rank_row] at h
    rw [(view_row t e r j).1, cycle, reverse]
    exact neg_neg_iff_pos.mpr ((side_right ht hb h r).2 i)
  · rw [rank_row] at h
    rw [(view_row t e r k).1, ← cycle]
    exact (side_left ht ha h r).2 i
  · have hv := rank_ext t ha
    have hw := rank_ext t hb
    have h₁ : rank t e a < i.val := by split at hv <;> split at hw <;> omega
    have h₂ : (i.val : ℤ) < rank t e b := by split at hv <;> split at hw <;> omega
    have hu : 0 < unit n ^ 5 := pow_pos (unit_pos n) _
    refine between_high (side_left ht ha h₁ r).1 (side_right ht hb h₂ r).1 ?_ ?_ <;>
      change -rise i < _ <;> linarith [rise_pos i]

private theorem virtual_across (ht : Clean t) (ha : row t e r a) (hb : row t e r b)
    (h : rank t e a < rank t e b) (hc : mark c ≠ .inr e)
    (hl : 2 * unit n ^ 5 < (view t e (!r) c).2)
    (ha' : mark a ≠ .inr e → rank t e a = rank t e c)
    (hb' : mark b ≠ .inr e → rank t e b = rank t e c) :
    area (view t e r a) (view t e r b) (view t e r c) < 0 := by
  have hu : 0 < unit n ^ 5 := pow_pos (unit_pos n) _
  have hy : (view t e r c).2 < 0 := by
    cases r <;> simp only [view, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] at hl ⊢ <;> omega
  rcases ha with ⟨i,rfl⟩ | ⟨ha,hh⟩ <;> rcases hb with ⟨j,rfl⟩ | ⟨hb,hk⟩
  · rw [rank_row, rank_row] at h
    rw [(view_row t e r i).1, (view_row t e r j).1]
    exact (secant (i := i) (j := j) (Int.ofNat_lt.mp h) (dx_bound t e c)).1 hy.le
  · rw [rank_row] at h
    rw [(view_row t e r i).1]
    refine same_right (side_right ht hb h r).1 (side_right ht hc (h.trans_eq (hb' hb)) r).1
      ?_ (hy.trans (rise_pos i))
    linarith [(rise_bounds i).2]
  · rw [rank_row] at h
    rw [(view_row t e r j).1]
    refine same_left (side_left ht ha h r).1 (side_left ht hc ((ha' ha).symm.trans_lt h) r).1
      ?_ (hy.trans (rise_pos j))
    linarith [(rise_bounds j).2]
  · exact (h.ne ((ha' ha).trans (hb' hb).symm)).elim

/-- The extended rows of each lens of a clean numbered configuration obey the two
order-sign conditions for the cut bound. -/
theorem Model.ordered {I : Instance} (M : Model t I) (ht : Clean t) (e : Slot n) :
    (M.lens e).Ordered := by
  have hv {a : Vertex n} (ha : mark a ≠ .inr e) :
      ¬ (0 ≤ rank t e a ∧ rank t e a ≤ span n) := by
    rw [rank_ext t ha]; split <;> omega
  constructor
  · intro r a b c
    obtain ⟨a,rfl⟩ := M.idx.surjective a
    obtain ⟨b,rfl⟩ := M.idx.surjective b
    obtain ⟨c,rfl⟩ := M.idx.surjective c
    simp only [lens, Lens.Fits, Lens.RealRank, Equiv.symm_apply_apply]
    intro ha hb hc h hf
    apply M.side (e := e)
    rcases hc with ⟨i,rfl⟩ | ⟨hc,hl⟩
    · rw [(view_row t e r i).2]
      exact real_across ht ha hb h i
    · obtain ⟨_,h₁,h₂⟩ := hf.resolve_left (hv hc)
      exact virtual_across ht ha hb h hc hl (fun h => h₁.resolve_left (hv h))
        (fun h => h₂.resolve_left (hv h))
  · intro r a b c
    obtain ⟨a,rfl⟩ := M.idx.surjective a
    obtain ⟨b,rfl⟩ := M.idx.surjective b
    obtain ⟨c,rfl⟩ := M.idx.surjective c
    have ha' := (M.lens e).range r (M.idx a)
    have hb' := (M.lens e).range r (M.idx b)
    simp only [lens, Equiv.symm_apply_apply] at ha' hb' ⊢
    intro ha hb hc h₁ h₂
    have h₃ := ha' ha
    have h₄ := hb' hb
    obtain ⟨i,rfl⟩ := row_actual hc (by omega) (by omega)
    rw [rank_row] at h₁ h₂
    apply M.side (e := e)
    rw [(view_row t e r i).1]
    exact real_between ht ha hb h₁ h₂

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
