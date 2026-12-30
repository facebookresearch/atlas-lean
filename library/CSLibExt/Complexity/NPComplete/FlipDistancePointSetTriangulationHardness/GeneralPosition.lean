/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Extremes

/-!
# General position and chords seen from another cluster

For clean coefficients and two distinct points in one lens, each other cluster lies
strictly on one side of their line.
With three different macro points, the only equality to resolve is that of a center and
its two hubs. A genuine row point has nonzero height above that line.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {n : ℕ} {t : Coeff n} {e : Slot n} {a b c x y : Vertex n}

/-- Two strictly positive or two strictly negative integers. -/
def Agree (x y : ℤ) := (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)

private theorem flip_agree {x y : ℤ} (h : Agree x y) : Agree (-x) (-y) := by
  unfold Agree at *
  omega

/-- A vertex with a center as its macro point is in one of the two rows of that lens. -/
theorem row_of_mark (h : mark a = .inr e) : ∃ r i, a = rowPt e r i := by
  rcases a with p | ⟨f,r,i⟩
  · contradiction
  · obtain rfl : f = e := Sum.inr.inj h
    exact ⟨r,i,rfl⟩

private theorem turn {r : Bool} {i j : Step n} (ht : Clean t) (h : i < j)
    (hx : mark x ≠ .inr e) (hxy : mark x = mark y) :
    Agree (area (localPt i true) (localPt j true) (view t e r x))
      (area (localPt i true) (localPt j true) (view t e r y)) := by
  have hu : 0 < unit n ^ 5 := pow_pos (unit_pos n) _
  have cases' (p : Vertex n) (hp : mark p = mark x) :
      (0 < residual t e (mark x) ∧ 2 * unit n ^ 5 < dy t e p) ∨
      (residual t e (mark x) < 0 ∧ dy t e p < -(2 * unit n ^ 5)) ∨
      (residual t e (mark x) = 0 ∧ dy t e p = 0) := by
    by_cases hi : Incident e p
    · refine .inr (.inr ⟨?_, hub_height t hi⟩)
      rw [← hp, residual]
      rcases hi with rfl | rfl
      · exact sub_eq_zero.mpr (on_chord t e _ (.inl rfl))
      · exact sub_eq_zero.mpr (on_chord t e _ (.inr rfl))
    · have hc := dy_far ht (hp ▸ hx : mark p ≠ .inr e) hi
      rw [hp] at hc
      exact hc.imp_right Or.inl
  have dx' := cases' x rfl
  have dy' := cases' y hxy.symm
  have signs : ((view t e r x).2 ≤ 0 ∧ (view t e r y).2 ≤ 0) ∨
      (2 * unit n ^ 5 < (view t e r x).2 ∧ 2 * unit n ^ 5 < (view t e r y).2) := by
    cases r <;> simp only [view, Bool.false_eq_true, ↓reduceIte] <;> omega
  have sx := secant h (y := (view t e r x).2) (dx_bound t e x)
  have sy := secant h (y := (view t e r y).2) (dx_bound t e y)
  exact signs.elim (fun z => .inr ⟨sx.1 z.1,sy.1 z.2⟩) (fun z => .inl ⟨sx.2 z.1,sy.2 z.2⟩)

/-- Any two vertices with the same macro point outside a lens are on the same strict
side of each chord joining two distinct points in the lens, for clean coefficients. -/
theorem cluster_side (ht : Clean t) (ha : mark a = .inr e) (hb : mark b = .inr e)
    (hne : a ≠ b) (hx : mark x ≠ .inr e) (hxy : mark x = mark y) :
    Agree (area (site t a) (site t b) (site t x)) (area (site t a) (site t b) (site t y)) := by
  obtain ⟨r,i,rfl⟩ := row_of_mark ha
  obtain ⟨s,j,rfl⟩ := row_of_mark hb
  suffices hv : Agree
      (area (view t e r (rowPt e r i)) (view t e r (rowPt e s j)) (view t e r x))
      (area (view t e r (rowPt e r i)) (view t e r (rowPt e s j)) (view t e r y)) by
    rw [view_area, view_area] at hv
    cases r
    · simpa using flip_agree hv
    · exact hv
  rw [(view_row t e r i).1]
  by_cases hr : s = r
  · subst s
    rw [(view_row t e r j).1]
    rcases lt_or_gt_of_ne (show i ≠ j from fun h => hne (h ▸ rfl)) with h | h
    · exact turn ht h hx hxy
    · rw [reverse, reverse _ _ (view t e r y)]
      exact flip_agree (turn ht h hx hxy)
  · obtain rfl : s = !r := by cases s <;> cases r <;> simp_all
    rw [(view_row t e r j).2]
    have hx' := bridge ht hx r i j
    have hy' := bridge ht (show mark y ≠ .inr e by rw [← hxy]; exact hx) r i j
    rw [← hxy] at hy'
    rcases hx' with ⟨h,h'⟩ | ⟨h,h'⟩
    · exact .inr ⟨h',(hy'.resolve_right fun k => h.not_ge k.1.le).2⟩
    · exact .inl ⟨h',(hy'.resolve_left fun k => h.not_ge k.1.le).2⟩

private theorem one_mark (ht : Clean t) (ha : mark a = .inr e) (hb : mark b ≠ .inr e)
    (hc : mark c ≠ .inr e) (hbc : mark b ≠ mark c)
    (he : area (macroPt t (mark a)) (macroPt t (mark b)) (macroPt t (mark c)) = 0) :
    area (site t a) (site t b) (site t c) ≠ 0 := by
  obtain ⟨r,i,rfl⟩ := row_of_mark ha
  rw [ha] at he
  have ends (p : Vertex n) (h : mark p = .inl (hub e.lo) ∨ mark p = .inl (hub e.hi)) :
      Incident e p := by
    cases p with
    | inl u => simpa [Incident, mark] using h
    | inr => simp [mark] at h
  have h : Incident e b ∧ Incident e c := by
    rcases ht.only e _ _ hb.symm hc.symm hbc he with ⟨h,k⟩ | ⟨h,k⟩
    · exact ⟨ends _ (.inl h),ends _ (.inr k)⟩
    · exact ⟨ends _ (.inr h),ends _ (.inl k)⟩
  have hx : dx t e b ≠ dx t e c := by
    unfold dx
    intro hd
    have hs := sub_left_inj.mp hd
    rcases lt_or_gt_of_ne (show (macroPt t (mark b)).1 ≠ (macroPt t (mark c)).1 from
      fun h => hbc (ht.inj h)) with hl | hl
    · exact (x_lt hl).ne hs
    · exact (x_lt hl).ne hs.symm
  have hv : area (view t e r b) (view t e r c) (view t e r (rowPt e r i)) ≠ 0 := by
    rw [(view_row t e r i).1]
    simpa [area, view, hub_height t h.1, hub_height t h.2] using
      mul_ne_zero (sub_ne_zero.mpr hx.symm) (rise_pos i).ne'
  rw [view_area, cycle] at hv
  split at hv
  · exact hv
  · exact neg_ne_zero.mp hv

private theorem one_lens (t : Coeff n) (ha : mark a = .inr e) (hb : mark b = .inr e)
    (hc : mark c = .inr e) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    area (site t a) (site t b) (site t c) ≠ 0 := by
  have pair (r s : Bool) (i j k : Step n) (h₁ : rowPt e r i ≠ rowPt e r j)
      (h₂ : rowPt e r j ≠ rowPt e s k) (h₃ : rowPt e r i ≠ rowPt e s k) :
      area (site t (rowPt e r i)) (site t (rowPt e r j)) (site t (rowPt e s k)) ≠ 0 := by
    suffices hv : area (view t e r (rowPt e r i)) (view t e r (rowPt e r j))
        (view t e r (rowPt e s k)) ≠ 0 by
      rw [view_area] at hv
      split at hv
      · exact hv
      · exact neg_ne_zero.mp hv
    rw [(view_row t e r i).1, (view_row t e r j).1]
    have hij : i ≠ j := fun h => h₁ (h ▸ rfl)
    by_cases hs : s = r
    · subst s
      rw [(view_row t e r k).1]
      change area (localPt i true) (localPt j true) (localPt k true) ≠ 0
      rw [bend]
      have neq {u v : Step n} (h : rowPt e r u ≠ rowPt e r v) : (v.val : ℤ) - u.val ≠ 0 :=
        sub_ne_zero.mpr fun he => h (congrArg (rowPt e r) (Fin.ext (Int.ofNat_injective he.symm)))
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (unit_pos n).ne')
        (neq h₁)) (neq h₃)) (neq h₂)
    · obtain rfl : s = !r := by cases s <;> cases r <;> simp_all
      rw [(view_row t e r k).2]
      have hx : |runX k| ≤ 2 * bound n * unit n ^ 6 := by
        have he := congrArg Prod.fst (view_row t e r k).1
        rw [← show dx t e (rowPt e r k) = runX k from he]
        exact dx_bound _ _ _
      rcases lt_or_gt_of_ne hij with h | h
      · exact ((secant h hx).1 (neg_nonpos.mpr (rise_pos k).le)).ne
      · rw [reverse]
        exact neg_ne_zero.mpr ((secant h hx).1 (neg_nonpos.mpr (rise_pos k).le)).ne
  obtain ⟨r,i,rfl⟩ := row_of_mark ha
  obtain ⟨s,j,rfl⟩ := row_of_mark hb
  obtain ⟨u,k,rfl⟩ := row_of_mark hc
  rcases (show r = s ∨ s = u ∨ u = r by cases r <;> cases s <;> cases u <;> decide) with
    rfl | rfl | rfl
  · exact pair _ _ _ _ _ hab hbc hac
  · rw [← cycle]; exact pair _ _ _ _ _ hbc hac.symm hab.symm
  · rw [cycle]; exact pair _ _ _ _ _ hac.symm hab hbc.symm

/-- Every triple of distinct vertices has nonzero integer determinant for clean coefficients. -/
theorem site_general (ht : Clean t) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    area (site t a) (site t b) (site t c) ≠ 0 := by
  have hull {p : Vertex n} {u : Hull n} (hp : mark p = .inl u) : p = .inl u := by
    cases p <;> simp_all only [mark, Sum.inl.injEq, reduceCtorEq]
  have same {p q z : Vertex n} (hpq : p ≠ q) (hqz : q ≠ z) (hpz : p ≠ z)
      (h : mark p = mark q) : area (site t p) (site t q) (site t z) ≠ 0 := by
    cases he : mark q with
    | inl u => exact (hpq ((hull (h.trans he)).trans (hull he).symm)).elim
    | inr e =>
      by_cases hz : mark z = .inr e
      · exact one_lens t (h.trans he) he hz hpq hqz hpz
      · rcases cluster_side ht (h.trans he) he hpq hz rfl with ⟨hl,_⟩ | ⟨hl,_⟩
        · exact hl.ne'
        · exact hl.ne
  by_cases h₁ : mark a = mark b
  · exact same hab hbc hac h₁
  by_cases h₂ : mark b = mark c
  · rw [← cycle]; exact same hbc hac.symm hab.symm h₂
  by_cases h₃ : mark c = mark a
  · rw [cycle]; exact same hac.symm hab hbc.symm h₃
  rcases lt_trichotomy (area (macroPt t (mark a)) (macroPt t (mark b)) (macroPt t (mark c))) 0
      with h | h | h
  · exact (area_neg h).ne
  · cases ha : mark a with
    | inr e => exact one_mark ht ha (ha ▸ Ne.symm h₁) (ha ▸ h₃) h₂ h
    | inl u =>
      cases hb : mark b with
      | inr e =>
        rw [← cycle] at h ⊢
        exact one_mark ht hb (hb ▸ Ne.symm h₂) (hb ▸ h₁) h₃ h
      | inl v =>
        cases hc : mark c with
        | inr e =>
          rw [cycle] at h ⊢
          exact one_mark ht hc (hc ▸ Ne.symm h₃) (hc ▸ h₂) h₁ h
        | inl w =>
          obtain rfl := hull ha
          obtain rfl := hull hb
          obtain rfl := hull hc
          have ne {p q : Hull n} (hn : (Sum.inl p : Vertex n) ≠ .inl q) :
              baseX q - baseX p ≠ 0 := sub_ne_zero.mpr fun he => hn
                (congrArg Sum.inl (base_injective he.symm))
          have hs : (↑(3 * scale n : ℕ) : ℤ) ≠ 0 := by have := scale_pos n; positivity
          have ht' := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs)
            (ne hab)) (ne hac)) (ne hbc)
          apply (ht' (by
            convert h using 1
            simp only [area, macroPt, mark, parabola, Prod.smul_mk, smul_eq_mul]
            ring)).elim
  · exact (area_pos h).ne'

/-- A numbered clean configuration with at least three vertices is in general position. -/
theorem Model.gp {I : Instance} (M : Model t I) (ht : Clean t) (hn : 3 ≤ I.1) :
    GeneralPosition (pts I) := by
  have strict (a b c : Fin I.1) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
      Orient (pts I) a b c ≠ 0 := by
    obtain ⟨a,rfl⟩ := M.idx.surjective a
    obtain ⟨b,rfl⟩ := M.idx.surjective b
    obtain ⟨c,rfl⟩ := M.idx.surjective c
    rw [M.orient, Int.cast_ne_zero]
    exact site_general ht (fun he => hab (congrArg M.idx he)) (fun he => hbc (congrArg M.idx he))
      (fun he => hac (congrArg M.idx he))
  constructor
  · intro a b h
    by_contra hn'
    obtain ⟨c,hca,hcb⟩ := Fin.exists_ne_and_ne_of_two_lt a b hn
    apply strict c a b hca hn' hcb
    unfold Orient
    rw [h]
    exact orient_self_mid _ _ _
  · intro a b c hab hbc hac h
    exact strict a b c hab hbc hac ((collinear_iff_cross_eq_zero _ _ _).mp h)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
