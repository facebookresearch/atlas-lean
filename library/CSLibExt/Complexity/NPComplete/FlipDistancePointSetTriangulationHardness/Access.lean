/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.GeneralPosition

/-!
# Access to a lens in an unrestricted flip walk

In clean coordinates an exterior segment crossing an internal chord must join the two hubs.
This leaves only the two kinds of access edge: a hub chord or a spoke to the chain.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Model

open Internal.Geometry

variable {n : ℕ} {t : Coeff n} {e : Slot n} {I : Instance} (M : Model t I)
  {a b x y : Vertex n} {G H : Graph I}

/-- Strict agreement of the two integer determinants excludes a crossing. -/
theorem no_cross (h : Agree (area (site t x) (site t y) (site t a))
    (area (site t x) (site t y) (site t b))) :
    ¬ Crosses (pts I) (M.idx a) (M.idx b) (M.idx x) (M.idx y) := by
  intro hc
  have hs := hc.1
  rw [M.orient, M.orient] at hs
  simp only [Cslib.Algorithms.Lean.Geometry.Straddles, Int.cast_pos, Int.cast_lt_zero] at hs
  unfold Agree at h
  omega

/-- For clean coefficients a chord between two exterior vertices can cross an internal
chord of a lens only if the exterior vertices are its two incident hubs. -/
theorem exterior (ht : Clean t) (ha : mark a = .inr e) (hb : mark b = .inr e)
    (hx : mark x ≠ .inr e) (hy : mark y ≠ .inr e)
    (hc : Crosses (pts I) (M.idx a) (M.idx b) (M.idx x) (M.idx y)) :
    Incident e x ∧ Incident e y := by
  have hull {p : Vertex n} {u : Hull n} (h : mark p = .inl u) : p = .inl u := by
    cases p <;> simp_all only [mark, Sum.inl.injEq, reduceCtorEq]
  have hne : x ≠ y := fun h => hc.distinct.2.1 (congrArg M.idx h)
  by_cases hm : mark x = mark y
  · cases h : mark y with
    | inl u => exact (hne ((hull (hm.trans h)).trans (hull h).symm)).elim
    | inr f =>
      have h₁ : mark a ≠ .inr f := fun he => hy (h.trans (he.symm.trans ha))
      exact (M.no_cross (cluster_side ht (hm.trans h) h hne h₁ (ha.trans hb.symm)) hc).elim
  have hv : area (macroPt t (mark x)) (macroPt t (mark y)) (macroPt t (mark a)) =
      area (macroPt t (mark x)) (macroPt t (mark y)) (macroPt t (mark b)) := by rw [ha,hb]
  rcases lt_trichotomy (area (macroPt t (mark x)) (macroPt t (mark y)) (macroPt t (mark a))) 0
      with h | h | h
  · exact (M.no_cross (.inr ⟨area_neg h, area_neg (hv ▸ h)⟩) hc).elim
  · rw [ha, cycle] at h
    rcases ht.only e _ _ hx.symm hy.symm hm h with ⟨h,k⟩ | ⟨h,k⟩
    · exact ⟨.inl (hull h),.inr (hull k)⟩
    · exact ⟨.inr (hull h),.inl (hull k)⟩
  · exact (M.no_cross (.inl ⟨area_pos h, area_pos (hv ▸ h)⟩) hc).elim

/-- An edge joining an incident hub to a vertex of the lens or to the other hub. -/
def Access (e : Slot n) (G : Graph I) := ∃ x y, Incident e x ∧
  (mark y = .inr e ∨ Incident e y) ∧ G.Adj (M.idx x) (M.idx y)

/-- In clean coordinates, absence of access implies the crossing condition `Free`. -/
theorem free (ht : Clean t) (hn : ¬ M.Access e G) : (M.lens e).Free G := by
  intro a b x y
  obtain ⟨a,rfl⟩ := M.idx.surjective a
  obtain ⟨b,rfl⟩ := M.idx.surjective b
  obtain ⟨x,rfl⟩ := M.idx.surjective x
  obtain ⟨y,rfl⟩ := M.idx.surjective y
  simp only [lens, Lens.RealRank, Equiv.symm_apply_apply]
  intro ha hb ra rb he hc
  obtain ⟨i,rfl⟩ := row_actual ha ra.1 ra.2
  obtain ⟨j,rfl⟩ := row_actual hb rb.1 rb.2
  have actual (z : Vertex n) (hz : mark z = .inr e) :
      (∃ r, row t e r z) ∧ 0 ≤ rank t e z ∧ rank t e z ≤ span n := by
    obtain ⟨r,k,rfl⟩ := row_of_mark hz
    rw [rank_row]
    exact ⟨⟨r,.inl ⟨k,rfl⟩⟩,by omega,by omega⟩
  by_cases hx : mark x = .inr e
  · exact ⟨(actual _ hx).1, labeled ht (fun h => hn ⟨y,x,h,.inl hx,he.symm⟩),
      .inl (actual _ hx).2⟩
  by_cases hy : mark y = .inr e
  · exact ⟨labeled ht (fun h => hn ⟨x,y,h,.inl hy,he⟩), (actual _ hy).1,
      .inr (actual _ hy).2⟩
  obtain ⟨hl,hr⟩ := M.exterior ht rfl rfl hx hy hc
  exact (hn ⟨x,y,hl,.inr hr,he⟩).elim

/-- In a clean configuration on at least three points, a walk of fewer than `span n ^ 2`
flips from a triangulation with all minus witnesses to a graph with all plus witnesses
visits a state with a hub chord or a spoke from an incident hub to the lens. -/
theorem access (ht : Clean t) (hn : 3 ≤ I.1) (hg : IsTriangulation I G)
    (w : (flipGraph I).Walk G H) (hw : w.length < span n * span n)
    (hs : ∀ k, (M.lens e).Minus G k) (hf : ∀ k, (M.lens e).Plus H k) :
    ∃ T ∈ w.support, M.Access e T := by
  by_contra! h
  exact hw.not_ge (Lens.walk_bound (M.gp ht hn) (M.ordered ht e) hg w
    (fun T hT => M.free ht (h T hT)) hs hf)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Model
