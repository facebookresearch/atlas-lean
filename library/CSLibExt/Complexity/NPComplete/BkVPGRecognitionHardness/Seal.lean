/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Pin

/-!
# Touching doors and sealing

In a good system of faces, a host touching the wall of its first door is at level at most `1` there,
and touching that of its last door at level at least `m`, if these doors are sides of the expected
faces only. If the last door leads out of the faces, a host that is at level at most `1` somewhere
is on the side of no face at its top level; so a path off all loops that meets two such hosts whose
chains share no face meets each of them at its top level.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition StatMech.Lattice

namespace MeshDrawing

namespace FaceSys

variable {α β : Type} {D : MeshDrawing α β} {ends : β → α × α}
  {ι : Type} {S : FaceSys D ends ι}

/- Along a chain off all loops, each side is kept. -/
private theorem ptIn_chain {w : List (ℕ × ℕ)} (hw : w.IsChain GridAdj)
    (hoff : ∀ c ∈ w, ∀ F, c ∉ S.loop F)
    (F : ι) : ∀ c ∈ w, ∀ d ∈ w, S.PtIn F c ↔ S.PtIn F d := by
  intro c hc d hd
  have h := wind_chain_off (closed_csteps (S.loop F)) (S.simple F).adj hw (fun x hx e he =>
    ⟨fun h => hoff x hx F (h ▸ (mem_csteps he).1), fun h => hoff x hx F (h ▸ (mem_csteps he).2)⟩)
    c hc d hd
  unfold PtIn CellIn
  rw [h]
  exact ⟨fun h' => ⟨hoff d hd F, h'.2⟩, fun h' => ⟨hoff c hc F, h'.2⟩⟩

/- In a good system, let `e` be a side of `F` and of no other face, and let the connectors on `e` be
only those of its two ends. Then every point of the wall of `e` is on a loop, on the side of `F`, or
on the side of no face. -/
private theorem wall_side1 (hG : S.Good) {F : ι} {j : Fin 4}
    (honly : ∀ F'', S.IsEdge F'' (S.ce F j) → F'' = F)
    (hends : ∀ z, D.ok (.conn z (S.ce F j)) → z = (ends (S.ce F j)).1 ∨ z = (ends (S.ce F j)).2) :
    ∀ c ∈ D.wall (.edge (S.ce F j)), (∀ F'', c ∉ S.loop F'') →
      S.PtIn F c ∨ ∀ F'', ¬ S.PtIn F'' c := by
  set e := S.ce F j
  have hok : D.ok (.edge e) := (D.okc _ _ (S.hok F j).1).2
  have hW := D.path (.edge e) hok
  have hw : ∀ c ∈ D.wall (.edge e), ∀ w, D.ok w → c ∈ D.wall w →
      w = .edge e ∨ w = .conn (ends e).1 e ∨ w = .conn (ends e).2 e := by
    intro c hc w hw hcw
    by_cases h1 : w = .edge e
    · exact .inl h1
    by_cases h2 : (MWall.edge e).Adj w
    · cases w with
      | vert z => simp [MWall.Adj] at h2
      | edge f => simp [MWall.Adj] at h2
      | conn z f =>
        simp only [MWall.Adj] at h2
        subst h2
        rcases hends z hw with rfl | rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
    · exact absurd hcw (D.disj _ _ hok hw (Ne.symm h1) h2 c hc)
  have hg := gend_mem (D := D) (S.inc F j).1 (S.hok F j).1 (S.hok F j).2 (z := (ends e).1)
    (.inl rfl)
  have hgW : D.gend ends (ends e).1 e ∈ D.wall (.edge e) :=
    (D.gamma_props _ _ _ (S.inc F j).1 (S.hok F j).1
      (S.hok F j).2).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2 _ hg
  obtain ⟨t0, ht0, hgt⟩ := List.mem_iff_getElem.mp hgW
  intro c hc hoff
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
  refine propagate hW.2.2 (fun c => ∀ F'', c ∉ S.loop F'')
    (fun c => S.PtIn F c ∨ ∀ F'', ¬ S.PtIn F'' c)
    (fun c _ d _ hc hd hcd => ?_) (fun c hcW d _ hc hd hcd => ?_) ht0
    (fun h => h F (by rw [hgt]; exact S.gam_loop j _ hg)) t ht hoff
  · obtain ⟨g, hg1, hg2⟩ := common_face hcd
    have k : ∀ F'', S.PtIn F'' c ↔ S.PtIn F'' d := fun F'' => by
      unfold PtIn
      rw [← cellIn_around (hc F'') hg1, ← cellIn_around (hd F'') hg2]
      exact ⟨fun h => ⟨hd F'', h.2⟩, fun h => ⟨hc F'', h.2⟩⟩
    simp only [k]
  · push Not at hc
    obtain ⟨F₁, hF₁⟩ := hc
    obtain ⟨g, hg1, hg2⟩ := common_face hcd
    by_cases hin : S.PtIn F d
    · exact .inl hin
    · right
      intro F'' hF''
      by_cases hFF : F'' = F
      · exact hin (hFF ▸ hF'')
      · have hcoff : c ∉ S.loop F'' := fun hl => hFF (honly F'' (S.isEdge_of_walls hl (hw c hcW)))
        have hcnet : S.net c := by
          obtain ⟨k, hk⟩ := S.mem_loop.mp hF₁
          exact ⟨_, k, hk⟩
        exact S.not_cellIn_of_rest hG ⟨hcnet, hcoff⟩ g hg1 ((cellIn_around (hd _) hg2).mpr hF''.2)

namespace Noodle

variable {N : S.Noodle}

private theorem pos_inl_top {u : List (ℕ × ℕ)} {t : ℕ} (h : pos N u t = .inl (N.m + 1)) :
    (¬ ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD t (0, 0) ∈ D.gam ends (N.E r)) ∧
      ∀ r ≤ N.m, ¬ S.PtIn (N.F r) (u.getD t (0, 0)) := by
  unfold pos at h
  split_ifs at h with h1 h2
  · simp only [Sum.inl.injEq] at h
    have := h2.choose_spec.1; omega
  · push Not at h2
    exact ⟨h1, h2⟩

private theorem door_of_wall {c : ℕ × ℕ} {r r' : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ N.m + 1)
    (h1' : 1 ≤ r') (h2' : r' ≤ N.m + 1) (hc : c ∈ D.wall (.edge (N.E r)))
    (hc' : c ∈ D.gam ends (N.E r')) : r' = r := by
  by_contra hne
  have hE : N.E r' ≠ N.E r := fun h => hne (N.einj r' r h1' h2' h1 h2 h)
  exact D.disj _ _ (N.door_ok r' h1' h2') (N.door_ok r h1 h2) (by simp [hE]) (by simp [MWall.Adj])
    c (gam_wall r' h1' h2' c hc') hc

/- **Touching the first door.** In a good system, let `m ≥ 1`, let the first door be a side of no
face but `F 0` and `F 1`, let its connectors be only those of its two ends, and let the points of
its wall have positive coordinates. On this wall, a host is at level at most `1`. -/
theorem touch_first (hG : S.Good) {u : List (ℕ × ℕ)} (hu : N.Host u) {t : ℕ} (ht : t < u.length)
    (hm : 1 ≤ N.m) (hc : u[t] ∈ D.wall (.edge (N.E 1)))
    (honly : ∀ F'', S.IsEdge F'' (N.E 1) → F'' = N.F 0 ∨ F'' = N.F 1)
    (hends : ∀ z, D.ok (.conn z (N.E 1)) → z = (ends (N.E 1)).1 ∨ z = (ends (N.E 1)).2)
    (hcoord : ∀ c ∈ D.wall (.edge (N.E 1)), 1 ≤ c.1 ∧ 1 ≤ c.2) :
    level (pos N u t) ≤ 1 := by
  have gd : u.getD t (0, 0) = u[t] := List.getD_eq_getElem _ _ ht
  by_cases hd : ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD t (0, 0) ∈ D.gam ends (N.E r)
  · obtain ⟨r, r1, r2, hr⟩ := hd
    rw [gd] at hr
    have := door_of_wall le_rfl (by omega) r1 r2 hc hr
    subst this
    rw [pos_door le_rfl (by omega) (gd ▸ hr)]; simp [level]
  · have hoff : ∀ F, u[t] ∉ S.loop F := fun F hl => hd (by
      obtain ⟨r, r1, r2, hr⟩ := host_loop hu (List.getElem_mem ht) hl
      exact ⟨r, r1, r2, gd ▸ hr⟩)
    obtain ⟨j, hj⟩ := N.fl 0 (by omega)
    obtain ⟨j', hj'⟩ := N.fr 1 le_rfl hm
    simp only [zero_add] at hj
    have hFF : N.F 0 ≠ N.F 1 := fun h => by have := N.finj 0 1 (by omega) hm h; omega
    rw [← hj] at hc honly hends hcoord
    rcases S.wall_sides hG hFF (hj'.trans hj.symm) honly hends hcoord _ hc hoff with h | h
    · rw [pos_pt hG hd (by omega) (gd ▸ h)]; simp [level]
    · rw [pos_pt hG hd hm (gd ▸ h)]; simp [level]

/- **Touching the last door, leading out of the faces.** In a good system, let the last door be a
side of no face but `F m`, and let its connectors be only those of its two ends. On the wall of this
door, a host is at level at least `m`. -/
theorem touch_exit (hG : S.Good) {u : List (ℕ × ℕ)} (hu : N.Host u) {t : ℕ} (ht : t < u.length)
    (hc : u[t] ∈ D.wall (.edge (N.E (N.m + 1))))
    (honly : ∀ F'', S.IsEdge F'' (N.E (N.m + 1)) → F'' = N.F N.m)
    (hends : ∀ z, D.ok (.conn z (N.E (N.m + 1))) →
      z = (ends (N.E (N.m + 1))).1 ∨ z = (ends (N.E (N.m + 1))).2) :
    N.m ≤ level (pos N u t) := by
  have gd : u.getD t (0, 0) = u[t] := List.getD_eq_getElem _ _ ht
  by_cases hd : ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD t (0, 0) ∈ D.gam ends (N.E r)
  · obtain ⟨r, r1, r2, hr⟩ := hd
    rw [gd] at hr
    have := door_of_wall (by omega) le_rfl r1 r2 hc hr
    subst this
    rw [pos_door r1 le_rfl (gd ▸ hr)]; simp [level]
  · have hoff : ∀ F, u[t] ∉ S.loop F := fun F hl => hd (by
      obtain ⟨r, r1, r2, hr⟩ := host_loop hu (List.getElem_mem ht) hl
      exact ⟨r, r1, r2, gd ▸ hr⟩)
    obtain ⟨j, hj⟩ := N.fl N.m le_rfl
    rw [← hj] at hc honly hends
    rcases S.wall_side1 hG honly hends _ hc hoff with h | h
    · rw [pos_pt hG hd le_rfl (gd ▸ h)]; simp [level]
    · rw [pos_out hd (fun r _ h' => h _ (gd ▸ h'))]; simp [level]

/- **Touching the last door, between two faces.** In a good system, let the last door be a side of
`F m`, of a face `G` that is not in the chain, and of no other face; let its connectors be only
those of its two ends, and let the points of its wall have positive coordinates. On this wall, a
host is at level at least `m`. -/
theorem touch_last (hG : S.Good) {u : List (ℕ × ℕ)} (hu : N.Host u) {t : ℕ} (ht : t < u.length)
    (hc : u[t] ∈ D.wall (.edge (N.E (N.m + 1)))) {G : ι} {jG : Fin 4}
    (hGe : S.ce G jG = N.E (N.m + 1)) (hGn : ∀ r ≤ N.m, G ≠ N.F r)
    (honly : ∀ F'', S.IsEdge F'' (N.E (N.m + 1)) → F'' = N.F N.m ∨ F'' = G)
    (hends : ∀ z, D.ok (.conn z (N.E (N.m + 1))) →
      z = (ends (N.E (N.m + 1))).1 ∨ z = (ends (N.E (N.m + 1))).2)
    (hcoord : ∀ c ∈ D.wall (.edge (N.E (N.m + 1))), 1 ≤ c.1 ∧ 1 ≤ c.2) :
    N.m ≤ level (pos N u t) := by
  have gd : u.getD t (0, 0) = u[t] := List.getD_eq_getElem _ _ ht
  by_cases hd : ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD t (0, 0) ∈ D.gam ends (N.E r)
  · obtain ⟨r, r1, r2, hr⟩ := hd
    rw [gd] at hr
    have := door_of_wall (by omega) le_rfl r1 r2 hc hr
    subst this
    rw [pos_door r1 le_rfl (gd ▸ hr)]; simp [level]
  · have hoff : ∀ F, u[t] ∉ S.loop F := fun F hl => hd (by
      obtain ⟨r, r1, r2, hr⟩ := host_loop hu (List.getElem_mem ht) hl
      exact ⟨r, r1, r2, gd ▸ hr⟩)
    obtain ⟨j, hj⟩ := N.fl N.m le_rfl
    have hFG : N.F N.m ≠ G := fun h => hGn N.m le_rfl h.symm
    rw [← hj] at hc honly hends hcoord
    rcases S.wall_sides hG hFG (hGe.trans hj.symm) honly hends hcoord _ hc hoff with h | h
    · rw [pos_pt hG hd le_rfl (gd ▸ h)]; simp [level]
    · rw [pos_out hd (fun r hr h' => S.cell_disj hG (hGn r hr) _ ⟨h.2, (gd ▸ h').2⟩)]; simp [level]

/- **Beyond the last door, outside every face.** In a good system, let `m ≥ 1` and let the last door
be a side of no face but `F m`. A host that is at level at most `1` somewhere is on the side of no
face at its top level `m + 1`. -/
theorem top_out (hG : S.Good) {u : List (ℕ × ℕ)} (hu : N.Host u) (hm : 1 ≤ N.m)
    (honly : ∀ F'', S.IsEdge F'' (N.E (N.m + 1)) → F'' = N.F N.m) {t0 : ℕ} (ht0 : t0 < u.length)
    (l0 : level (pos N u t0) ≤ 1) :
    ∀ t (ht : t < u.length), pos N u t = .inl (N.m + 1) → ∀ F'', ¬ S.PtIn F'' u[t] := by
  have gd : ∀ t (ht : t < u.length), u.getD t (0, 0) = u[t] :=
    fun t ht => List.getD_eq_getElem _ _ ht
  set Q : ℕ × ℕ → Prop := fun c => (∃ r ≤ N.m, S.PtIn (N.F r) c) ∨ ∀ F'', ¬ S.PtIn F'' c
  have claim : ∀ t (ht : t < u.length), (∀ F, u[t] ∉ S.loop F) → Q u[t] := by
    by_cases hl : ∃ t1, ∃ ht1 : t1 < u.length, ¬ ∀ F, u[t1] ∉ S.loop F
    · obtain ⟨t1, ht1, h1⟩ := hl
      refine propagate hu.chain (fun c => ∀ F, c ∉ S.loop F) Q (fun c _ d _ hc hd hcd => ?_)
        (fun c hcu d _ hc hd hcd => ?_) ht1 h1
      · obtain ⟨g, hg1, hg2⟩ := common_face hcd
        have k : ∀ F'', S.PtIn F'' c ↔ S.PtIn F'' d := fun F'' => by
          unfold PtIn
          rw [← cellIn_around (hc F'') hg1, ← cellIn_around (hd F'') hg2]
          exact ⟨fun h => ⟨hd F'', h.2⟩, fun h => ⟨hc F'', h.2⟩⟩
        simp only [Q, k]
      · push Not at hc
        obtain ⟨F₁, hF₁⟩ := hc
        obtain ⟨r, r1, r2, hr⟩ := host_loop hu hcu hF₁
        obtain ⟨A, B⟩ := host_cross hG hu hcu r1 r2 hr hd hcd
        by_cases hrm : r ≤ N.m
        · rcases B hrm with h | h
          · exact .inl ⟨_, by omega, h⟩
          · exact .inl ⟨_, hrm, h⟩
        · by_cases hex : ∃ s ≤ N.m, S.PtIn (N.F s) d
          · exact .inl hex
          · right
            push Not at hex
            intro F'' hF''
            have hr' : r = N.m + 1 := by omega
            subst hr'
            by_cases hFF : F'' = N.F N.m
            · exact hex _ le_rfl (hFF ▸ hF'')
            · have hcw := gam_wall (N.m + 1) r1 r2 c hr
              have hcoff : c ∉ S.loop F'' := fun hl' =>
                hFF (honly F'' (S.edge_of_loop hl' (N.door_ok _ r1 r2) hcw))
              have hcnet : S.net c := by
                obtain ⟨k, hk⟩ := S.mem_loop.mp hF₁
                exact ⟨_, k, hk⟩
              obtain ⟨g, hg1, hg2⟩ := common_face hcd
              exact S.not_cellIn_of_rest hG ⟨hcnet, hcoff⟩ g hg1
                ((cellIn_around (hd _) hg2).mpr hF''.2)
    · push Not at hl
      intro t ht _
      -- no point on a loop: the start is on the side of the first or second face
      have hpos0 : ∃ r ≤ N.m, S.PtIn (N.F r) u[t0] := by
        rcases hp : pos N u t0 with r | r
        · rw [hp] at l0; simp only [level] at l0
          exact ⟨r, by omega, gd t0 ht0 ▸ pos_inl_spec hp (by omega)⟩
        · exfalso
          obtain ⟨r1, r2, hr⟩ := pos_inr_spec hp
          rw [gd t0 ht0] at hr
          obtain ⟨j, hj⟩ := N.fl (r - 1) (by omega)
          rw [show r - 1 + 1 = r by omega] at hj
          exact hl t0 ht0 (N.F (r - 1)) (S.gam_loop j _ (hj ▸ hr))
      obtain ⟨r, hr, hpr⟩ := hpos0
      exact .inl ⟨r, hr, (ptIn_chain hu.chain (fun c hc F => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc; exact hl i hi F) (N.F r) _
        (List.getElem_mem ht0) _ (List.getElem_mem ht)).mp hpr⟩
  intro t ht hp F'' hF''
  obtain ⟨hnd, hnp⟩ := pos_inl_top hp
  have hoff : ∀ F, u[t] ∉ S.loop F := fun F hl => hnd (by
    obtain ⟨r, r1, r2, hr⟩ := host_loop hu (List.getElem_mem ht) hl
    exact ⟨r, r1, r2, (gd t ht).symm ▸ hr⟩)
  rcases claim t ht hoff with ⟨r, hr, h⟩ | h
  · exact hnp r hr ((gd t ht).symm ▸ h)
  · exact h F'' hF''

/- **Sealing.** In a good system, let `w` be a path off all loops that meets `u1` and `u2`, whose
chains share no face, and let `u2` be on the side of no face at its top level. Then `u1` is at its
top level wherever it meets `w`. -/
theorem seal_top (hG : S.Good) {N1 N2 : S.Noodle} (hdisj : ∀ r ≤ N1.m, ∀ s ≤ N2.m, N1.F r ≠ N2.F s)
    {u1 u2 w : List (ℕ × ℕ)}
    (top2 : ∀ t (ht : t < u2.length), pos N2 u2 t = .inl (N2.m + 1) → ∀ F'', ¬ S.PtIn F'' u2[t])
    (hw : w.IsChain GridAdj) (hwoff : ∀ c ∈ w, ∀ F, c ∉ S.loop F) {t1 t2 : ℕ}
    (ht1 : t1 < u1.length) (ht2 : t2 < u2.length) (h1 : u1[t1] ∈ w) (h2 : u2[t2] ∈ w) :
    pos N1 u1 t1 = .inl (N1.m + 1) := by
  have gd1 : u1.getD t1 (0, 0) = u1[t1] := List.getD_eq_getElem _ _ ht1
  have gd2 : u2.getD t2 (0, 0) = u2[t2] := List.getD_eq_getElem _ _ ht2
  rcases hp : pos N1 u1 t1 with r | r
  · by_contra hne
    have hr := pos_inl_le hp
    simp only [Sum.inl.injEq] at hne
    have hpr := pos_inl_spec hp (by omega)
    rw [gd1] at hpr
    have hpr2 := (ptIn_chain hw hwoff (N1.F r) _ h1 _ h2).mp hpr
    rcases hq : pos N2 u2 t2 with s | s
    · by_cases hs : s ≤ N2.m
      · have hps := pos_inl_spec hq hs
        rw [gd2] at hps
        exact S.cell_disj hG (hdisj r (by omega) s hs) _ ⟨hpr2.2, hps.2⟩
      · have : s = N2.m + 1 := by have := pos_inl_le hq; omega
        subst this
        exact top2 t2 ht2 hq _ hpr2
    · obtain ⟨-, -, hs⟩ := pos_inr_spec hq
      rw [gd2] at hs
      obtain ⟨j, hj⟩ := N2.fl (s - 1) (by have := (pos_inr_spec hq).2.1; omega)
      have hs1 := (pos_inr_spec hq).1
      rw [show s - 1 + 1 = s by omega] at hj
      exact hwoff _ h2 _ (S.gam_loop j _ (hj ▸ hs))
  · exfalso
    obtain ⟨r1, r2, hs⟩ := pos_inr_spec hp
    rw [gd1] at hs
    obtain ⟨j, hj⟩ := N1.fl (r - 1) (by omega)
    rw [show r - 1 + 1 = r by omega] at hj
    exact hwoff _ h1 _ (S.gam_loop j _ (hj ▸ hs))

end Noodle

end FaceSys

end MeshDrawing

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
