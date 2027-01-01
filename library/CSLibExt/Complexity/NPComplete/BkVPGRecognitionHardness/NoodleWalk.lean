/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.FaceSides
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Walk

/-!
# Walks of hosts through chains of faces

A host is a path that meets no wall of a mesh drawing but the doors of a chain of faces. Its points
on loops lie on cores of doors. In a good system of faces whose disjoint walls are apart, it passes
next to a door only to the sides of the faces beside that door; so its positions along the chain
form a walk that changes only across one door at a time. The wall of a door shared by exactly two
faces lies on loops and on their sides, under the conditions of `wall_sides`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition StatMech.Lattice

/- **Propagation along a chain.** A property of points off the loops that passes between
neighbours off the loops and holds next to every point of the chain on a loop holds at every point
of the chain off the loops, once the chain has a point on a loop. -/
theorem propagate {P : List (ℕ × ℕ)} (hP : P.IsChain GridAdj) (Off Q : ℕ × ℕ → Prop)
    (ha : ∀ c ∈ P, ∀ d ∈ P, Off c → Off d → GridAdj c d → (Q c ↔ Q d))
    (hb : ∀ c ∈ P, ∀ d ∈ P, ¬ Off c → Off d → GridAdj c d → Q d)
    {t0 : ℕ} (ht0 : t0 < P.length) (h0 : ¬ Off P[t0]) :
    ∀ t (ht : t < P.length), Off P[t] → Q P[t] := by
  have adj : ∀ t (ht : t + 1 < P.length), GridAdj P[t] P[t + 1] :=
    fun t ht => (List.isChain_iff_getElem.mp hP) t ht
  have sym : ∀ c d, GridAdj c d → GridAdj d c := fun c d h => by
    simp only [GridAdj] at h ⊢; omega
  -- forward: points before a loop point
  have fwd : ∀ n t s (hs : s < P.length), s = t + n + 1 → ¬ Off P[s] → ∀ ht : t < P.length,
      Off P[t] → Q P[t] := by
    intro n
    induction n with
    | zero =>
      intro t s hs e hl ht hoff
      subst e
      exact hb _ (List.getElem_mem _) _ (List.getElem_mem _) hl hoff (sym _ _ (adj t hs))
    | succ n ih =>
      intro t s hs e hl ht hoff
      by_cases h1 : Off P[t + 1]
      · have := ih (t + 1) s hs (by omega) hl (by omega) h1
        exact (ha _ (List.getElem_mem _) _ (List.getElem_mem _) hoff h1 (adj t (by omega))).mpr this
      · exact hb _ (List.getElem_mem _) _ (List.getElem_mem _) h1 hoff (sym _ _ (adj t (by omega)))
  -- backward: points after a loop point
  have bwd : ∀ n t s (hs : s < P.length), s = t + n + 1 → ∀ ht : t < P.length, ¬ Off P[t] →
      Off P[s] → Q P[s] := by
    intro n
    induction n with
    | zero =>
      intro t s hs e ht hl hoff
      subst e
      exact hb _ (List.getElem_mem _) _ (List.getElem_mem _) hl hoff (adj t hs)
    | succ n ih =>
      intro t s hs e ht hl hoff
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      by_cases h1 : Off P[s']
      · have := ih t s' (by omega) (by omega) ht hl h1
        exact (ha _ (List.getElem_mem _) _ (List.getElem_mem _) h1 hoff (adj s' hs)).mp this
      · exact hb _ (List.getElem_mem _) _ (List.getElem_mem _) h1 hoff (adj s' hs)
  intro t ht hoff
  rcases Nat.lt_trichotomy t t0 with h | h | h
  · exact fwd (t0 - t - 1) t t0 ht0 (by omega) h0 ht hoff
  · subst h; exact absurd hoff h0
  · exact bwd (t - t0 - 1) t0 t ht (by omega) ht0 h0 hoff

namespace MeshDrawing

namespace FaceSys

variable {α β : Type} {D : MeshDrawing α β} {ends : β → α × α}
  {ι : Type} (S : FaceSys D ends ι)

/- A chain of different faces `F 0, …, F m` with different doors: door `E (r + 1)` is a side of
`F r`, and of `F (r + 1)` when `r + 1 ≤ m`; no other face of the chain has it as a side. -/
structure Noodle where
  m : ℕ
  F : ℕ → ι
  E : ℕ → β
  fl : ∀ r ≤ m, ∃ j, S.ce (F r) j = E (r + 1)
  fr : ∀ r, 1 ≤ r → r ≤ m → ∃ j, S.ce (F r) j = E r
  only : ∀ r s, 1 ≤ r → r ≤ m + 1 → s ≤ m → S.IsEdge (F s) (E r) → s + 1 = r ∨ s = r
  finj : ∀ r s, r ≤ m → s ≤ m → F r = F s → r = s
  einj : ∀ r s, 1 ≤ r → r ≤ m + 1 → 1 ≤ s → s ≤ m + 1 → E r = E s → r = s

variable {S}

/- Disjoint walls of the drawing have no neighbouring points. -/
def Apart (D : MeshDrawing α β) : Prop :=
  ∀ w w', D.ok w → D.ok w' → w ≠ w' → ¬ w.Adj w' → ∀ c ∈ D.wall w, ∀ d ∈ D.wall w', ¬ GridAdj c d

theorem cellIn_around {F : ι} {q : ℕ × ℕ} (hq : q ∉ S.loop F) {g : ℤ × ℤ} (hg : Around q g) :
    S.CellIn F g ↔ S.CellIn F ((q.1 : ℤ), (q.2 : ℤ)) := by
  have hoff : ∀ e' ∈ csteps (S.loop F), e'.1 ≠ q ∧ e'.2 ≠ q := fun e' he' =>
    ⟨fun h => hq (h ▸ (mem_csteps he').1), fun h => hq (h ▸ (mem_csteps he').2)⟩
  have := wind_around (closed_csteps _) (S.simple F).adj hoff hg
  unfold CellIn; rw [this]

/- A loop point lying only on the wall of an edge and its connectors marks the edge as a side. -/
theorem isEdge_of_walls {F : ι} {c : ℕ × ℕ} (hc : c ∈ S.loop F) {e : β}
    (hw : ∀ w, D.ok w → c ∈ D.wall w → w = .edge e ∨ w = .conn (ends e).1 e ∨
      w = .conn (ends e).2 e) :
    S.IsEdge F e := by
  obtain ⟨k, hk⟩ := S.mem_loop.mp hc
  have h := hw _ (S.wall_ok F k) (S.arc_sub F k c hk)
  obtain ⟨i, ⟨g1, -⟩ | ⟨g1, -⟩ | ⟨g1, -⟩ | ⟨g1, -⟩⟩ := S.arc_cases F k <;> rw [g1] at h
  · simp only [MWall.edge.injEq, reduceCtorEq, or_false] at h; exact ⟨i, h⟩
  · simp only [reduceCtorEq, MWall.conn.injEq, false_or] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact ⟨i, h⟩
  · simp at h
  · simp only [reduceCtorEq, MWall.conn.injEq, false_or] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact ⟨i + 1, h⟩

/- **A door wall lies beside its two faces.** In a good system, let `e` be a side of `F` and of `F'`
and of no other face, let the connectors on `e` be only those of its two ends, and let the points of
the wall of `e` have positive coordinates. Then every point of this wall is on a loop, on the side
of `F` or on that of `F'`. -/
theorem wall_sides (hG : S.Good) {F F' : ι} (hFF : F ≠ F') {j j' : Fin 4}
    (hj : S.ce F' j' = S.ce F j) (honly : ∀ F'', S.IsEdge F'' (S.ce F j) → F'' = F ∨ F'' = F')
    (hends : ∀ z, D.ok (.conn z (S.ce F j)) → z = (ends (S.ce F j)).1 ∨ z = (ends (S.ce F j)).2)
    (hcoord : ∀ c ∈ D.wall (.edge (S.ce F j)), 1 ≤ c.1 ∧ 1 ≤ c.2) :
    ∀ c ∈ D.wall (.edge (S.ce F j)), (∀ F'', c ∉ S.loop F'') → S.PtIn F c ∨ S.PtIn F' c := by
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
  have hjw : ∀ c ∈ D.wall (.edge e), ∀ w, D.ok w → c ∈ D.wall w → w = .edge (S.ce F' j') ∨
      w = .conn (ends (S.ce F' j')).1 (S.ce F' j') ∨
        w = .conn (ends (S.ce F' j')).2 (S.ce F' j') := by
    rw [hj]; exact hw
  have hg := gend_mem (D := D) (S.inc F j).1 (S.hok F j).1 (S.hok F j).2 (z := (ends e).1)
    (.inl rfl)
  have hgW : D.gend ends (ends e).1 e ∈ D.wall (.edge e) :=
    (D.gamma_props _ _ _ (S.inc F j).1 (S.hok F j).1
      (S.hok F j).2).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2 _ hg
  obtain ⟨t0, ht0, hgt⟩ := List.mem_iff_getElem.mp hgW
  intro c hc hoff
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
  refine propagate hW.2.2 (fun c => ∀ F'', c ∉ S.loop F'') (fun c => S.PtIn F c ∨ S.PtIn F' c)
    (fun c _ d _ hc hd hcd => ?_) (fun c hcW d _ hc hd hcd => ?_) ht0
    (fun h => h F (by rw [hgt]; exact S.gam_loop j _ hg)) t ht hoff
  · obtain ⟨g, hg1, hg2⟩ := common_face hcd
    have k : ∀ F'', S.PtIn F'' c ↔ S.PtIn F'' d := fun F'' => by
      unfold PtIn
      rw [← cellIn_around (hc F'') hg1, ← cellIn_around (hd F'') hg2]
      exact ⟨fun h => ⟨hd F'', h.2⟩, fun h => ⟨hc F'', h.2⟩⟩
    rw [k F, k F']
  · push Not at hc
    obtain ⟨F'', hF''⟩ := hc
    obtain ⟨g, hg1, hg2⟩ := common_face hcd
    rcases honly F'' (S.isEdge_of_walls hF'' (hw c hcW)) with rfl | rfl
    · rcases S.door_cells hG hFF hj hF'' (hw c hcW) (hcoord c hcW).1
        (hcoord c hcW).2 g hg1 with h | h
      · exact .inl ⟨hd _, (cellIn_around (hd _) hg2).mp h⟩
      · exact .inr ⟨hd _, (cellIn_around (hd _) hg2).mp h⟩
    · rcases S.door_cells hG (Ne.symm hFF) hj.symm hF'' (hjw c hcW) (hcoord c hcW).1
        (hcoord c hcW).2 g hg1 with h | h
      · exact .inr ⟨hd _, (cellIn_around (hd _) hg2).mp h⟩
      · exact .inl ⟨hd _, (cellIn_around (hd _) hg2).mp h⟩

/- A point lying on no connector or vertex wall. -/
def Clean (c : ℕ × ℕ) : Prop := ∀ w, D.ok w → c ∈ D.wall w → ∃ f, w = .edge f

namespace Noodle

variable (N : S.Noodle)

theorem door_ok (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ N.m + 1) : D.ok (.edge (N.E r)) := by
  obtain ⟨j, hj⟩ := N.fl (r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega] at hj
  rw [← hj]; exact (D.okc _ _ (S.hok _ j).1).2

/- A path with positive coordinates that meets no wall but the doors. -/
structure Host (u : List (ℕ × ℕ)) : Prop where
  chain : u.IsChain GridAdj
  walls : ∀ c ∈ u, ∀ w, D.ok w → c ∈ D.wall w → ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ w = .edge (N.E r)
  coords : ∀ c ∈ u, 1 ≤ c.1 ∧ 1 ≤ c.2

variable {N}

/- A point of a host on a loop lies on the core of a door. -/
theorem host_loop {u : List (ℕ × ℕ)} (hu : N.Host u) {c : ℕ × ℕ} (hc : c ∈ u) {F : ι}
    (hcF : c ∈ S.loop F) : ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ c ∈ D.gam ends (N.E r) := by
  obtain ⟨k, hk⟩ := S.mem_loop.mp hcF
  obtain ⟨r, h1, h2, hw⟩ := hu.walls c hc _ (S.wall_ok F k) (S.arc_sub F k c hk)
  obtain ⟨i, ⟨g1, g2⟩ | ⟨g1, -⟩ | ⟨g1, -⟩ | ⟨g1, -⟩⟩ := S.arc_cases F k <;> rw [g1] at hw
  · simp only [MWall.edge.injEq] at hw
    rw [g2] at hk
    exact ⟨r, h1, h2, hw ▸ mem_dgam.mp hk⟩
  all_goals simp at hw

/- A point of a host on the wall of a door lies on no other wall. -/
private theorem host_only {u : List (ℕ × ℕ)} (hu : N.Host u) {c : ℕ × ℕ} (hc : c ∈ u) {r : ℕ}
    (h1 : 1 ≤ r) (h2 : r ≤ N.m + 1) (hcr : c ∈ D.wall (.edge (N.E r))) :
    ∀ w, D.ok w → c ∈ D.wall w → w = .edge (N.E r) := by
  intro w hw hcw
  obtain ⟨r', h1', h2', rfl⟩ := hu.walls c hc w hw hcw
  by_contra hne
  exact D.disj _ _ (N.door_ok r h1 h2) hw (Ne.symm hne) (by simp [MWall.Adj]) c hcr hcw

/- **A host crossing a door.** In a good system, take a point off all loops next to a point of a
host on the core of door `r`. It is on the side of a face of the chain only if that face is beside
the door, and if the door is an inner one, it is on the side of one of the two faces beside it. -/
theorem host_cross (hG : S.Good) {u : List (ℕ × ℕ)} (hu : N.Host u) {c : ℕ × ℕ} (hc : c ∈ u)
    {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ N.m + 1) (hcr : c ∈ D.gam ends (N.E r)) {q : ℕ × ℕ}
    (hq : ∀ F, q ∉ S.loop F) (hcq : GridAdj c q) :
    (∀ s ≤ N.m, S.PtIn (N.F s) q → s + 1 = r ∨ s = r) ∧
    (r ≤ N.m → S.PtIn (N.F (r - 1)) q ∨ S.PtIn (N.F r) q) := by
  obtain ⟨jl, hjl⟩ := N.fl (r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega] at hjl
  have hcw : c ∈ D.wall (.edge (N.E r)) := by
    rw [← hjl] at hcr ⊢; exact (D.gamma_props _ _ _ (S.inc _ jl).1 (S.hok _ jl).1
      (S.hok _ jl).2).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2 c hcr
  have honly := Noodle.host_only hu hc h1 h2 hcw
  obtain ⟨g, hgc, hgq⟩ := common_face hcq
  refine ⟨fun s hs hin => ?_, fun hr => ?_⟩
  · by_contra hno
    push Not at hno
    have hnot : ¬ S.IsEdge (N.F s) (N.E r) := fun hE => by
      rcases N.only r s h1 h2 hs hE with h | h
      · exact hno.1 h
      · exact hno.2 h
    have hcoff : c ∉ S.loop (N.F s) := fun hl => hnot (S.edge_of_loop hl (N.door_ok r h1 h2) hcw)
    have hcnet : S.net c := by
      obtain ⟨k, hk⟩ := S.mem_loop.mp (S.gam_loop jl c (hjl ▸ hcr))
      exact ⟨_, k, hk⟩
    exact S.not_cellIn_of_rest hG ⟨hcnet, hcoff⟩ g hgc ((cellIn_around (hq _) hgq).mpr hin.2)
  · obtain ⟨jr, hjr⟩ := N.fr r h1 hr
    have hFF : N.F (r - 1) ≠ N.F r := fun h => by
      have := N.finj _ _ (by omega) hr h; omega
    have hw : ∀ w, D.ok w → c ∈ D.wall w → w = .edge (S.ce (N.F (r - 1)) jl) ∨
        w = .conn (ends (S.ce (N.F (r - 1)) jl)).1 (S.ce (N.F (r - 1)) jl) ∨
        w = .conn (ends (S.ce (N.F (r - 1)) jl)).2 (S.ce (N.F (r - 1)) jl) := by
      intro w hw hcw'
      left; rw [hjl]; exact honly w hw hcw'
    have hcL : c ∈ S.loop (N.F (r - 1)) := S.gam_loop jl c (hjl ▸ hcr)
    rcases S.door_cells hG hFF (hjr.trans hjl.symm) hcL hw (hu.coords c hc).1 (hu.coords c hc).2
      g hgc with h | h
    · exact .inl ⟨hq _, (cellIn_around (hq _) hgq).mp h⟩
    · exact .inr ⟨hq _, (cellIn_around (hq _) hgq).mp h⟩

open Classical in
variable (N) in
/- The position of a host along the chain: on a door (`inr r`), on the side of `F r` (`inl r`),
or elsewhere (`inl (m + 1)`). -/
noncomputable def pos (u : List (ℕ × ℕ)) (t : ℕ) : ℕ ⊕ ℕ :=
  if h : ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD t (0, 0) ∈ D.gam ends (N.E r) then .inr h.choose
  else if h' : ∃ r, r ≤ N.m ∧ S.PtIn (N.F r) (u.getD t (0, 0)) then .inl h'.choose
  else .inl (N.m + 1)

theorem gam_wall (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ N.m + 1) :
    ∀ c ∈ D.gam ends (N.E r), c ∈ D.wall (.edge (N.E r)) := by
  obtain ⟨jl, hjl⟩ := N.fl (r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega] at hjl
  rw [← hjl]
  exact (D.gamma_props _ _ _ (S.inc _ jl).1 (S.hok _ jl).1
      (S.hok _ jl).2).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2

private theorem door_unique {c : ℕ × ℕ} {r r' : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ N.m + 1) (h1' : 1 ≤ r')
    (h2' : r' ≤ N.m + 1) (hc : c ∈ D.gam ends (N.E r)) (hc' : c ∈ D.gam ends (N.E r')) : r =
      r' := by
  by_contra hne
  have hE : N.E r ≠ N.E r' := fun h => hne (N.einj r r' h1 h2 h1' h2' h)
  exact D.disj _ _ (N.door_ok r h1 h2) (N.door_ok r' h1' h2') (by simp [hE]) (by simp [MWall.Adj])
    c (gam_wall r h1 h2 c hc) (gam_wall r' h1' h2' c hc')

private theorem pt_unique (hG : S.Good) {c : ℕ × ℕ} {r s : ℕ} (hr : r ≤ N.m) (hs : s ≤ N.m)
    (h : S.PtIn (N.F r) c) (h' : S.PtIn (N.F s) c) : r = s := by
  by_contra hne
  exact S.cell_disj hG (fun e => hne (N.finj r s hr hs e)) _ ⟨h.2, h'.2⟩

theorem pos_door {u : List (ℕ × ℕ)} {t r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ N.m + 1)
    (hc : u.getD t (0, 0) ∈ D.gam ends (N.E r)) : pos N u t = .inr r := by
  have h : ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD t (0, 0) ∈ D.gam ends (N.E r) := ⟨r, h1, h2, hc⟩
  unfold pos; rw [dite_eq_left h]
  obtain ⟨a1, a2, a3⟩ := h.choose_spec
  rw [door_unique a1 a2 h1 h2 a3 hc]

theorem pos_pt (hG : S.Good) {u : List (ℕ × ℕ)} {t r : ℕ}
    (hno : ¬ ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD t (0, 0) ∈ D.gam ends (N.E r)) (hr : r ≤ N.m)
    (hc : S.PtIn (N.F r) (u.getD t (0, 0))) : pos N u t = .inl r := by
  have h : ∃ r, r ≤ N.m ∧ S.PtIn (N.F r) (u.getD t (0, 0)) := ⟨r, hr, hc⟩
  unfold pos; rw [dite_eq_right hno, dite_eq_left h]
  obtain ⟨a1, a2⟩ := h.choose_spec
  rw [pt_unique hG a1 hr a2 hc]

theorem pos_out {u : List (ℕ × ℕ)} {t : ℕ}
    (hno : ¬ ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD t (0, 0) ∈ D.gam ends (N.E r))
    (hno' : ∀ r ≤ N.m, ¬ S.PtIn (N.F r) (u.getD t (0, 0))) : pos N u t = .inl (N.m + 1) := by
  have h : ¬ ∃ r, r ≤ N.m ∧ S.PtIn (N.F r) (u.getD t (0, 0)) := fun ⟨r, hr, hc⟩ => hno' r hr hc
  unfold pos; rw [dite_eq_right hno, dite_eq_right h]

/- **The walk of a host.** In a good system whose disjoint walls are apart, the positions of a host
along the chain of faces change only across one door at a time. -/
theorem host_walk (hG : S.Good) (hA : Apart D) {u : List (ℕ × ℕ)} (hu : N.Host u) :
    WalkOK u.length (pos N u) ∧ ∀ i < u.length, ∀ j, pos N u i = .inr j → 1 ≤ j := by
  have mem : ∀ t < u.length, u.getD t (0, 0) ∈ u := fun t ht => by
    rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
  have offl : ∀ t < u.length, (¬ ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD t (0, 0) ∈ D.gam ends (N.E r)) →
      ∀ F, u.getD t (0, 0) ∉ S.loop F := fun t ht hno F hl => hno (host_loop hu (mem t ht) hl)
  have adj : ∀ t, t + 1 < u.length → GridAdj (u.getD t (0, 0)) (u.getD (t + 1) (0, 0)) := by
    intro t ht
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ ht]
    exact (List.isChain_iff_getElem.mp hu.chain) t ht
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
  · have hc := adj i hi
    by_cases hd1 : ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD i (0, 0) ∈ D.gam ends (N.E r)
    · obtain ⟨r, h1, h2, hr⟩ := hd1
      rw [pos_door h1 h2 hr]
      by_cases hd2 : ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD (i + 1) (0, 0) ∈ D.gam ends (N.E r)
      · obtain ⟨r', h1', h2', hr'⟩ := hd2
        rw [pos_door h1' h2' hr']
        change r = r'
        by_contra hne
        have hE : N.E r ≠ N.E r' := fun h => hne (N.einj r r' h1 h2 h1' h2' h)
        exact hA _ _ (N.door_ok r h1 h2) (N.door_ok r' h1' h2') (by simp [hE])
          (by simp [MWall.Adj]) _ (gam_wall r h1 h2 _ hr) _ (gam_wall r' h1' h2' _ hr') hc
      · obtain ⟨A, B⟩ := host_cross hG hu (mem i (by omega)) h1 h2 hr (offl (i + 1) hi hd2) hc
        by_cases hp : ∃ s, s ≤ N.m ∧ S.PtIn (N.F s) (u.getD (i + 1) (0, 0))
        · obtain ⟨s, hs, hps⟩ := hp
          rw [pos_pt hG hd2 hs hps]
          change s + 1 = r ∨ s = r
          exact A s hs hps
        · push Not at hp
          rw [pos_out hd2 hp]
          change N.m + 1 + 1 = r ∨ N.m + 1 = r
          right
          by_contra hne
          rcases B (by omega) with h | h
          · exact hp _ (by omega) h
          · exact hp _ (by omega) h
    · by_cases hd2 : ∃ r, 1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD (i + 1) (0, 0) ∈ D.gam ends (N.E r)
      · obtain ⟨r, h1, h2, hr⟩ := hd2
        rw [pos_door h1 h2 hr]
        have hc' : GridAdj (u.getD (i + 1) (0, 0)) (u.getD i (0, 0)) := by
          simp only [GridAdj] at hc ⊢; omega
        obtain ⟨A, B⟩ := host_cross hG hu (mem (i + 1) hi) h1 h2 hr (offl i (by omega) hd1) hc'
        by_cases hp : ∃ s, s ≤ N.m ∧ S.PtIn (N.F s) (u.getD i (0, 0))
        · obtain ⟨s, hs, hps⟩ := hp
          rw [pos_pt hG hd1 hs hps]
          change s + 1 = r ∨ s = r
          exact A s hs hps
        · push Not at hp
          rw [pos_out hd1 hp]
          change N.m + 1 + 1 = r ∨ N.m + 1 = r
          right
          by_contra hne
          rcases B (by omega) with h | h
          · exact hp _ (by omega) h
          · exact hp _ (by omega) h
      · -- both points off all loops: the same sides
        have off1 := offl i (by omega) hd1
        have off2 := offl (i + 1) hi hd2
        have same : ∀ s, S.PtIn (N.F s) (u.getD i (0, 0)) ↔
          S.PtIn (N.F s) (u.getD (i + 1) (0, 0)) := by
          intro s
          obtain ⟨g, hg1, hg2⟩ := common_face hc
          unfold PtIn
          rw [← cellIn_around (off1 _) hg1, ← cellIn_around (off2 _) hg2]
          exact ⟨fun h => ⟨off2 _, h.2⟩, fun h => ⟨off1 _, h.2⟩⟩
        by_cases hp : ∃ s, s ≤ N.m ∧ S.PtIn (N.F s) (u.getD i (0, 0))
        · obtain ⟨s, hs, hps⟩ := hp
          rw [pos_pt hG hd1 hs hps, pos_pt hG hd2 hs ((same s).mp hps)]
        · push Not at hp
          rw [pos_out hd1 hp, pos_out hd2 (fun s hs h => hp s hs ((same s).mpr h))]
  · unfold pos at hj
    split_ifs at hj with h
    · simp only [Sum.inr.injEq] at hj
      rw [← hj]; exact h.choose_spec.1

theorem pos_inr_spec {u : List (ℕ × ℕ)} {t r : ℕ} (h : pos N u t = .inr r) :
    1 ≤ r ∧ r ≤ N.m + 1 ∧ u.getD t (0, 0) ∈ D.gam ends (N.E r) := by
  unfold pos at h
  split_ifs at h with h1 h2
  · simp only [Sum.inr.injEq] at h
    rw [← h]; exact h1.choose_spec

theorem pos_inl_spec {u : List (ℕ × ℕ)} {t r : ℕ} (h : pos N u t = .inl r) (hr : r ≤ N.m) :
    S.PtIn (N.F r) (u.getD t (0, 0)) := by
  unfold pos at h
  split_ifs at h with h1 h2
  · simp only [Sum.inl.injEq] at h
    rw [← h]; exact h2.choose_spec.2
  · simp only [Sum.inl.injEq] at h; omega

theorem pos_inl_le {u : List (ℕ × ℕ)} {t r : ℕ} (h : pos N u t = .inl r) : r ≤ N.m + 1 := by
  unfold pos at h
  split_ifs at h with h1 h2
  · simp only [Sum.inl.injEq] at h
    rw [← h]; have := h2.choose_spec.1; omega
  · simp only [Sum.inl.injEq] at h; omega

theorem host_clean {u : List (ℕ × ℕ)} (hu : N.Host u) {c : ℕ × ℕ} (hc : c ∈ u) : Clean (D := D) c :=
  fun w hw hcw => by
    obtain ⟨r, -, -, rfl⟩ := hu.walls c hc w hw hcw
    exact ⟨_, rfl⟩

end Noodle

end FaceSys

end MeshDrawing

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
