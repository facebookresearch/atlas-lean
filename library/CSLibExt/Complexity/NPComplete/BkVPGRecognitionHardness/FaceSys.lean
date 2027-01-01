/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.FaceHex
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Chain

/-!
# Systems of faces of a mesh drawing

For a family of quadrilateral faces, the network is the union of their loops and the rest of a face
is the network off its loop. The rest is cut into cores of edges and connectors and pieces of
vertex walls, each a chain joined to the next one; so when the edges off the sides of a face are
linked through corners that are not its own, the rest of the face is connected and lies on one side
of its loop.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

private theorem getElem_mem_between {P : List (ℕ × ℕ)} {s t k : ℕ} (h1 : min s t ≤ k)
    (h2 : k ≤ max s t)
    (hk : k < P.length) : P[k] ∈ between P s t := by
  unfold between
  split_ifs with h
  · exact mem_sub_of (by omega) (by omega) hk
  · exact List.mem_reverse.mpr (mem_sub_of (by omega) (by omega) hk)

/- A point of a cyclic chain of arcs lies on its loop exactly when it lies on one of the arcs. -/
private theorem mem_arcLoop {r : ℕ} {A : Fin (r + 1) → List (ℕ × ℕ)} (h : ArcCycle A) {c : ℕ × ℕ} :
    c ∈ arcLoop A ↔ ∃ k, c ∈ A k := by
  unfold arcLoop
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hc⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl'
    exact ⟨k, List.mem_of_mem_dropLast hc⟩
  · rintro ⟨k, hk⟩
    have hne : A k ≠ [] := List.ne_nil_of_mem hk
    rw [← List.dropLast_append_getLast hne, List.mem_append] at hk
    rcases hk with hk | hk
    · exact ⟨_, List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, rfl⟩, hk⟩
    · simp only [List.mem_singleton] at hk
      refine ⟨_, List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨k + 1, rfl⟩, rfl⟩, ?_⟩
      have h2 := h.two (k + 1)
      have hl := h.link k
      rw [List.getLast?_eq_some_getLast hne] at hl
      obtain ⟨a, t, ht⟩ : ∃ a t, A (k + 1) = a :: t := by
        rcases hA : A (k + 1) with _ | ⟨a, t⟩
        · rw [hA] at h2; simp at h2
        · exact ⟨a, t, rfl⟩
      rw [ht] at hl h2 ⊢
      simp only [List.head?_cons, Option.some.injEq] at hl
      rcases t with _ | ⟨b, t⟩
      · simp at h2
      · rw [List.dropLast_cons_cons]; exact hk ▸ hl ▸ List.mem_cons_self

namespace MeshDrawing

variable {α β : Type}

/- A family of quadrilateral faces of a mesh drawing. -/
structure FaceSys (D : MeshDrawing α β) (ends : β → α × α) (ι : Type) where
  cx : ι → Fin 4 → α
  ce : ι → Fin 4 → β
  hx : ∀ F, Function.Injective (cx F)
  he : ∀ F, Function.Injective (ce F)
  J : ∀ F i, Joins ends (cx F i) (cx F (i + 1)) (ce F i)
  hok : ∀ F i, D.ok (.conn (ends (ce F i)).1 (ce F i)) ∧ D.ok (.conn (ends (ce F i)).2 (ce F i))
  hov : ∀ F i, D.ok (.vert (cx F i))

namespace FaceSys

variable {D : MeshDrawing α β} {ends : β → α × α} {ι : Type} (S : FaceSys D ends ι)

/- The sixteen arcs of a face. -/
noncomputable def arc (F : ι) : Fin 16 → List (ℕ × ℕ) := D.faceArc ends (S.cx F) (S.ce F)

/- The loop of a face. -/
noncomputable def loop (F : ι) : List (ℕ × ℕ) := arcLoop (S.arc F)

theorem arcCycle (F : ι) : ArcCycle (S.arc F) :=
  D.face_arcCycle ends (S.hx F) (S.he F) (S.J F) (S.hok F) (S.hov F)

theorem simple (F : ι) : SimpleLoop (S.loop F) :=
  D.face_simpleLoop ends (S.hx F) (S.he F) (S.J F) (S.hok F) (S.hov F)

theorem mem_loop {F : ι} {c : ℕ × ℕ} : c ∈ S.loop F ↔ ∃ k, c ∈ S.arc F k :=
  mem_arcLoop (S.arcCycle F)

theorem arc_sub (F : ι) (k : Fin 16) : ∀ c ∈ S.arc F k, c ∈ D.wall (faceWall (S.cx F) (S.ce F) k) :=
  D.faceArc_sub ends (S.he F) (S.J F) (S.hok F) (S.hov F) k

theorem wall_ok (F : ι) (k : Fin 16) : D.ok (faceWall (S.cx F) (S.ce F) k) :=
  D.faceWall_ok ends (S.hok F) (S.hov F) (S.J F) k

/- A point of the loop of `F` that lies on a wall `w` lies on an arc of `F` drawn on `w` or on a
wall adjacent to `w`. -/
private theorem loop_wall {F : ι} {c : ℕ × ℕ} (hc : c ∈ S.loop F) {w : MWall α β} (hw : D.ok w)
    (hcw : c ∈ D.wall w) : ∃ k, c ∈ S.arc F k ∧
      (faceWall (S.cx F) (S.ce F) k = w ∨ (faceWall (S.cx F) (S.ce F) k).Adj w) := by
  obtain ⟨k, hk⟩ := S.mem_loop.mp hc
  refine ⟨k, hk, ?_⟩
  by_contra hno
  push Not at hno
  exact D.disj _ _ (S.wall_ok F k) hw hno.1 hno.2 c (S.arc_sub F k c hk) hcw

theorem arc_cases (F : ι) (k : Fin 16) : ∃ i : Fin 4,
    (faceWall (S.cx F) (S.ce F) k = .edge (S.ce F i) ∧
      S.arc F k = D.dgam ends (S.cx F i) (S.ce F i)) ∨
    (faceWall (S.cx F) (S.ce F) k = .conn (S.cx F (i + 1)) (S.ce F i) ∧
      S.arc F k = D.kap ends (S.cx F (i + 1)) (S.ce F i)) ∨
    (faceWall (S.cx F) (S.ce F) k = .vert (S.cx F (i + 1)) ∧
      S.arc F k = D.piece ends (S.cx F (i + 1)) (S.ce F i) (S.ce F (i + 1))) ∨
    (faceWall (S.cx F) (S.ce F) k = .conn (S.cx F (i + 1)) (S.ce F (i + 1)) ∧
      S.arc F k = (D.kap ends (S.cx F (i + 1)) (S.ce F (i + 1))).reverse) := by
  refine ⟨⟨k.val / 4, by omega⟩, ?_⟩
  rcases (show k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 by omega)
    with h | h | h | h
  · exact .inl ⟨by simp [faceWall, h], D.faceArc_m0 ends _ _ k _ rfl h⟩
  · exact .inr (.inl ⟨by simp [faceWall, h], D.faceArc_m1 ends _ _ k _ rfl h⟩)
  · exact .inr (.inr (.inl ⟨by simp [faceWall, h], D.faceArc_m2 ends _ _ k _ rfl h⟩))
  · exact .inr (.inr (.inr ⟨by simp [faceWall, h], D.faceArc_m3 ends _ _ k _ rfl h⟩))

private theorem kap_vert (F : ι) (i : Fin 4) :
    (∀ c ∈ D.kap ends (S.cx F (i + 1)) (S.ce F i), c ∈ D.wall (.vert (S.cx F (i + 1))) →
      c = D.kend ends (S.cx F (i + 1)) (S.ce F i)) ∧
    (∀ c ∈ D.kap ends (S.cx F (i + 1)) (S.ce F (i + 1)), c ∈ D.wall (.vert (S.cx F (i + 1))) →
      c = D.kend ends (S.cx F (i + 1)) (S.ce F (i + 1))) := by
  have J0 := joins_inc ends (S.J F i)
  have J1 := joins_inc ends (S.J F (i + 1))
  obtain ⟨cv, -, k2, -, -, k5, -⟩ := D.kap_props ends _ _ J0.1 J0.2.2 (S.hok F i).1 (S.hok F i).2
  obtain ⟨cv', -, k2', -, -, k5', -⟩ :=
    D.kap_props ends _ _ J1.1 J1.2.1 (S.hok F (i + 1)).1 (S.hok F (i + 1)).2
  have e1 : D.kend ends (S.cx F (i + 1)) (S.ce F i) = cv := by simp [kend, k2]
  have e2 : D.kend ends (S.cx F (i + 1)) (S.ce F (i + 1)) = cv' := by simp [kend, k2']
  rw [e1, e2]
  exact ⟨k5, k5'⟩

private theorem piece_ends (F : ι) (i : Fin 4) :
    D.kend ends (S.cx F (i + 1)) (S.ce F i) ∈
      D.piece ends (S.cx F (i + 1)) (S.ce F i) (S.ce F (i + 1)) ∧
    D.kend ends (S.cx F (i + 1)) (S.ce F (i + 1)) ∈
      D.piece ends (S.cx F (i + 1)) (S.ce F i) (S.ce F (i + 1)) := by
  have J0 := joins_inc ends (S.J F i)
  have J1 := joins_inc ends (S.J F (i + 1))
  obtain ⟨p1, p2, -⟩ := D.piece_props ends ((S.he F).ne (succ_ne_fin4 i)) J0.1 (S.hok F i)
    (S.hok F (i + 1)) (S.hov F (i + 1)) J0.2.2 J1.1 J1.2.1
  exact ⟨List.mem_of_head? p1, List.mem_of_getLast? p2⟩

/- (W1) A point of the loop of `F` on an edge wall `f` forces `f` to be an edge of `F`. -/
theorem edge_of_loop {F : ι} {c : ℕ × ℕ} (hc : c ∈ S.loop F) {f : β} (hf : D.ok (.edge f))
    (hcf : c ∈ D.wall (.edge f)) : ∃ i, S.ce F i = f := by
  obtain ⟨k, -, hk⟩ := S.loop_wall hc hf hcf
  obtain ⟨i, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩ := S.arc_cases F k <;> rw [h1] at hk
  · simp only [MWall.Adj, MWall.edge.injEq, or_false] at hk; exact ⟨i, hk⟩
  · simp only [MWall.Adj, reduceCtorEq, false_or] at hk; exact ⟨i, hk⟩
  · simp [MWall.Adj] at hk
  · simp only [MWall.Adj, reduceCtorEq, false_or] at hk; exact ⟨i + 1, hk⟩

/- (W2) A point of the loop of `F` on the vertex wall of `z` lies on the piece of `z`, and `z` is a
corner of `F`. -/
private theorem vert_of_loop {F : ι} {c : ℕ × ℕ} (hc : c ∈ S.loop F) {z : α} (hz : D.ok (.vert z))
    (hcz : c ∈ D.wall (.vert z)) : ∃ i, S.cx F (i + 1) = z ∧
      c ∈ D.piece ends z (S.ce F i) (S.ce F (i + 1)) := by
  obtain ⟨k, hck, hk⟩ := S.loop_wall hc hz hcz
  obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := S.arc_cases F k <;> rw [h1] at hk <;>
    rw [h2] at hck
  · simp [MWall.Adj] at hk
  · simp only [MWall.Adj, reduceCtorEq, false_or] at hk
    subst hk
    refine ⟨i, rfl, ?_⟩
    rw [(S.kap_vert F i).1 c hck hcz]; exact (S.piece_ends F i).1
  · simp only [MWall.Adj, MWall.vert.injEq, or_false] at hk
    subst hk; exact ⟨i, rfl, hck⟩
  · simp only [MWall.Adj, reduceCtorEq, false_or] at hk
    subst hk
    refine ⟨i, rfl, ?_⟩
    rw [(S.kap_vert F i).2 c (List.mem_reverse.mp hck) hcz]; exact (S.piece_ends F i).2

/- (W3) A point of the loop of `F` on the connector of `z` and an edge `f` of no side of `F` lies
on the vertex wall of `z`. -/
private theorem conn_of_loop {F : ι} {c : ℕ × ℕ} (hc : c ∈ S.loop F) {z : α} {f : β}
    (hzf : D.ok (.conn z f)) (hcz : c ∈ D.wall (.conn z f)) (hf : ∀ i, S.ce F i ≠ f) :
    c ∈ D.wall (.vert z) := by
  obtain ⟨k, hck, hk⟩ := S.loop_wall hc hzf hcz
  have hw := S.arc_sub F k c hck
  obtain ⟨i, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩ := S.arc_cases F k <;> rw [h1] at hk hw
  · simp only [MWall.Adj, reduceCtorEq, false_or] at hk; exact absurd hk.symm (hf i)
  · simp only [MWall.Adj, MWall.conn.injEq, or_false] at hk; exact absurd hk.2 (hf i)
  · simp only [MWall.Adj, reduceCtorEq, false_or] at hk; rw [hk]; exact hw
  · simp only [MWall.Adj, MWall.conn.injEq, or_false] at hk; exact absurd hk.2 (hf (i + 1))

/- Points of the mesh network: points of the loop of some face. -/
def net (c : ℕ × ℕ) : Prop := ∃ F k, c ∈ S.arc F k

/- Network points off the loop of `F`. -/
def rest (F : ι) (c : ℕ × ℕ) : Prop := S.net c ∧ c ∉ S.loop F

/- `f` is a side of `F`. -/
def IsEdge (F : ι) (f : β) : Prop := ∃ i, S.ce F i = f

/- `z` is a corner of `F`. -/
def Corner (F : ι) (z : α) : Prop := ∃ i, S.cx F i = z

private theorem corner_of_edge {F : ι} {f : β} (hf : S.IsEdge F f) {z : α}
    (hz : z = (ends f).1 ∨ z = (ends f).2) : S.Corner F z := by
  obtain ⟨j, rfl⟩ := hf
  obtain ⟨he | he, -⟩ := S.J F j <;> rw [he] at hz <;> rcases hz with rfl | rfl
  exacts [⟨j, rfl⟩, ⟨j + 1, rfl⟩, ⟨j + 1, rfl⟩, ⟨j, rfl⟩]

private theorem edge_at_corner {F : ι} {j j' : Fin 4}
    (h : S.cx F (j + 1) = (ends (S.ce F j')).1 ∨ S.cx F (j + 1) = (ends (S.ce F j')).2) :
    j' = j ∨ j' = j + 1 := by
  obtain ⟨he | he, -⟩ := S.J F j' <;> rw [he] at h <;> simp only at h <;>
    rcases h with h | h <;> have h' := (S.hx F) h
  · right; rw [h']
  · left; exact (add_right_cancel h').symm
  · left; exact (add_right_cancel h').symm
  · right; rw [h']

/- Incidence data of the arcs of a face, at the corner `i + 1`. -/
theorem inc (F : ι) (i : Fin 4) :
    (ends (S.ce F i)).1 ≠ (ends (S.ce F i)).2 ∧
    (S.cx F (i + 1) = (ends (S.ce F i)).1 ∨ S.cx F (i + 1) = (ends (S.ce F i)).2) ∧
    (S.cx F (i + 1) = (ends (S.ce F (i + 1))).1 ∨ S.cx F (i + 1) = (ends (S.ce F (i + 1))).2) := by
  have J0 := joins_inc ends (S.J F i)
  have J1 := joins_inc ends (S.J F (i + 1))
  exact ⟨J0.1, J0.2.2, J1.2.1⟩

theorem okc_of (F : ι) (i : Fin 4) {z : α}
    (hz : z = (ends (S.ce F i)).1 ∨ z = (ends (S.ce F i)).2) : D.ok (.conn z (S.ce F i)) := by
  rcases hz with rfl | rfl; exacts [(S.hok F i).1, (S.hok F i).2]

/- (F1) Cores of edge walls off the sides of `F` lie in the rest of `F`. -/
theorem gam_rest {F : ι} (F1 : ι) (i1 : Fin 4) (hf : ¬ S.IsEdge F (S.ce F1 i1)) :
    ∀ c ∈ D.gam ends (S.ce F1 i1), S.rest F c := by
  intro c hc
  have J0 := joins_inc ends (S.J F1 i1)
  refine ⟨⟨F1, ⟨4 * i1.val, by omega⟩, ?_⟩, fun hl => hf ?_⟩
  · rw [show S.arc F1 ⟨4 * i1.val, by omega⟩ = D.dgam ends (S.cx F1 i1) (S.ce F1 i1)
      from D.faceArc_m0 ends _ _ _ i1 (by simp) (by simp)]
    unfold dgam; split_ifs
    · exact hc
    · exact List.mem_reverse.mpr hc
  · have hok := (D.okc _ _ (S.hok F1 i1).1).2
    have hcw : c ∈ D.wall (.edge (S.ce F1 i1)) := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ :=
        D.gamma_props _ _ (S.ce F1 i1) J0.1 (S.hok F1 i1).1 (S.hok F1 i1).2
      exact h c hc
    exact S.edge_of_loop hl hok hcw

private theorem gam_chain (F1 : ι) (i1 : Fin 4) : (D.gam ends (S.ce F1 i1)).IsChain GridAdj := by
  have J0 := joins_inc ends (S.J F1 i1)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    D.gamma_props _ _ (S.ce F1 i1) J0.1 (S.hok F1 i1).1 (S.hok F1 i1).2
  exact h

/- (F2) Let the core of the connector of `z` on an edge `f` off the sides of `F` lie in the network.
Then it lies in the rest of `F`, except possibly where it reaches the vertex wall of `z`, and each
of its points in the rest of `F` is joined inside the rest to the end of the core of `f` on this
connector. -/
private theorem kap_reach {F : ι} {z : α} {f : β} (hne : (ends f).1 ≠ (ends f).2)
    (hz : z = (ends f).1 ∨ z = (ends f).2) (o1 : D.ok (.conn (ends f).1 f))
    (o2 : D.ok (.conn (ends f).2 f)) (hnet : ∀ c ∈ D.kap ends z f, S.net c) (hf : ¬ S.IsEdge F f) :
    (∀ c ∈ D.kap ends z f, c ≠ D.kend ends z f → S.rest F c) ∧
    (∀ c ∈ D.kap ends z f, c ≠ D.kend ends z f → Reach (S.rest F) c (D.gend ends z f)) ∧
    (S.rest F (D.kend ends z f) → Reach (S.rest F) (D.kend ends z f) (D.gend ends z f)) := by
  obtain ⟨cv, k1, k2, k3, -, k5, k6, k7, k8, k9⟩ := D.kap_props ends z f hne hz o1 o2
  have hk : D.kend ends z f = cv := by simp [kend, k2]
  rw [hk]
  have ozf : D.ok (.conn z f) := by rcases hz with rfl | rfl <;> assumption
  have hr : ∀ c ∈ D.kap ends z f, c ≠ cv → S.rest F c := by
    intro c hc hcv
    refine ⟨hnet c hc, fun hl => hcv ?_⟩
    exact k5 c hc (S.conn_of_loop hl ozf (k9 c hc) (fun i hi => hf ⟨i, hi⟩))
  have hne' : D.kap ends z f ≠ [] := by intro h; rw [h] at k6; simp at k6
  have hsplit := List.dropLast_append_getLast hne'
  rw [List.getLast?_eq_some_getLast hne', Option.some.injEq] at k2
  have hd : ∀ c ∈ D.kap ends z f, c ≠ cv → c ∈ (D.kap ends z f).dropLast := by
    intro c hc hcv
    rw [← hsplit, List.mem_append] at hc
    rcases hc with hc | hc
    · exact hc
    · simp only [List.mem_singleton] at hc; exact absurd (hc.trans k2) hcv
  have hdl : ∀ c ∈ (D.kap ends z f).dropLast, c ≠ cv := by
    intro c hc hcv
    have h7 : ((D.kap ends z f).dropLast ++ [(D.kap ends z f).getLast hne']).Nodup := by
      rw [hsplit]; exact k7
    have := List.nodup_append.mp h7
    exact this.2.2 c hc _ (List.mem_singleton_self _) (hcv.trans k2.symm)
  have hg : D.gend ends z f ∈ (D.kap ends z f).dropLast := by
    obtain ⟨a, t, ht⟩ : ∃ a t, D.kap ends z f = a :: t := by
      rcases h : D.kap ends z f with _ | ⟨a, t⟩
      · exact absurd h hne'
      · exact ⟨a, t, rfl⟩
    rw [ht] at k1 k6 ⊢
    simp only [List.head?_cons, Option.some.injEq] at k1
    rcases t with _ | ⟨b, t⟩
    · simp at k6
    · rw [List.dropLast_cons_cons]; exact k1 ▸ List.mem_cons_self
  have hchain : (D.kap ends z f).dropLast.IsChain GridAdj :=
    k8.infix (List.dropLast_prefix _).isInfix
  refine ⟨hr, fun c hc hcv => Reach.of_chain hchain (fun x hx => hr x
    (List.mem_of_mem_dropLast hx) (hdl x hx)) c (hd c hc hcv) _ hg, fun hcv => ?_⟩
  have hcvm : cv ∈ D.kap ends z f := k2 ▸ List.getLast_mem hne'
  refine Reach.of_chain k8 (fun x hx => ?_) cv hcvm _ (List.mem_of_mem_dropLast hg)
  by_cases h : x = cv
  · rw [h]; exact hcv
  · exact hr x hx h

/- (F3) A point of the rest of `F` on a vertex piece is joined, inside the rest of `F`, to an end
of the piece that lies in the rest of `F`, on an edge off the sides of `F`. -/
private theorem piece_reach {F F' : ι} (i : Fin 4) {c : ℕ × ℕ}
    (hc : c ∈ D.piece ends (S.cx F' (i + 1)) (S.ce F' i) (S.ce F' (i + 1))) (hrest : S.rest F c) :
    ∃ h, (h = S.ce F' i ∨ h = S.ce F' (i + 1)) ∧ ¬ S.IsEdge F h ∧
      S.rest F (D.kend ends (S.cx F' (i + 1)) h) ∧
      Reach (S.rest F) c (D.kend ends (S.cx F' (i + 1)) h) := by
  set z := S.cx F' (i + 1) with hzdef
  set V := D.wall (.vert z) with hVdef
  have hV := D.path (.vert z) (S.hov F' (i + 1))
  have hnd := hV.2.1
  obtain ⟨n0, n1, n2⟩ := S.inc F' i
  have J1 := joins_inc ends (S.J F' (i + 1))
  have mf := (D.kend_mem ends n0 (S.hok F' i) n1).2.1
  have mg := (D.kend_mem ends J1.1 (S.hok F' (i + 1)) n2).2.1
  set a := V.idxOf (D.kend ends z (S.ce F' i)) with hadef
  set b := V.idxOf (D.kend ends z (S.ce F' (i + 1))) with hbdef
  have ha : a < V.length := List.idxOf_lt_length_of_mem mf
  have hb : b < V.length := List.idxOf_lt_length_of_mem mg
  have Va : V[a] = D.kend ends z (S.ce F' i) := List.getElem_idxOf ha
  have Vb : V[b] = D.kend ends z (S.ce F' (i + 1)) := List.getElem_idxOf hb
  have hpiece : D.piece ends z (S.ce F' i) (S.ce F' (i + 1)) = between V a b := rfl
  have pnet : ∀ x ∈ between V a b, S.net x := fun x hx =>
    ⟨F', ⟨4 * i.val + 2, by omega⟩, by
      rw [show S.arc F' ⟨4 * i.val + 2, by omega⟩ = D.piece ends z (S.ce F' i) (S.ce F' (i + 1))
        from D.faceArc_m2 ends _ _ _ i (by simp only; omega) (by simp only; omega), hpiece];
          exact hx⟩
  rw [hpiece] at hc
  obtain ⟨m, hm1, hm2, hm, rfl⟩ := mem_between hc
  have notEdge : ∀ h, (h = S.ce F' i ∨ h = S.ce F' (i + 1)) → (∀ j0 : Fin 4,
      S.cx F (j0 + 1) = z → V.idxOf (D.kend ends z h) ≠ V.idxOf (D.kend ends z (S.ce F j0)) ∧
        V.idxOf (D.kend ends z h) ≠ V.idxOf (D.kend ends z (S.ce F (j0 + 1)))) →
          ¬ S.IsEdge F h := by
    rintro h hh hidx ⟨j', rfl⟩
    have hzh : z = (ends (S.ce F j')).1 ∨ z = (ends (S.ce F j')).2 := by
      rcases hh with hh | hh <;> rw [hh]; exacts [n1, n2]
    obtain ⟨j0, hj0⟩ := S.corner_of_edge ⟨j', rfl⟩ hzh
    have hj0' : S.cx F (j0 - 1 + 1) = z := by rw [sub_add_cancel]; exact hj0
    rw [← hj0'] at hzh
    rcases S.edge_at_corner hzh with rfl | rfl
    · exact (hidx _ hj0').1 rfl
    · exact (hidx _ hj0').2 rfl
  by_cases hcor : S.Corner F z
  · obtain ⟨j0, hj0⟩ := hcor
    set j := j0 - 1
    have hj : S.cx F (j + 1) = z := by simp only [j, sub_add_cancel]; exact hj0
    obtain ⟨o0, o1, o2⟩ := S.inc F j
    have J1' := joins_inc ends (S.J F (j + 1))
    have mc := (D.kend_mem ends o0 (S.hok F j) (hj ▸ o1)).2.1
    have md := (D.kend_mem ends J1'.1 (S.hok F (j + 1)) (hj ▸ o2)).2.1
    set c0 := V.idxOf (D.kend ends z (S.ce F j))
    set d0 := V.idxOf (D.kend ends z (S.ce F (j + 1)))
    have hc0 : c0 < V.length := List.idxOf_lt_length_of_mem mc
    have hd0 : d0 < V.length := List.idxOf_lt_length_of_mem md
    have inLoop : ∀ t (ht : t < V.length), V[t] ∈ S.loop F → min c0 d0 ≤ t ∧ t ≤ max c0 d0 := by
      intro t ht hl
      obtain ⟨i', hi', hp⟩ := S.vert_of_loop hl (S.hov F' (i + 1)) (List.getElem_mem ht)
      have : i' = j := add_right_cancel ((S.hx F) (hi'.trans hj.symm))
      subst this
      obtain ⟨t', h1, h2, ht', he⟩ := mem_between hp
      have := (List.Nodup.getElem_inj_iff hnd).mp he
      subst this; exact ⟨h1, h2⟩
    have kendLoop : ∀ t (ht : t < V.length), V[t] = D.kend ends z (S.ce F j) ∨
        V[t] = D.kend ends z (S.ce F (j + 1)) → min c0 d0 ≤ t ∧ t ≤ max c0 d0 := by
      intro t ht h
      have hidx : V.idxOf V[t] = t := hnd.idxOf_getElem t ht
      rcases h with h | h
      · have : t = c0 := by rw [← hidx, h]
        omega
      · have : t = d0 := by rw [← hidx, h]
        omega
    have hm' : m < min c0 d0 ∨ max c0 d0 < m := by
      by_contra hno
      push Not at hno
      apply hrest.2
      rw [S.mem_loop]
      refine ⟨⟨4 * j.val + 2, by omega⟩, ?_⟩
      rw [show S.arc F ⟨4 * j.val + 2, by omega⟩ = D.piece ends (S.cx F (j + 1)) (S.ce F j)
        (S.ce F (j + 1)) from D.faceArc_m2 ends _ _ _ j (by simp only; omega) (by simp only; omega),
          hj]
      exact getElem_mem_between hno.1 hno.2 hm
    -- the chain from `V[m]` to the end `V[e0]` of the piece on the same side
    have side : ∀ e0, (e0 = a ∨ e0 = b) → (min e0 m ≤ min a b) ∨ True →
        (∀ t (ht : t < V.length), min e0 m ≤ t → t ≤ max e0 m → t < min c0 d0 ∨ max c0 d0 < t) →
        min a b ≤ min e0 m → max e0 m ≤ max a b →
        ∃ (he0 : e0 < V.length), S.rest F V[e0] ∧ Reach (S.rest F) V[m] V[e0] := by
      intro e0 he0 _ hout hlo hhi
      have he0l : e0 < V.length := by rcases he0 with rfl | rfl <;> assumption
      have hr : ∀ t (ht : t < V.length), min e0 m ≤ t → t ≤ max e0 m → S.rest F V[t] := by
        intro t ht h1 h2
        refine ⟨pnet _ (getElem_mem_between (by omega) (by omega) ht), fun hl => ?_⟩
        have := inLoop t ht hl
        rcases hout t ht h1 h2 with h | h <;> omega
      refine ⟨he0l, hr e0 he0l (by omega) (by omega), ?_⟩
      refine Reach.of_chain (isChain_between hV.2.2 m e0) (fun x hx => ?_) _
        (getElem_mem_between (by omega) (by omega) hm) _
        (getElem_mem_between (by omega) (by omega) he0l)
      obtain ⟨t, h1, h2, ht, rfl⟩ := mem_between hx
      exact hr t ht (by omega) (by omega)
    rcases hm' with hm' | hm'
    · -- the low end
      rcases Nat.le_total a b with hab | hab
      · obtain ⟨_, hr, hreach⟩ := side a (.inl rfl) (.inr trivial)
          (fun t ht h1 h2 => .inl (by omega)) (by omega) (by omega)
        refine ⟨S.ce F' i, .inl rfl, notEdge _ (.inl rfl) fun j1 hj1 => ?_, Va ▸ hr, Va ▸ hreach⟩
        have : j1 = j := add_right_cancel ((S.hx F) (hj1.trans hj.symm))
        subst this
        exact ⟨by omega, by omega⟩
      · obtain ⟨_, hr, hreach⟩ := side b (.inr rfl) (.inr trivial)
          (fun t ht h1 h2 => .inl (by omega)) (by omega) (by omega)
        refine ⟨S.ce F' (i + 1), .inr rfl, notEdge _ (.inr rfl) fun j1 hj1 => ?_, Vb ▸ hr,
          Vb ▸ hreach⟩
        have : j1 = j := add_right_cancel ((S.hx F) (hj1.trans hj.symm))
        subst this
        exact ⟨by omega, by omega⟩
    · -- the high end
      rcases Nat.le_total a b with hab | hab
      · obtain ⟨_, hr, hreach⟩ := side b (.inr rfl) (.inr trivial)
          (fun t ht h1 h2 => .inr (by omega)) (by omega) (by omega)
        refine ⟨S.ce F' (i + 1), .inr rfl, notEdge _ (.inr rfl) fun j1 hj1 => ?_, Vb ▸ hr,
          Vb ▸ hreach⟩
        have : j1 = j := add_right_cancel ((S.hx F) (hj1.trans hj.symm))
        subst this
        exact ⟨by omega, by omega⟩
      · obtain ⟨_, hr, hreach⟩ := side a (.inl rfl) (.inr trivial)
          (fun t ht h1 h2 => .inr (by omega)) (by omega) (by omega)
        refine ⟨S.ce F' i, .inl rfl, notEdge _ (.inl rfl) fun j1 hj1 => ?_, Va ▸ hr, Va ▸ hreach⟩
        have : j1 = j := add_right_cancel ((S.hx F) (hj1.trans hj.symm))
        subst this
        exact ⟨by omega, by omega⟩
  · -- `z` is not a corner of `F`: the whole piece lies in the rest of `F`
    have hr : ∀ x ∈ between V a b, S.rest F x := fun x hx => ⟨pnet x hx, fun hl => hcor (by
      obtain ⟨i', hi', -⟩ := S.vert_of_loop hl (S.hov F' (i + 1)) (between_sub hx)
      exact ⟨i' + 1, hi'⟩)⟩
    have hka : D.kend ends z (S.ce F' i) ∈ between V a b :=
      Va ▸ getElem_mem_between (by omega) (by omega) ha
    refine ⟨S.ce F' i, .inl rfl, fun hE => hcor (S.corner_of_edge hE n1), hr _ hka,
      Reach.of_chain (isChain_between hV.2.2 a b) hr _ hc _ hka⟩

theorem arc_m0 (F : ι) (i : Fin 4) :
    S.arc F ⟨4 * i.val, by omega⟩ = D.dgam ends (S.cx F i) (S.ce F i) :=
  D.faceArc_m0 ends _ _ _ i (by simp) (by simp)

theorem arc_m1 (F : ι) (i : Fin 4) :
    S.arc F ⟨4 * i.val + 1, by omega⟩ = D.kap ends (S.cx F (i + 1)) (S.ce F i) :=
  D.faceArc_m1 ends _ _ _ i (by simp only; omega) (by simp only; omega)

theorem arc_m3 (F : ι) (i : Fin 4) :
    S.arc F ⟨4 * i.val + 3, by omega⟩ = (D.kap ends (S.cx F (i + 1)) (S.ce F (i + 1))).reverse :=
  D.faceArc_m3 ends _ _ _ i (by simp only; omega) (by simp only; omega)

theorem mem_dgam {x : α} {e : β} {c : ℕ × ℕ} : c ∈ D.dgam ends x e ↔ c ∈ D.gam ends e := by
  unfold dgam; split_ifs <;> simp

/- Cores on the sides of `F` lie on its loop. -/
theorem gam_loop {F : ι} (j : Fin 4) : ∀ c ∈ D.gam ends (S.ce F j), c ∈ S.loop F :=
  fun c hc => S.mem_loop.mpr ⟨_, by rw [S.arc_m0]; exact mem_dgam.mpr hc⟩

private theorem kap_loop {F : ι} {f : β} (hf : S.IsEdge F f) {z : α}
    (hz : z = (ends f).1 ∨ z = (ends f).2) :
    ∀ c ∈ D.kap ends z f, c ∈ S.loop F := by
  obtain ⟨j, rfl⟩ := hf
  intro c hc
  obtain ⟨he | he, -⟩ := S.J F j <;> rw [he] at hz <;> simp only at hz <;> rcases hz with rfl | rfl
  · refine S.mem_loop.mpr ⟨⟨4 * (j - 1).val + 3, by omega⟩, ?_⟩
    rw [S.arc_m3, sub_add_cancel]; exact List.mem_reverse.mpr hc
  · exact S.mem_loop.mpr ⟨_, by rw [S.arc_m1]; exact hc⟩
  · exact S.mem_loop.mpr ⟨_, by rw [S.arc_m1]; exact hc⟩
  · refine S.mem_loop.mpr ⟨⟨4 * (j - 1).val + 3, by omega⟩, ?_⟩
    rw [S.arc_m3, sub_add_cancel]; exact List.mem_reverse.mpr hc

private theorem kap_net (F' : ι) (i : Fin 4) :
    (∀ c ∈ D.kap ends (S.cx F' (i + 1)) (S.ce F' i), S.net c) ∧
    (∀ c ∈ D.kap ends (S.cx F' (i + 1)) (S.ce F' (i + 1)), S.net c) :=
  ⟨fun c hc => ⟨F', _, by rw [S.arc_m1]; exact hc⟩,
   fun c hc => ⟨F', _, by rw [S.arc_m3]; exact List.mem_reverse.mpr hc⟩⟩

theorem gend_mem {f : β} (hne : (ends f).1 ≠ (ends f).2) (o1 : D.ok (.conn (ends f).1 f))
    (o2 : D.ok (.conn (ends f).2 f)) {z : α} (hz : z = (ends f).1 ∨ z = (ends f).2) :
    D.gend ends z f ∈ D.gam ends f := by
  obtain ⟨-, -, g3, g4, -⟩ := D.gam_props ends f hne o1 o2
  rcases hz with rfl | rfl; exacts [g3, g4]

/- Every point of the rest of `F` is joined inside it to the core of an edge off the sides
of `F`. -/
private theorem to_gam {F : ι} {p : ℕ × ℕ} (hp : S.rest F p) : ∃ F1 i1, ¬ S.IsEdge F (S.ce F1 i1) ∧
    ∃ c ∈ D.gam ends (S.ce F1 i1), Reach (S.rest F) p c := by
  obtain ⟨F', k, hk⟩ := hp.1
  obtain ⟨i, ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩⟩ := S.arc_cases F' k <;> rw [h2] at hk
  · have hg := mem_dgam.mp hk
    have hnot : ¬ S.IsEdge F (S.ce F' i) := by
      rintro ⟨j, hj⟩; exact hp.2 (S.gam_loop j p (hj ▸ hg))
    exact ⟨F', i, hnot, p, hg, Reach.refl hp⟩
  · obtain ⟨n0, n1, n2⟩ := S.inc F' i
    have hnot : ¬ S.IsEdge F (S.ce F' i) := fun hE => hp.2 (S.kap_loop hE n1 p hk)
    obtain ⟨-, r2, r3⟩ := S.kap_reach n0 n1 (S.hok F' i).1 (S.hok F' i).2 (S.kap_net F' i).1 hnot
    refine ⟨F', i, hnot, _, gend_mem (D := D) n0 (S.hok F' i).1 (S.hok F' i).2 n1, ?_⟩
    by_cases hpk : p = D.kend ends (S.cx F' (i + 1)) (S.ce F' i)
    · rw [hpk] at hp ⊢; exact r3 hp
    · exact r2 p hk hpk
  · obtain ⟨h, hh, hnot, hrest, hreach⟩ := S.piece_reach i hk hp
    obtain ⟨n0, n1, n2⟩ := S.inc F' i
    have J1 := joins_inc ends (S.J F' (i + 1))
    rcases hh with rfl | rfl
    · obtain ⟨-, -, r3⟩ := S.kap_reach n0 n1 (S.hok F' i).1 (S.hok F' i).2 (S.kap_net F' i).1 hnot
      exact ⟨F', i, hnot, _, gend_mem (D := D) n0 (S.hok F' i).1 (S.hok F' i).2 n1,
        hreach.trans (r3 hrest)⟩
    · obtain ⟨-, -, r3⟩ := S.kap_reach J1.1 n2 (S.hok F' (i + 1)).1 (S.hok F' (i + 1)).2
        (S.kap_net F' i).2 hnot
      exact ⟨F', i + 1, hnot, _, gend_mem (D := D) J1.1 (S.hok F' (i + 1)).1
        (S.hok F' (i + 1)).2 n2,
        hreach.trans (r3 hrest)⟩
  · obtain ⟨n0, n1, n2⟩ := S.inc F' i
    have J1 := joins_inc ends (S.J F' (i + 1))
    have hk' := List.mem_reverse.mp hk
    have hnot : ¬ S.IsEdge F (S.ce F' (i + 1)) := fun hE => hp.2 (S.kap_loop hE n2 p hk')
    obtain ⟨-, r2, r3⟩ := S.kap_reach J1.1 n2 (S.hok F' (i + 1)).1 (S.hok F' (i + 1)).2
      (S.kap_net F' i).2 hnot
    refine ⟨F', i + 1, hnot, _, gend_mem (D := D) J1.1 (S.hok F' (i + 1)).1 (S.hok F' (i + 1)).2 n2,
      ?_⟩
    by_cases hpk : p = D.kend ends (S.cx F' (i + 1)) (S.ce F' (i + 1))
    · rw [hpk] at hp ⊢; exact r3 hp
    · exact r2 p hk' hpk

private theorem gam_reach {F : ι} (F1 : ι) (i1 : Fin 4) (hf : ¬ S.IsEdge F (S.ce F1 i1)) :
    ∀ c ∈ D.gam ends (S.ce F1 i1), ∀ d ∈ D.gam ends (S.ce F1 i1), Reach (S.rest F) c d :=
  Reach.of_chain (S.gam_chain F1 i1) (S.gam_rest F1 i1 hf)

/- Two edges meeting at a corner of a face `F'` that is not a corner of `F`: their cores are
joined inside the rest of `F`. -/
private theorem gam_link {F F' : ι} (i : Fin 4) (hz : ¬ S.Corner F (S.cx F' (i + 1))) :
    ∀ c ∈ D.gam ends (S.ce F' i), ∀ d ∈ D.gam ends (S.ce F' (i + 1)), Reach (S.rest F) c d := by
  intro c hc d hd
  obtain ⟨n0, n1, n2⟩ := S.inc F' i
  have J1 := joins_inc ends (S.J F' (i + 1))
  have hnf : ¬ S.IsEdge F (S.ce F' i) := fun hE => hz (S.corner_of_edge hE n1)
  have hng : ¬ S.IsEdge F (S.ce F' (i + 1)) := fun hE => hz (S.corner_of_edge hE n2)
  set z := S.cx F' (i + 1)
  have offV : ∀ x ∈ D.wall (.vert z), x ∉ S.loop F := fun x hx hl => hz (by
    obtain ⟨i', hi', -⟩ := S.vert_of_loop hl (S.hov F' (i + 1)) hx
    exact ⟨i' + 1, hi'⟩)
  have kf := D.kend_mem ends n0 (S.hok F' i) n1
  have kg := D.kend_mem ends J1.1 (S.hok F' (i + 1)) n2
  have rf : S.rest F (D.kend ends z (S.ce F' i)) :=
    ⟨(S.kap_net F' i).1 _ (List.mem_of_getLast? kf.1), offV _ kf.2.1⟩
  have rg : S.rest F (D.kend ends z (S.ce F' (i + 1))) :=
    ⟨(S.kap_net F' i).2 _ (List.mem_of_getLast? kg.1), offV _ kg.2.1⟩
  obtain ⟨-, -, a3⟩ := S.kap_reach n0 n1 (S.hok F' i).1 (S.hok F' i).2 (S.kap_net F' i).1 hnf
  obtain ⟨-, -, b3⟩ := S.kap_reach J1.1 n2 (S.hok F' (i + 1)).1 (S.hok F' (i + 1)).2
    (S.kap_net F' i).2 hng
  obtain ⟨p1, p2, -, -, p5, p6⟩ := D.piece_props ends ((S.he F').ne (succ_ne_fin4 i)) n0
    (S.hok F' i) (S.hok F' (i + 1)) (S.hov F' (i + 1)) n1 J1.1 n2
  have pr : ∀ x ∈ D.piece ends z (S.ce F' i) (S.ce F' (i + 1)), S.rest F x := fun x hx =>
    ⟨⟨F', ⟨4 * i.val + 2, by omega⟩, by
      rw [show S.arc F' ⟨4 * i.val + 2, by omega⟩ = D.piece ends z (S.ce F' i) (S.ce F' (i + 1))
        from D.faceArc_m2 ends _ _ _ i (by simp only; omega) (by simp only; omega)]; exact hx⟩,
     offV x (p6 x hx)⟩
  have hpiece := Reach.of_chain p5 pr _ (List.mem_of_head? p1) _ (List.mem_of_getLast? p2)
  have g1 := gend_mem (D := D) n0 (S.hok F' i).1 (S.hok F' i).2 n1
  have g2 := gend_mem (D := D) J1.1 (S.hok F' (i + 1)).1 (S.hok F' (i + 1)).2 n2
  exact ((S.gam_reach F' i hnf c hc _ g1).trans (a3 rf).symm).trans
    (hpiece.trans ((b3 rg).trans (S.gam_reach F' (i + 1) hng _ g2 d hd)))

/- Two edges are linked when they meet at a corner, not a corner of `F`, of some face. -/
def EdgeRel (F : ι) (f g : β) : Prop :=
  ∃ F' i, ¬ S.Corner F (S.cx F' (i + 1)) ∧
    ((S.ce F' i = f ∧ S.ce F' (i + 1) = g) ∨ (S.ce F' i = g ∧ S.ce F' (i + 1) = f))

/- **The rest of a face is connected**, when the edges off its sides are linked. -/
private theorem rest_reach {F : ι}
    (hconn : ∀ F1 i1 F2 i2, ¬ S.IsEdge F (S.ce F1 i1) → ¬ S.IsEdge F (S.ce F2 i2) →
      Relation.ReflTransGen (S.EdgeRel F) (S.ce F1 i1) (S.ce F2 i2))
    {p q : ℕ × ℕ} (hp : S.rest F p) (hq : S.rest F q) : Reach (S.rest F) p q := by
  obtain ⟨F1, i1, h1, c, hc, hpc⟩ := S.to_gam hp
  obtain ⟨F2, i2, h2, d, hd, hqd⟩ := S.to_gam hq
  have key : ∀ g, Relation.ReflTransGen (S.EdgeRel F) (S.ce F1 i1) g →
      ∃ F3 i3, S.ce F3 i3 = g ∧ ¬ S.IsEdge F g ∧ ∀ d' ∈ D.gam ends g, Reach (S.rest F) c d' := by
    intro g hg
    induction hg with
    | refl => exact ⟨F1, i1, rfl, h1, fun d' hd' => S.gam_reach F1 i1 h1 c hc d' hd'⟩
    | tail _ hr ih =>
      obtain ⟨F3, i3, rfl, -, hreach⟩ := ih
      obtain ⟨F', i, hz, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hr
      · obtain ⟨n0, n1, n2⟩ := S.inc F' i
        have hng : ¬ S.IsEdge F (S.ce F' (i + 1)) := fun hE => hz (S.corner_of_edge hE n2)
        refine ⟨F', i + 1, e2, e2 ▸ hng, fun d' hd' => ?_⟩
        have g1 := gend_mem (D := D) n0 (S.hok F' i).1 (S.hok F' i).2 n1
        rw [← e1] at hreach
        rw [← e2] at hd'
        exact (hreach _ g1).trans (S.gam_link i hz _ g1 d' hd')
      · obtain ⟨n0, n1, n2⟩ := S.inc F' i
        have J1 := joins_inc ends (S.J F' (i + 1))
        have hnf : ¬ S.IsEdge F (S.ce F' i) := fun hE => hz (S.corner_of_edge hE n1)
        refine ⟨F', i, e1, e1 ▸ hnf, fun d' hd' => ?_⟩
        have g2 := gend_mem (D := D) J1.1 (S.hok F' (i + 1)).1 (S.hok F' (i + 1)).2 n2
        rw [← e2] at hreach
        rw [← e1] at hd'
        exact (hreach _ g2).trans (S.gam_link i hz d' hd' _ g2).symm
  obtain ⟨-, -, -, -, hfin⟩ := key _ (hconn F1 i1 F2 i2 h1 h2)
  exact (hpc.trans (hfin d hd)).trans hqd.symm

/- **The rest of a face lies on one side of its loop**, when the edges off the sides of the face are
linked. -/
theorem rest_wind {F : ι}
    (hconn : ∀ F1 i1 F2 i2, ¬ S.IsEdge F (S.ce F1 i1) → ¬ S.IsEdge F (S.ce F2 i2) →
      Relation.ReflTransGen (S.EdgeRel F) (S.ce F1 i1) (S.ce F2 i2))
    {p q : ℕ × ℕ} (hp : S.rest F p) (hq : S.rest F q) :
    wind (csteps (S.loop F)) ((p.1 : ℤ), (p.2 : ℤ)) =
      wind (csteps (S.loop F)) ((q.1 : ℤ), (q.2 : ℤ)) :=
  wind_eq_of_reach (closed_csteps _) (S.simple F).adj (fun _ hx _ he =>
    ⟨fun h => hx.2 (h ▸ (mem_csteps he).1), fun h => hx.2 (h ▸ (mem_csteps he).2)⟩)
    (S.rest_reach hconn hp hq)

end FaceSys

end MeshDrawing

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
