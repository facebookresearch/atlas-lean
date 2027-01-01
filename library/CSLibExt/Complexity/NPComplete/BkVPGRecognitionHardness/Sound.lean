/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Pins
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Transform
import CSLibExt.Complexity.KeyTheorems.Fagin.Arith
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Soundness of the pinned graph

From a `B_k`-VPG model of the pinned graph (`k ≥ 1`): transform it, read the drawing of each pin,
and take the tip of the first host of each pin. Tips are straight, and two tips meet exactly when
the vertices are adjacent. With far points for the vertices on no edge, they form a `B_0`-VPG model
of the graph.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
open MetaMathlibExt.Complexity.KeyTheorems.Fagin.Arith (mul_add_uniq)

open MeshDrawing

/- The doors of a host and of its partner are different edges. -/
private theorem door_host_part (k oy r r' : ℕ) : door k oy true r ≠ door k oy false r' := by
  intro h
  have hc : cell k oy true r = cell k oy false r' := by
    unfold door at h; split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> exact h.1
  have hr : r = r' := by
    have h1 := cell_sum k oy true r
    have h2 := cell_sum k oy false r'
    rw [hc] at h1; omega
  subst hr
  unfold door at h
  have : (step k true r = (1, 0)) ↔ ¬ (step k false r = (1, 0)) := by
    unfold step; cases dirU k (roomOf k r) <;> simp
  split_ifs at h with h1 h2 h2 <;> simp_all

private theorem door_valid (k oy : ℕ) (hoy : oy ≤ k + 5) (b : Bool) {r : ℕ} (h1 : 1 ≤ r)
    (h2 : r ≤ 2 * k + 4 ∨ (r = 2 * k + 5 ∧ b = true)) :
    gOk (k + 5) (2 * k + 10) (.edge (door k oy b r)) := by
  rcases h2 with h2 | ⟨rfl, rfl⟩
  · have hb := cell_bound k oy b h2
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hb' := cell_bound k oy b (r := r') (by omega)
    unfold door
    rcases step_succ_cell k oy b r' with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [ite_eq_left s1]; simp only [gOk, ite_true]; rw [s2] at hb ⊢; simp at hb ⊢; omega
    · rw [ite_eq_right (by rw [s1]; simp)]; simp only [gOk, Bool.false_eq_true, ite_false]
      rw [s2] at hb ⊢; simp at hb ⊢; omega
  · unfold door
    have r1 : roomOf k (2 * k + 5) = k := by simp [roomOf]; omega
    have hs : step k true (2 * k + 5) = (1, 0) := by simp [step, r1, dirU_k]
    rw [ite_eq_left hs, cell_last3]; simp only [gOk, ite_true]; omega

section Sound

variable {k : ℕ} {I : BkVPGInstance} (hI : WellFormed I)
  (Pt : Fin (pins k I).1 → List (ℕ × ℕ))
  (hP : ∀ g, IsGridPath (Pt g) ∧ bends (Pt g) ≤ k)
  (hadj : ∀ g g', g ≠ g' → ((Graph (pins k I)).Adj g g' ↔ ∃ p, p ∈ Pt g ∧ p ∈ Pt g'))

open Classical in
/- The transformed path of a local vertex of the pin of `x`. -/
private noncomputable def lpath (Pt : Fin (pins k I).1 → List (ℕ × ℕ)) (x : ℕ) (v : LV) :
    List (ℕ × ℕ) :=
  if h : x < I.1 ∧ LValid k v then tf (Pt ⟨vtx k x v, vtx_lt h.1 h.2⟩) else [(0, 0)]

include hP hadj in
/- The transformed paths of two different vertices meet exactly when the vertices are adjacent. -/
private theorem lpath_meet {x y : ℕ} (hx : x < I.1) (hy : y < I.1) {v v' : LV} (hv : LValid k v)
    (hv' : LValid k v') (hne : vtx k x v ≠ vtx k y v') :
    (∃ c ∈ lpath Pt x v, c ∈ lpath Pt y v') ↔
      (Graph (pins k I)).Adj ⟨vtx k x v, vtx_lt hx hv⟩ ⟨vtx k y v', vtx_lt hy hv'⟩ := by
  unfold lpath
  rw [dite_eq_left ⟨hx, hv⟩, dite_eq_left ⟨hy, hv'⟩, meet_tf (hP _).1.2.2 (hP _).1.2.2,
    hadj _ _ (fun e => hne (congrArg Fin.val e))]

private theorem lpath_tf {x : ℕ} (hx : x < I.1) {v : LV} (hv : LValid k v) :
    lpath Pt x v = tf (Pt ⟨vtx k x v, vtx_lt hx hv⟩) := by
  unfold lpath; rw [dite_eq_left ⟨hx, hv⟩]

include hP in
private theorem lpath_grid {x : ℕ} (hx : x < I.1) {v : LV} (hv : LValid k v) :
    IsGridPath (lpath Pt x v) ∧ bends (lpath Pt x v) ≤ k := by
  rw [lpath_tf Pt hx hv]
  exact ⟨isGridPath_tf (hP _).1, by rw [bends_tf]; exact (hP _).2⟩

private theorem vtx_ne {x y : ℕ} {v v' : LV} (hv : LValid k v) (hv' : LValid k v')
    (h : v ≠ v' ∨ x ≠ y) :
    vtx k x v ≠ vtx k y v' := by
  intro e
  obtain ⟨h1, h2⟩ := mul_add_uniq (lidx_lt hv) (lidx_lt hv') e
  rcases h with h | h
  · exact h (lidx_inj hv hv' h2)
  · exact h h1

include hI hP hadj in
/- Within a pin: the transformed paths of two different local vertices meet exactly when these are
adjacent. -/
private theorem lpath_meet_same {x : ℕ} (hx : x < I.1) (hxV : x ∈ pinVerts I) {v v' : LV}
    (hv : LValid k v) (hv' : LValid k v')
    (hne : v ≠ v') : (∃ c ∈ lpath Pt x v, c ∈ lpath Pt x v') ↔ LAdj k v v' := by
  rw [lpath_meet Pt hP hadj hx hx hv hv' (vtx_ne hv hv' (.inl hne)), adj_same hI hx hxV hv hv']

include hP hadj in
/- Between pins: transformed paths meet exactly for hosts of the pins of an edge. -/
private theorem lpath_meet_cross {x y : ℕ} (hx : x < I.1) (hy : y < I.1) (hxy : x ≠ y) {v v' : LV}
    (hv : LValid k v) (hv' : LValid k v') :
    (∃ c ∈ lpath Pt x v, c ∈ lpath Pt y v') ↔
      (∃ s, v = .host s) ∧ (∃ s', v' = .host s') ∧ ((x, y) ∈ I.2 ∨ (y, x) ∈ I.2) := by
  rw [lpath_meet Pt hP hadj hx hy hv hv' (vtx_ne hv hv' (.inr hxy)), adj_cross hx hy hxy hv hv']

include hI hP hadj in
/- The drawing of the walls of the pin of `x`. -/
private noncomputable def pinDrawing {x : ℕ} (hx : x < I.1) (hxV : x ∈ pinVerts I) :
    MeshDrawing (ℕ × ℕ) ((ℕ × ℕ) × Bool) where
  ok := gOk (k + 5) (2 * k + 10)
  wall w := lpath Pt x (.wall w)
  path w hw := (lpath_grid Pt hP hx (v := .wall w) hw).1
  okc z e h := by
    refine ⟨?_, h.1⟩
    obtain ⟨he, hz⟩ := h
    obtain ⟨⟨a, b⟩, d⟩ := e
    cases d <;> simp only [gEnds, Bool.false_eq_true, ite_false, ite_true] at he hz <;>
      rcases hz with rfl | rfl <;> simp only [gOk] <;> omega
  meet z e h := by
    have hc : LValid k (.wall (.conn z e)) := h
    obtain ⟨he, hz⟩ := h
    have hv : LValid k (.wall (.vert z)) := by
      simp only [LValid]
      obtain ⟨⟨a, b⟩, d⟩ := e
      cases d <;> simp only [gEnds, Bool.false_eq_true, ite_false, ite_true] at he hz <;>
        rcases hz with rfl | rfl <;> simp only [gOk] <;> omega
    have hE : LValid k (.wall (.edge e)) := he
    exact ⟨(lpath_meet_same hI Pt hP hadj hx hxV hc hv (by simp)).mpr (by simp [LAdj, MWall.Adj]),
      (lpath_meet_same hI Pt hP hadj hx hxV hc hE (by simp)).mpr (by simp [LAdj, MWall.Adj])⟩
  disj w w' hw hw' hne hadj' c hc hc' :=
    hadj' (by
      have := (lpath_meet_same hI Pt hP hadj hx hxV (v := .wall w) (v' := .wall w') hw hw'
        (by simpa using hne)).mp ⟨c, hc, hc'⟩
      simpa [LAdj] using this)

include hI hP hadj in
private theorem lpath_host_wall {x : ℕ} (hx : x < I.1) (hxV : x ∈ pinVerts I) {v : LV}
    (hv : LValid k v)
    (hvw : ∀ w, v ≠ .wall w)
    {w : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool)} (hw : gOk (k + 5) (2 * k + 10) w) {c : ℕ × ℕ}
    (hc : c ∈ lpath Pt x v) (hcw : c ∈ lpath Pt x (.wall w)) : LAdj k v (.wall w) :=
  (lpath_meet_same hI Pt hP hadj hx hxV hv (v' := .wall w) hw (hvw w)).mp ⟨c, hc, hcw⟩

include hI hP hadj in
/- The drawing of the pin of `x` satisfies the conditions of a pin. -/
private noncomputable def pinData {x : ℕ} (hx : x < I.1) (hxV : x ∈ pinVerts I) :
    PinData k (pinDrawing hI Pt hP hadj hx hxV) where
  hD := rfl
  par w hw c hc := by
    simp only [pinDrawing] at hc
    rw [lpath_tf Pt hx (v := .wall w) hw] at hc
    exact par_tf (hP _).1.2.2 hc
  apart w w' hw hw' hne hadj' c hc d hd := by
    simp only [pinDrawing] at hc hd
    rw [lpath_tf Pt hx (v := .wall w) hw] at hc
    rw [lpath_tf Pt hx (v := .wall w') hw'] at hd
    refine apart_tf (hP _).1.2.2 (hP _).1.2.2 (fun c' hc' hc'' => hadj' ?_) c hc d hd
    have hw1 : LValid k (.wall w) := hw
    have hw2 : LValid k (.wall w') := hw'
    have hm := (hadj _ _ (fun e => vtx_ne (x := x) (y := x) hw1 hw2 (.inl (by simpa using hne))
      (congrArg Fin.val e))).mpr ⟨c', hc', hc''⟩
    rw [adj_same hI hx hxV hw1 hw2] at hm
    simpa [LAdj] using hm
  wc w hw c hc := by
    simp only [pinDrawing] at hc
    rw [lpath_tf Pt hx (v := .wall w) hw] at hc
    have := coords_tf hc; omega
  u s := lpath Pt x (.host s)
  v s := lpath Pt x (.part s)
  gu s := (lpath_grid Pt hP hx (v := .host s) trivial).1
  gv s := (lpath_grid Pt hP hx (v := .part s) trivial).1
  bu s := (lpath_grid Pt hP hx (v := .host s) trivial).2
  bv s := (lpath_grid Pt hP hx (v := .part s) trivial).2
  wu s c hc w hw hcw := by
    have := lpath_host_wall hI Pt hP hadj hx hxV (v := .host s) trivial (fun _ => by simp) hw hc hcw
    cases w with
    | edge e =>
      obtain ⟨r, h1, h2, rfl⟩ := this
      exact ⟨r, h1, h2, rfl⟩
    | vert z => simp [LAdj] at this
    | conn z e => simp [LAdj] at this
  wv s c hc w hw hcw := by
    have := lpath_host_wall hI Pt hP hadj hx hxV (v := .part s) trivial (fun _ => by simp) hw hc hcw
    cases w with
    | edge e =>
      obtain ⟨r, h1, h2, rfl⟩ := this
      exact ⟨r, h1, h2, rfl⟩
    | vert z => simp [LAdj] at this
    | conn z e => simp [LAdj] at this
  cu s c hc := by
    rw [lpath_tf Pt hx (v := .host s) trivial] at hc; have := coords_tf hc; omega
  cv s c hc := by
    rw [lpath_tf Pt hx (v := .part s) trivial] at hc; have := coords_tf hc; omega
  tu1 s := (lpath_meet_same hI Pt hP hadj hx hxV (v := .host s)
    (v' := .wall (.edge (door k (oyOf k s) true 1))) trivial
    (door_valid k _ (oyOf_le k s) true le_rfl (.inl (by omega))) (by simp)).mpr
      ⟨1, le_rfl, by omega, rfl⟩
  tu2 s := (lpath_meet_same hI Pt hP hadj hx hxV (v := .host s)
    (v' := .wall (.edge (door k (oyOf k s) true (2 * k + 5)))) trivial
    (door_valid k _ (oyOf_le k s) true (by omega) (.inr ⟨rfl, rfl⟩)) (by simp)).mpr
      ⟨2 * k + 5, by omega, le_rfl, rfl⟩
  tv1 s := (lpath_meet_same hI Pt hP hadj hx hxV (v := .part s)
    (v' := .wall (.edge (door k (oyOf k s) false 1))) trivial
    (door_valid k _ (oyOf_le k s) false le_rfl (.inl (by omega))) (by simp)).mpr
      ⟨1, le_rfl, by omega, rfl⟩
  tv2 s := (lpath_meet_same hI Pt hP hadj hx hxV (v := .part s)
    (v' := .wall (.edge (door k (oyOf k s) false (2 * k + 4)))) trivial
    (door_valid k _ (oyOf_le k s) false (by omega) (.inl le_rfl)) (by simp)).mpr
      ⟨2 * k + 4, by omega, le_rfl, rfl⟩
  av s c hc r h1 h2 hcw := by
    have := lpath_host_wall hI Pt hP hadj hx hxV (v := .part s) trivial (fun _ => by simp)
      (door_valid k _ (oyOf_le k s) true h1 (by
        rcases Nat.lt_or_ge r (2 * k + 5) with h | h
        · exact .inl (by omega)
        · exact .inr ⟨by omega, rfl⟩)) hc hcw
    obtain ⟨r', -, -, he⟩ := this
    exact door_host_part k _ r r' he

private theorem isGridPath_infix {T P : List (ℕ × ℕ)} (h : T <:+: P) (hT : T ≠ [])
    (hP : IsGridPath P) :
    IsGridPath T := ⟨hT, hP.2.1.sublist h.sublist, hP.2.2.infix h⟩

private theorem adj_pinVerts {x y : Fin I.1} (h : (Graph I).Adj x y) : (x : ℕ) ∈ pinVerts I := by
  rw [Graph, graph_adj] at h
  rcases h.2 with h | h
  · exact mem_pinVerts.mpr ⟨_, h, .inl rfl⟩
  · exact mem_pinVerts.mpr ⟨_, h, .inr rfl⟩

/- **Soundness of the pinned graph.** If the pinned graph of a well-formed instance has a model with
at most `k` bends per path (`k ≥ 1`), the tips of the first hosts, and far points for the vertices
on no edge, form a model of the graph without bends. -/
theorem bk_to_b0 (hk : 1 ≤ k) (hI : WellFormed I) (h : IsBkVPG k (Graph (pins k I))) :
    IsBkVPG 0 (Graph I) := by
  classical
  obtain ⟨Pt, hP, hadj⟩ := h
  have tip : ∀ x : Fin I.1, (x : ℕ) ∈ pinVerts I → ∃ T : List (ℕ × ℕ),
      T <:+: lpath Pt x (.host false) ∧ T ≠ [] ∧
      bends T = 0 ∧ ∀ w : List (ℕ × ℕ), w.IsChain GridAdj →
        (∀ c ∈ w, ∀ wl, gOk (k + 5) (2 * k + 10) wl → c ∉ lpath Pt x (.wall wl)) →
        ∀ p ∈ w, p ∈ lpath Pt x (.host false) → (∃ q ∈ w, q ∈ lpath Pt x (.host true)) → p ∈ T :=
    fun x hxV => pin_sound hk (pinData hI Pt hP hadj x.2 hxV) false
  set B := 1 + ((List.range I.1).map fun y : ℕ => ((lpath Pt y (.host false)).map (·.1)).sum).sum
  have hB : ∀ y : Fin I.1, ∀ p ∈ lpath Pt y (.host false), p.1 < B := by
    intro y p hp
    have h1 := List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩ :
      p.1 ∈ (lpath Pt y (.host false)).map (·.1))
    have h2 := List.le_sum_of_mem (List.mem_map.mpr ⟨(y : ℕ), List.mem_range.mpr y.2, rfl⟩ :
      ((lpath Pt y (.host false)).map (·.1)).sum ∈
        (List.range I.1).map fun y : ℕ => ((lpath Pt y (.host false)).map (·.1)).sum)
    omega
  set Q : Fin I.1 → List (ℕ × ℕ) := fun x =>
    if hx : (x : ℕ) ∈ pinVerts I then Classical.choose (tip x hx) else [(B + x, 0)]
  have hQ1 : ∀ (x : Fin I.1) (hx : (x : ℕ) ∈ pinVerts I), Q x = Classical.choose (tip x hx) :=
    fun x hx => by simp only [Q, dite_eq_left hx]
  have hQ2 : ∀ x : Fin I.1, (x : ℕ) ∉ pinVerts I → Q x = [(B + x, 0)] := fun x hx => by
    simp only [Q, dite_eq_right hx]
  -- every point of `Q x` is on the host or far
  have far : ∀ x y : Fin I.1, x ≠ y → (y : ℕ) ∉ pinVerts I → ∀ p ∈ Q x, p ∉ Q y := by
    intro x y hxy hy p hpx hpy
    rw [hQ2 y hy, List.mem_singleton] at hpy
    subst hpy
    by_cases hx : (x : ℕ) ∈ pinVerts I
    · rw [hQ1 x hx] at hpx
      have := hB x _ ((Classical.choose_spec (tip x hx)).1.subset hpx)
      simp at this
    · rw [hQ2 x hx, List.mem_singleton, Prod.mk.injEq] at hpx
      exact hxy (Fin.ext (by omega))
  refine ⟨Q, fun x => ?_, fun x y hxy => ?_⟩
  · by_cases hx : (x : ℕ) ∈ pinVerts I
    · rw [hQ1 x hx]
      obtain ⟨h1, h2, h3, -⟩ := Classical.choose_spec (tip x hx)
      exact ⟨isGridPath_infix h1 h2 (lpath_grid Pt hP x.2 (v := .host false) trivial).1, by rw [h3]⟩
    · rw [hQ2 x hx]
      exact ⟨⟨by simp, by simp, by simp⟩, by simp [bends]⟩
  have hxy' : (x : ℕ) ≠ y := fun e => hxy (Fin.ext e)
  by_cases hx : (x : ℕ) ∈ pinVerts I
  · by_cases hy : (y : ℕ) ∈ pinVerts I
    · rw [hQ1 x hx, hQ1 y hy]
      obtain ⟨hT1, -, -, hT4⟩ := Classical.choose_spec (tip x hx)
      obtain ⟨hU1, -, -, hU4⟩ := Classical.choose_spec (tip y hy)
      rw [Graph, graph_adj]
      constructor
      · rintro ⟨-, he⟩
        obtain ⟨p, hp1, hp2⟩ := (lpath_meet_cross Pt hP hadj x.2 y.2 hxy' (v := .host false)
          (v' := .host false) trivial trivial).mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, he⟩
        have avoid : ∀ (a b : Fin I.1), (a : ℕ) ≠ b → ∀ c ∈ lpath Pt b (.host false), ∀ wl,
            gOk (k + 5) (2 * k + 10) wl → c ∉ lpath Pt a (.wall wl) := by
          intro a b hab c hc wl hwl hcw
          obtain ⟨⟨s, hs⟩, -⟩ := (lpath_meet_cross Pt hP hadj a.2 b.2 hab (v := .wall wl)
            (v' := .host false) hwl trivial).mp ⟨c, hcw, hc⟩
          cases hs
        refine ⟨p, hT4 _ (lpath_grid Pt hP y.2 (v := .host false) trivial).1.2.2
          (avoid x y hxy') p hp2 hp1 ?_, hU4 _
            (lpath_grid Pt hP x.2 (v := .host false) trivial).1.2.2
          (avoid y x hxy'.symm) p hp1 hp2 ?_⟩
        · obtain ⟨q, hq1, hq2⟩ := (lpath_meet_cross Pt hP hadj x.2 y.2 hxy' (v := .host true)
            (v' := .host false) trivial trivial).mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, he⟩
          exact ⟨q, hq2, hq1⟩
        · obtain ⟨q, hq1, hq2⟩ := (lpath_meet_cross Pt hP hadj y.2 x.2 hxy'.symm (v := .host true)
            (v' := .host false) trivial trivial).mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, he.symm⟩
          exact ⟨q, hq2, hq1⟩
      · rintro ⟨p, hp1, hp2⟩
        refine ⟨hxy, ?_⟩
        obtain ⟨-, -, he⟩ := (lpath_meet_cross Pt hP hadj x.2 y.2 hxy' (v := .host false)
          (v' := .host false) trivial trivial).mp ⟨p, hT1.subset hp1, hU1.subset hp2⟩
        exact he
    · refine ⟨fun h => absurd (adj_pinVerts h.symm) hy, fun ⟨p, h1, h2⟩ => ?_⟩
      exact absurd h2 (far x y hxy hy p h1)
  · refine ⟨fun h => absurd (adj_pinVerts h) hx, fun ⟨p, h1, h2⟩ => ?_⟩
    exact absurd h1 (far y x (Ne.symm hxy) hx p h2)

end Sound

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
