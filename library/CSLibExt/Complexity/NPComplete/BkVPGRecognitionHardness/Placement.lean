/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.PinModel
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Transform
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Placing pins

The drawing of a pin fits in a box, with the tips of its hosts leaving the box straight. Placing
each pin by a translation, transposed for vertical tips, in a frame where boxes are disjoint, tips
avoid the other boxes and tips meet exactly along edges, gives a model of the pinned graph.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

open MeshDrawing

/- Width and height of the box of a pin, and the heights of the tips of its two hosts. -/
def boxW (k : ℕ) : ℕ := 10 * k + 58
def boxH (k : ℕ) : ℕ := 20 * k + 110
private def tipH (k : ℕ) (s : Bool) : ℕ := 10 * (k + 2 + oyOf k s) + 8

private theorem wall_box {k : ℕ} {w : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool)}
    (hw : gOk (k + 5) (2 * k + 10) w)
    {p : ℕ × ℕ} (hp : p ∈ (wallSeg w).points) : p.1 ≤ boxW k ∧ p.2 ≤ boxH k := by
  rw [Seg.mem_points] at hp
  obtain ⟨px, py⟩ := p
  rcases w with ⟨i, j⟩ | ⟨⟨i, j⟩, _ | _⟩ | ⟨z, ⟨i, j⟩, _ | _⟩
  · simp only [gOk] at hw
    simp only [wallSeg, Seg.Mem, boxW, boxH, ite_true] at hp ⊢; omega
  · simp only [gOk, Bool.false_eq_true, ite_false] at hw
    simp only [wallSeg, Seg.Mem, boxW, boxH, ite_true] at hp ⊢; omega
  · simp only [gOk, ite_true] at hw
    simp only [wallSeg, Seg.Mem, xv, boxW, boxH, Bool.false_eq_true, ite_false] at hp ⊢
    split_ifs at hp <;> omega
  · simp only [gOk, gEnds, Bool.false_eq_true, ite_false] at hw
    obtain ⟨hw1, hz | hz⟩ := hw <;> subst hz <;>
      simp only [wallSeg, boxW, boxH, ite_true] at hp ⊢ <;> (try split_ifs at hp) <;>
      simp only [Seg.Mem, ite_true] at hp <;> omega
  · simp only [gOk, gEnds, ite_true] at hw
    obtain ⟨hw1, hz | hz⟩ := hw <;> subst hz <;>
      simp only [wallSeg, xv, boxW, boxH] at hp ⊢ <;> (split_ifs at hp) <;>
      simp only [Seg.Mem, Bool.false_eq_true, ite_false] at hp <;> omega

private theorem stair_box {k oy : ℕ} (hoy : oy ≤ k + 5) {b : Bool} {R L : ℕ} (hR : R ≤ 2 * k + 5)
    (hb : R ≤ 2 * k + 4 ∨ b = true) {p : ℕ × ℕ} (hp : p ∈ stairPath k oy b R L) :
    (p.1 ≤ boxW k ∧ p.2 ≤ boxH k) ∨
      (p.2 = 10 * (cell k oy b R).2 + 8 ∧ boxW k < p.1 ∧ p.1 ≤ 10 * (cell k oy b R).1 + 8 + L) := by
  have hy := stair_y k oy b L hR hb hp
  have cx : ∀ r, r ≤ R → (cell k oy b r).1 ≤ k + 5 := by
    intro r hr
    rcases Nat.lt_or_ge r (2 * k + 5) with h | h
    · have := cell_bound k oy b (r := r) (by omega); omega
    · have : r = 2 * k + 5 := by omega
      subst this
      rcases hb with hb | rfl
      · omega
      · rw [cell_last3]
  rcases (mem_stairPath k oy b R L p).mp hp with rfl | ⟨r, hr, h⟩ | h
  · left; have := cx 0 (by omega); simp [centerOf, boxW, boxH] at hy ⊢; omega
  · left
    have h1 := cx r (by omega)
    have h2 := cx (r + 1) (by omega)
    have hc := cell_succ k oy b r
    rw [step_sdir] at hc
    unfold blockSeg at h
    split_ifs at h hc with hd <;> simp only [Seg.Mem, centerOf, ite_true, Bool.false_eq_true,
      ite_false] at h <;> rw [hc] at h2 <;> simp at h2 <;> simp only [boxW, boxH] <;> omega
  · simp only [Seg.Mem, centerOf, ite_true] at h
    by_cases hx : p.1 ≤ boxW k
    · left; exact ⟨hx, by simp only [boxH]; omega⟩
    · right; exact ⟨h.1, by omega, h.2.2⟩

private theorem host_box (k L : ℕ) (s : Bool) {p : ℕ × ℕ} (hp : p ∈ localPath k L (.host s)) :
    (p.1 ≤ boxW k ∧ p.2 ≤ boxH k) ∨ (p.2 = tipH k s ∧ boxW k < p.1 ∧ p.1 ≤ boxW k + L) := by
  have := stair_box (oyOf_le k s) (b := true) (R := 2 * k + 5) (L := L) le_rfl (.inr rfl) hp
  rw [cell_last3] at this
  simp only [boxW, tipH] at this ⊢
  rcases this with h | h
  · exact .inl h
  · exact .inr ⟨h.1, h.2.1, by omega⟩

private theorem other_box (k L : ℕ) {v : LV} (hv : LValid k v) (hh : ∀ s, v ≠ .host s) {p : ℕ × ℕ}
    (hp : p ∈ localPath k L v) : p.1 ≤ boxW k ∧ p.2 ≤ boxH k := by
  cases v with
  | wall w => exact wall_box hv hp
  | host s => exact absurd rfl (hh s)
  | part s =>
    rcases stair_box (oyOf_le k s) (b := false) (R := 2 * k + 4) (L := 0) (by omega)
      (.inl le_rfl) hp
      with h | h
    · exact h
    · have := cell_bound k (oyOf k s) false (r := 2 * k + 4) le_rfl
      simp only [boxW] at h; omega

private theorem tip_mem (k L : ℕ) (s : Bool) {t : ℕ} (h1 : boxW k ≤ t) (h2 : t ≤ boxW k + L) :
    (t, tipH k s) ∈ localPath k L (.host s) := by
  change (t, tipH k s) ∈ stairPath k (oyOf k s) true (2 * k + 5) L
  rw [mem_stairPath, cell_last3]
  right; right
  simp only [Seg.Mem, centerOf, ite_true, tipH, boxW] at h1 h2 ⊢
  refine ⟨trivial, by omega, by omega⟩

/- Transposition of a path. -/
private def swapP (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := P.map Prod.swap

private theorem bends_swapP : ∀ (P : List (ℕ × ℕ)), P.IsChain GridAdj → bends (swapP P) = bends P
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | p :: q :: r :: ps, h => by
    obtain ⟨hpq, h'⟩ := List.isChain_cons_cons.mp h
    have hqr := (List.isChain_cons_cons.mp h').1
    have ih := bends_swapP (q :: r :: ps) h'
    simp only [swapP, List.map_cons] at ih ⊢
    rw [bends_cons_cons_cons, bends_cons_cons_cons, ih]
    congr 1
    simp only [Prod.snd_swap, GridAdj] at hpq hqr ⊢
    split_ifs <;> omega

private theorem isGridPath_swapP {P : List (ℕ × ℕ)} (h : IsGridPath P) : IsGridPath (swapP P) := by
  refine ⟨by simpa [swapP] using h.1, h.2.1.map Prod.swap_injective, ?_⟩
  simp only [swapP]
  rw [List.isChain_map]
  exact h.2.2.imp fun c d hcd
    => by simp only [GridAdj, Prod.fst_swap, Prod.snd_swap] at hcd ⊢; omega

private theorem meet_map_inj {f : ℕ × ℕ → ℕ × ℕ} (hf : Function.Injective f) {A B : List (ℕ × ℕ)} :
    (∃ p, p ∈ A.map f ∧ p ∈ B.map f) ↔ ∃ p, p ∈ A ∧ p ∈ B := by
  constructor
  · rintro ⟨p, h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
    obtain ⟨b, hb, he⟩ := List.mem_map.mp h2
    exact ⟨a, ha, hf he ▸ hb⟩
  · rintro ⟨p, h1, h2⟩
    exact ⟨f p, List.mem_map.mpr ⟨p, h1, rfl⟩, List.mem_map.mpr ⟨p, h2, rfl⟩⟩

/- Where a pin is placed: orientation of its tips (`vert`), the line of the first tip, and the
range of the tips. -/
structure Frame where
  vert : Bool
  c : ℕ
  lo : ℕ
  hi : ℕ

/- The local height of the tip of the first host. -/
def tip0 (k : ℕ) : ℕ := 10 * k + 28

private theorem tipH_false (k : ℕ) : tipH k false = tip0 k := by simp [tipH, tip0, oyOf]; omega
private theorem tipH_true (k : ℕ) : tipH k true = tip0 k + (10 * k + 50) := by
    simp [tipH, tip0, oyOf]; omega

/- The map from the local drawing of a pin to its place. -/
private def place (k : ℕ) (F : Frame) (p : ℕ × ℕ) : ℕ × ℕ :=
  if F.vert then (p.2 + (F.c - tip0 k), p.1 + (F.lo - (boxW k + 1)))
  else (p.1 + (F.lo - (boxW k + 1)), p.2 + (F.c - tip0 k))

private theorem place_inj (k : ℕ) (F : Frame) : Function.Injective (place k F) := by
  intro p q h
  unfold place at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> exact Prod.ext (by omega) (by omega)

/- The placed drawing of a local vertex. -/
private def placed (k : ℕ) (F : Frame) (v : LV) : List (ℕ × ℕ) :=
  (localPath k (F.hi + 1 - F.lo) v).map (place k F)

/- The box of a placed pin. -/
def InBox (k : ℕ) (F : Frame) (p : ℕ × ℕ) : Prop :=
  if F.vert then F.c - tip0 k ≤ p.1 ∧ p.1 ≤ F.c - tip0 k + boxH k ∧
    F.lo - (boxW k + 1) ≤ p.2 ∧ p.2 ≤ F.lo - 1
  else F.lo - (boxW k + 1) ≤ p.1 ∧ p.1 ≤ F.lo - 1 ∧
    F.c - tip0 k ≤ p.2 ∧ p.2 ≤ F.c - tip0 k + boxH k

/- The tip of host `s` of a placed pin. -/
def InTip (k : ℕ) (F : Frame) (s : Bool) (p : ℕ × ℕ) : Prop :=
  if F.vert then p.1 = F.c + (if s then 10 * k + 50 else 0) ∧ F.lo ≤ p.2 ∧ p.2 ≤ F.hi
  else p.2 = F.c + (if s then 10 * k + 50 else 0) ∧ F.lo ≤ p.1 ∧ p.1 ≤ F.hi

/- A frame fits when `place` cuts off neither of its offsets at `0`, that is `tip0 k ≤ c` and
`boxW k + 1 ≤ lo`, and `lo ≤ hi`. -/
def Fits (k : ℕ) (F : Frame) : Prop := tip0 k ≤ F.c ∧ boxW k + 1 ≤ F.lo ∧ F.lo ≤ F.hi

private theorem placed_grid (k : ℕ) (F : Frame) {v : LV} (hv : LValid k v) :
    IsGridPath (placed k F v) ∧ bends (placed k F v) ≤ k := by
  obtain ⟨h1, h2⟩ := localPath_grid k (F.hi + 1 - F.lo) hv
  unfold placed place
  by_cases hF : F.vert
  · simp only [hF, ite_true]
    have e : (localPath k (F.hi + 1 - F.lo) v).map
      (fun p => (p.2 + (F.c - tip0 k), p.1 + (F.lo - (boxW k + 1)))) =
        shiftP (F.c - tip0 k) (F.lo - (boxW k + 1)) (swapP (localPath k (F.hi + 1 - F.lo) v)) := by
      simp [shiftP, swapP, List.map_map, Function.comp_def]
    rw [e]
    exact ⟨isGridPath_shiftP _ _ (isGridPath_swapP h1), by
      rw [bends_shiftP, bends_swapP _ h1.2.2]; exact h2⟩
  · simp only [hF, Bool.false_eq_true, ite_false]
    exact ⟨isGridPath_shiftP _ _ h1, by
      change bends (shiftP _ _ _) ≤ k
      rw [bends_shiftP]; exact h2⟩

private theorem placed_box (k : ℕ) {F : Frame} (hF : Fits k F) {v : LV} (hv : LValid k v)
    (hh : ∀ s, v ≠ .host s) {p : ℕ × ℕ} (hp : p ∈ placed k F v) : InBox k F p := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have := other_box k _ hv hh hq
  obtain ⟨h1, h2, h3⟩ := hF
  unfold place InBox
  split_ifs <;> simp <;> omega

private theorem placed_host (k : ℕ) {F : Frame} (hF : Fits k F) (s : Bool) {p : ℕ × ℕ}
    (hp : p ∈ placed k F (.host s)) : InBox k F p ∨ InTip k F s p := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have := host_box k _ s hq
  have t0 := tipH_false k
  have t1 := tipH_true k
  obtain ⟨h1, h2, h3⟩ := hF
  unfold place InBox InTip
  cases s <;> split_ifs <;> simp_all <;> omega

private theorem tip_placed (k : ℕ) {F : Frame} (hF : Fits k F) (s : Bool) {p : ℕ × ℕ}
    (hp : InTip k F s p) : p ∈ placed k F (.host s) := by
  have t0 := tipH_false k
  have t1 := tipH_true k
  obtain ⟨h1, h2, h3⟩ := hF
  unfold InTip at hp
  unfold placed
  rw [List.mem_map]
  by_cases hv : F.vert
  · simp only [hv, ite_true] at hp
    refine ⟨(p.2 - (F.lo - (boxW k + 1)), tipH k s), tip_mem k _ s (by omega) (by omega), ?_⟩
    unfold place; rw [ite_eq_left hv]
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at hp <;>
      ext <;> simp <;> omega
  · simp only [hv, Bool.false_eq_true, ite_false] at hp
    refine ⟨(p.1 - (F.lo - (boxW k + 1)), tipH k s), tip_mem k _ s (by omega) (by omega), ?_⟩
    unfold place; rw [ite_eq_right hv]
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at hp <;>
      ext <;> simp <;> omega

private theorem div_of_eq {P x a : ℕ} (ha : a < P) : (x * P + a) / P = x := by
  have hP : 0 < P := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt ha, zero_add]

private theorem adj_pins_verts {k : ℕ} {I : BkVPGInstance} {g g' : Fin (pins k I).1}
    (h : (Graph (pins k I)).Adj g g') : (g : ℕ) / pinSize k ∈ pinVerts I := by
  rw [Graph, graph_adj] at h
  rcases h.2 with h | h <;> rcases mem_pins.mp h with ⟨x, hx, a, b, hab, h1, h2⟩ |
    ⟨e, he, s, s', h1, h2⟩
  · rw [h1, div_of_eq (by have := mem_localEdges.mp hab; omega)]; exact hx
  · rw [h1, div_of_eq (hostIdx_lt k s)]; exact mem_pinVerts.mpr ⟨e, he, .inl rfl⟩
  · rw [h2, div_of_eq (mem_localEdges.mp hab).2.1]; exact hx
  · rw [h2, div_of_eq (hostIdx_lt k s')]; exact mem_pinVerts.mpr ⟨e, he, .inr rfl⟩

/- **Placing pins.** For a well-formed instance, pins placed in fitting frames with disjoint boxes,
tips avoiding other boxes, and tips meeting exactly for edges, give a model of the pinned graph. -/
theorem placement {k : ℕ} {I : BkVPGInstance} (hI : WellFormed I) (Fr : ℕ → Frame)
    (C1 : ∀ x ∈ pinVerts I, Fits k (Fr x))
    (C2 : ∀ x ∈ pinVerts I, ∀ y ∈ pinVerts I, x ≠ y → ∀ p, InBox k (Fr x) p → ¬ InBox k (Fr y) p)
    (C3 : ∀ x ∈ pinVerts I, ∀ y ∈ pinVerts I, x ≠ y → ∀ s p, InTip k (Fr x) s p →
      ¬ InBox k (Fr y) p)
    (C4 : ∀ x ∈ pinVerts I, ∀ y ∈ pinVerts I, x ≠ y → ∀ s s',
      ((∃ p, InTip k (Fr x) s p ∧ InTip k (Fr y) s' p) ↔ ((x, y) ∈ I.2 ∨ (y, x) ∈ I.2))) :
    IsBkVPG k (Graph (pins k I)) := by
  classical
  set P := pinSize k
  have hP : 0 < P := pinSize_pos k
  set far : ℕ := 1 + ((pinVerts I).map fun x => ((List.range P).map fun a =>
    ((placed k (Fr x) (lv k a)).map (·.1)).sum).sum).sum
  have hfar : ∀ x ∈ pinVerts I, ∀ a < P, ∀ p ∈ placed k (Fr x) (lv k a), p.1 < far := by
    intro x hx a ha p hp
    have h1 := List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩ : p.1 ∈
      (placed k (Fr x) (lv k a)).map (·.1))
    have h2 := List.le_sum_of_mem (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩ :
      ((placed k (Fr x) (lv k a)).map (·.1)).sum ∈ (List.range P).map fun a =>
        ((placed k (Fr x) (lv k a)).map (·.1)).sum)
    have h3 := List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩ :
      ((List.range P).map fun a => ((placed k (Fr x) (lv k a)).map (·.1)).sum).sum ∈
        (pinVerts I).map fun x => ((List.range P).map fun a =>
          ((placed k (Fr x) (lv k a)).map (·.1)).sum).sum)
    omega
  set path : Fin (pins k I).1 → List (ℕ × ℕ) := fun g =>
    if (g : ℕ) / P ∈ pinVerts I then placed k (Fr ((g : ℕ) / P)) (lv k ((g : ℕ) % P))
    else [(far + g, 0)]
  have hmod : ∀ g : Fin (pins k I).1, (g : ℕ) % P < P := fun g => Nat.mod_lt _ hP
  have hdec : ∀ g : Fin (pins k I).1, (g : ℕ) = (g : ℕ) / P * P + (g : ℕ) % P := fun g => by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  refine ⟨path, fun g => ?_, fun g g' hgg => ?_⟩
  · by_cases hx : (g : ℕ) / P ∈ pinVerts I
    · simp only [path, hx, ite_true]
      exact placed_grid k _ (lv_valid (hmod g))
    · simp only [path, hx, ite_false]
      exact ⟨⟨by simp, by simp, by simp⟩, by simp [bends]⟩
  -- adjacency
  obtain ⟨x, hxe⟩ : ∃ x, (g : ℕ) / P = x := ⟨_, rfl⟩
  obtain ⟨x', hxe'⟩ : ∃ x', (g' : ℕ) / P = x' := ⟨_, rfl⟩
  obtain ⟨a, hae⟩ : ∃ a, (g : ℕ) % P = a := ⟨_, rfl⟩
  obtain ⟨a', hae'⟩ : ∃ a', (g' : ℕ) % P = a' := ⟨_, rfl⟩
  have ha : a < P := hae ▸ hmod g
  have ha' : a' < P := hae' ▸ hmod g'
  have hg : (g : ℕ) = x * P + a := by rw [hdec g, hxe, hae]
  have hg' : (g' : ℕ) = x' * P + a' := by rw [hdec g', hxe', hae']
  have pg : path g = if x ∈ pinVerts I then placed k (Fr x) (lv k a) else [(far + g, 0)] := by
    simp only [path, hxe, hae]
  have pg' : path g' = if x' ∈ pinVerts I then placed k (Fr x') (lv k a') else [(far + g', 0)] := by
    simp only [path, hxe', hae']
  have hvg : (g : ℕ) = vtx k x (lv k a) := by rw [vtx, lidx_lv ha]; exact hg
  have hvg' : (g' : ℕ) = vtx k x' (lv k a') := by rw [vtx, lidx_lv ha']; exact hg'
  rw [pg, pg']
  by_cases hx : x ∈ pinVerts I
  · by_cases hx' : x' ∈ pinVerts I
    · rw [ite_eq_left hx, ite_eq_left hx']
      have hxI : x < I.1 := by
        obtain ⟨e, he, h | h⟩ := mem_pinVerts.mp hx <;> rw [← h]
        exacts [(hI.2 e he).1, (hI.2 e he).2.1]
      have hxI' : x' < I.1 := by
        obtain ⟨e, he, h | h⟩ := mem_pinVerts.mp hx' <;> rw [← h]
        exacts [(hI.2 e he).1, (hI.2 e he).2.1]
      have eg : g = ⟨vtx k x (lv k a), vtx_lt hxI (lv_valid ha)⟩ := Fin.ext hvg
      have eg' : g' = ⟨vtx k x' (lv k a'), vtx_lt hxI' (lv_valid ha')⟩ := Fin.ext hvg'
      by_cases hxx : x = x'
      · -- the same pin
        subst hxx
        have haa : a ≠ a' := by
          intro e; apply hgg; apply Fin.ext; rw [hg, hg', e]
        have hlv : lv k a ≠ lv k a' := fun e => haa (by rw [← lidx_lv ha, ← lidx_lv ha', e])
        have hA := adj_same (k := k) hI hxI hx (lv_valid ha) (lv_valid ha')
        rw [← eg, ← eg'] at hA
        rw [hA]
        unfold placed
        rw [meet_map_inj (place_inj k _)]
        exact (local_meet k _ (lv_valid ha) (lv_valid ha') hlv).symm
      · -- two different pins
        have hA := adj_cross (k := k) hxI hxI' hxx (lv_valid ha) (lv_valid ha')
        rw [← eg, ← eg'] at hA
        rw [hA]
        have hostOf : ∀ (z : ℕ) (b : ℕ), z ∈ pinVerts I → b < P →
            ∀ q ∈ placed k (Fr z) (lv k b), InBox k (Fr z) q ∨
              ∃ s, lv k b = .host s ∧ InTip k (Fr z) s q := by
          intro z b hz hb q hq
          by_cases hh : ∃ s, lv k b = .host s
          · obtain ⟨s, hs⟩ := hh
            rw [hs] at hq
            rcases placed_host k (C1 z hz) s hq with h | h
            · exact .inl h
            · exact .inr ⟨s, hs, h⟩
          · push Not at hh
            exact .inl (placed_box k (C1 z hz) (lv_valid hb) hh hq)
        constructor
        · rintro ⟨⟨s, hs⟩, ⟨s', hs'⟩, he⟩
          obtain ⟨q, h1, h2⟩ := (C4 x hx x' hx' hxx s s').mpr he
          exact ⟨q, by rw [hs]; exact tip_placed k (C1 x hx) s h1,
            by rw [hs']; exact tip_placed k (C1 x' hx') s' h2⟩
        · rintro ⟨q, hq1, hq2⟩
          rcases hostOf x a hx ha q hq1 with h1 | ⟨s, hs, h1⟩ <;>
          rcases hostOf x' a' hx' ha' q hq2 with h2 | ⟨s', hs', h2⟩
          · exact absurd h2 (C2 x hx x' hx' hxx q h1)
          · exact absurd h1 (C3 x' hx' x hx (Ne.symm hxx) s' q h2)
          · exact absurd h2 (C3 x hx x' hx' hxx s q h1)
          · exact ⟨⟨s, hs⟩, ⟨s', hs'⟩, (C4 x hx x' hx' hxx s s').mp ⟨q, h1, h2⟩⟩
    · -- the second vertex is isolated
      rw [ite_eq_left hx, ite_eq_right hx']
      refine ⟨fun h => absurd (hxe' ▸ adj_pins_verts h.symm) hx', fun ⟨q, h1, h2⟩ => ?_⟩
      rw [List.mem_singleton] at h2
      subst h2
      have := hfar x hx a ha _ h1
      simp at this
  · rw [ite_eq_right hx]
    refine ⟨fun h => absurd (hxe ▸ adj_pins_verts h) hx, fun ⟨q, h1, h2⟩ => ?_⟩
    rw [List.mem_singleton] at h1
    subst h1
    by_cases hx' : x' ∈ pinVerts I
    · rw [ite_eq_left hx'] at h2
      have := hfar x' hx' a' ha' _ h2
      simp at this
    · rw [ite_eq_right hx', List.mem_singleton, Prod.mk.injEq] at h2
      exact (hgg (Fin.ext (by omega))).elim

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
