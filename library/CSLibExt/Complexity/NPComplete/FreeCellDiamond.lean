/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellSettle

/-!
# The diamond for erasing FreeCell reservations

A reservation takes the largest eligible tip in its lane on erasure. If two distinct ceilings
require the only copy of the same tip, the next lower eligible tip is linked to it before either
erasure. This supplies the joint gap needed for both insertion orders.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open Multiset

variable {i : FreeCellInstance} {P Q U V X Y : Profile} {l m : Bool} {u v b d : ℕ}

private def Top (P : Profile) (l : Bool) (b u : ℕ) : Prop :=
  (l, u) ∈ P.tips ∧ u ≤ b ∧ ∀ v, (l, v) ∈ P.tips → v ≤ b → v ≤ u

private theorem Top.congr (h : Top P l b u) (ht : P.tips = Q.tips) : Top Q l b u := by
  unfold Top at h ⊢; rwa [← ht]

private theorem Top.unique (h : Top P l b u) (g : Top P l b v) : u = v :=
  le_antisymm (g.2.2 _ h.1 h.2.1) (h.2.2 _ g.1 g.2.1)

private theorem max_old (h : P.settled) (hv : (l, v) ∈ P.tips) (hb : v ≤ b) :
    v ≤ drawStart P.stock l b := by
  obtain ⟨a, ha, he⟩ := mem_map.1 hv
  obtain ⟨hl, hu⟩ := Prod.mk.inj he
  change a.l = l at hl
  change a.u = v at hu
  by_contra! hlt
  have hm := h a ha (v - 1) (by omega)
  rw [hl] at hm
  exact hm (draw_mem (b := b) (by omega) (by omega))

private theorem top_draw (h : P.settled) (l : Bool) (b : ℕ) :
    Top (P.activate l b) l b (drawStart P.stock l b) := by
  refine ⟨by rw [tips_activate]; exact mem_cons_self .., drawStart_le .., ?_⟩
  intro v hv hb
  rw [tips_activate, mem_cons] at hv
  rcases hv with he | he
  · exact (Prod.mk.inj he).2.le
  · exact max_old h he hb

private theorem cancel_data (hp : P.settled) (hq : Q.settled)
    (h : Same i (P.activate l b) (Q.activate l b)) : P.stock = Q.stock ∧ P.tips = Q.tips := by
  have he := ((top_draw hp l b).congr h.2.1).unique (top_draw hq l b)
  have hs : activate P.stock l b = activate Q.stock l b := h.1
  have ht := h.2.1
  rw [tips_activate, tips_activate, he, cons_inj_right] at ht
  refine ⟨?_, ht⟩
  calc
    P.stock = activate P.stock l b + band l (drawStart P.stock l b) b :=
      (Multiset.sub_add_cancel (band_drawStart_le ..)).symm
    _ = activate Q.stock l b + band l (drawStart Q.stock l b) b := by rw [he, hs]
    _ = Q.stock := Multiset.sub_add_cancel (band_drawStart_le ..)

private abbrev Tag := List Card × Bool × ℕ × (Point → Prop)

private def tag (i : FreeCellInstance) (P : Profile) (a : GSlot) : Tag :=
  (a.base, a.l, a.b, Link i P a.tip)

-- On a surviving tip extend the old component to its new component. The choice of surviving
-- tip does not matter by link_forget.
private def squash (i : FreeCellInstance) (P : Profile) (t : Tag) : Tag :=
  (t.1, t.2.1, t.2.2.1, fun z => ∃ y ∈ P.tips, t.2.2.2 y ∧ Link i P y z)

private theorem squash_map (hp : P.Good i) (hx : (P.activate l b).Good i)
    {T : Multiset GSlot} (ht : T.map GSlot.tip = P.tips) :
    (T.map (tag i (P.activate l b))).map (squash i P) = T.map (tag i P) := by
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro a ha
  have hm : a.tip ∈ P.tips := ht ▸ Multiset.mem_map.2 ⟨a, ha, rfl⟩
  simp only [Function.comp_apply, tag, squash, Prod.mk.injEq, true_and]
  funext z
  apply propext
  constructor
  · rintro ⟨y, hy, h₁, h₂⟩
    exact (link_forget hp hx hm hy h₁).trans h₂
  · exact fun h => ⟨a.tip, hm, .refl, h⟩

private theorem cancel_same (hp : P.Good i) (hx : (P.activate l b).Good i)
    (hq : Q.settled) (h : Same i (P.activate l b) (Q.activate l b)) : Same i P Q := by
  obtain ⟨hs, ht⟩ := cancel_data hp.2.1 hq h
  refine ⟨hs, ht, ?_⟩
  have hl := h.2.2
  unfold labels at hl
  rw [← h.link_eq] at hl
  change (GSlot.free l b (drawStart P.stock l b) ::ₘ P.cols).map (tag i (P.activate l b)) =
    (GSlot.free l b (drawStart Q.stock l b) ::ₘ Q.cols).map (tag i (P.activate l b)) at hl
  rw [← hs, map_cons, map_cons, cons_inj_right] at hl
  have low := congrArg (Multiset.map (squash i P)) hl
  rw [squash_map hp hx (T := P.cols) rfl, squash_map hp hx (T := Q.cols) ht.symm] at low
  unfold labels
  rw [← link_eq_of (i := i) hs ht]
  exact low

private theorem exists_top (hm : (l, u) ∈ P.tips) (hb : u ≤ b) : ∃ v, Top P l b v := by
  classical
  have ex : ∃ t, ∃ z, (l, z) ∈ P.tips ∧ z ≤ b ∧ b - z = t := ⟨b - u, u, hm, hb, rfl⟩
  obtain ⟨v, hv, hle, he⟩ := Nat.find_spec ex
  refine ⟨v, hv, hle, ?_⟩
  intro z hz h
  have := Nat.find_min' ex ⟨z, hz, h, rfl⟩
  omega

-- Once the slot owns the maximal eligible tip, its erasure is a literal inverse activation.
private theorem refund {T : Multiset GSlot} (hp : P.Good i) (he : 0 < P.spare i)
    (hc : P.cols = GSlot.free l b u ::ₘ T) (ht : Top P l b u) :
    ∃ V : Profile, V.Good i ∧ V.activate l b = P := by
  let V : Profile := ⟨T, P.stock + band l u b⟩
  have hm : GSlot.free l b u ∈ P.cols := by rw [hc]; exact mem_cons_self ..
  have hr : 1 ≤ u ∧ u ≤ b ∧ b ≤ i.1 + 1 := hp.1.2.1 _ hm
  have hstart : drawStart V.stock l b = u := by
    apply le_antisymm
    · exact draw_le_of_mem fun z hz hz' => mem_add.2 (.inr (mem_band.2 ⟨rfl, hz, hz'⟩))
    · by_contra! hlt
      have hx : (l, u - 1) ∈ V.stock := draw_mem (b := b) (by omega) (by omega)
      rcases mem_add.1 hx with h | h
      · exact hp.2.1 _ hm (u - 1) (show u = u - 1 + 1 by omega) h
      · have := (mem_band.1 h).2.1
        omega
  have hres : activate V.stock l b = P.stock := by
    rw [activate, hstart]
    exact add_tsub_cancel_right _ _
  have back : V.activate l b = P :=
    Profile.ext (by rw [Profile.activate]; simpa [hstart] using hc.symm) hres
  have hs : V.spare i = P.spare i + 1 := by
    have hv : (V.activate l b).Good i := by rwa [back]
    simpa only [back] using spare_activate hv
  refine ⟨V, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, back⟩
  · have h := hp.1.1
    rw [hc, card_cons] at h
    exact le_trans (Nat.le_succ _) h
  · intro a ha
    exact hp.1.2.1 a (by rw [hc]; exact mem_cons_of_mem ha)
  · rintro ⟨m, r⟩ hz
    rcases mem_add.1 hz with hz | hz
    · exact hp.1.2.2.1 _ hz
    · obtain ⟨-, lo, hi⟩ := mem_band.1 hz
      exact ⟨hr.1.trans lo, by simp; omega⟩
  · rw [← inventory_activate V l b, back]
    exact hp.1.2.2.2
  · intro a ha x hx hz
    have ha' : a ∈ P.cols := by rw [hc]; exact mem_cons_of_mem ha
    rcases mem_add.1 hz with hz | hz
    · exact hp.2.1 _ ha' _ hx hz
    · obtain ⟨hl, lo, hi⟩ := mem_band.1 hz
      have htip : (l, a.u) ∈ P.tips := by rw [← hl]; exact GSlot.tip_mem ha'
      have := ht.2.2 _ htip (by omega)
      omega
  · apply valid_of_activate (l := l) (b := b) (by omega)
    rw [hs, hres, Nat.add_sub_cancel]
    exact hp.2.2

-- Find the other free occurrence in the first parent; only its tip component is specified.
private theorem competitor (hne : (l, b) ≠ (m, d))
    (h : Same i (P.activate l b) (Q.activate m d)) :
    ∃ u, GSlot.free m d u ∈ P.cols ∧
      Link i (P.activate l b) (m, u) (m, drawStart Q.stock m d) := by
  have he := h.2.2
  unfold labels at he
  rw [← h.link_eq] at he
  let f := tag i (P.activate l b)
  let a := GSlot.free m d (drawStart Q.stock m d)
  change (P.activate l b).cols.map f = (Q.activate m d).cols.map f at he
  have hm : f a ∈ (P.activate l b).cols.map f := by
    rw [he]
    exact mem_map.2 ⟨a, mem_cons_self .., rfl⟩
  obtain ⟨⟨base, k, c, u⟩, hu, eq⟩ := mem_map.1 hm
  simp only [f, a, tag, GSlot.free, GSlot.tip, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, eq⟩ := eq
  refine ⟨u, ?_, ?_⟩
  · rcases mem_cons.1 hu with hu | hu
    · have := congrArg (fun z : GSlot => (z.l, z.b)) hu
      exact absurd this.symm hne
    · exact hu
  · rw [eq]; exact .refl

private theorem adjust {w : ℕ} (hp : P.Good i) (hx : (P.activate l b).Good i)
    (hw : GSlot.free m d w ∈ P.cols) (ht : Top P m d u)
    (hl : Link i (P.activate l b) (m, w) (m, u)) :
    ∃ R : Profile, R.Good i ∧ Same i P R ∧ (R.activate l b).Good i ∧
      Same i (P.activate l b) (R.activate l b) ∧ GSlot.free m d u ∈ R.cols := by
  have hle := ht.2.2 w (GSlot.tip_mem hw) (hp.1.2.1 _ hw).2.1
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨P, hp, .refl, hx, .refl, hw⟩
  obtain ⟨T, hT⟩ := exists_cons_of_mem hw
  obtain ⟨a, ha, he⟩ := mem_map.1 ht.1
  obtain ⟨ha₁, ha₂⟩ := Prod.mk.inj he
  have hne : a ≠ GSlot.free m d w := by
    rintro rfl
    change w = u at ha₂
    omega
  rw [hT, mem_cons] at ha
  obtain ⟨S, hS⟩ := exists_cons_of_mem (ha.resolve_left hne)
  rw [hS] at hT
  let R : Profile := ⟨GSlot.free m d u ::ₘ a.atTip w ::ₘ S, P.stock⟩
  have hR : R.cols = (GSlot.free m d w).atTip a.u ::ₘ a.atTip w ::ₘ S := by rw [ha₂]; rfl
  have low := link_forget hp hx (GSlot.tip_mem hw) ht.1 hl
  rw [← he] at low hl
  have hw' : (GSlot.free m d w).u ≤ a.u := by rw [ha₂]; exact hle
  have hd : a.u ≤ (GSlot.free m d w).b := by rw [ha₂]; exact ht.2.1
  obtain ⟨hr, er⟩ := swap_pair hp hT hR rfl low hw' hd
  let z := GSlot.free l b (drawStart P.stock l b)
  have hx' : (P.activate l b).cols = GSlot.free m d w ::ₘ a ::ₘ z ::ₘ S := by
    simp only [Profile.activate, hT, z, Multiset.cons_swap]
  have hy' : (R.activate l b).cols = (GSlot.free m d w).atTip a.u ::ₘ a.atTip w ::ₘ z ::ₘ S := by
    change z ::ₘ R.cols = _
    simp only [hR, Multiset.cons_swap]
  obtain ⟨hy, ey⟩ := swap_pair hx hx' hy' rfl hl hw' hd
  exact ⟨R, hr, er, hy, ey, mem_cons_self ..⟩

-- Put the second erasure in its refund position in both the first parent and its extension.
private theorem prepare (hp : P.Good i) (hx : (P.activate l b).Good i) (hq : Q.Good i)
    (hne : (l, b) ≠ (m, d)) (h : Same i (P.activate l b) (Q.activate m d)) :
    ∃ V : Profile, V.Good i ∧ (V.activate m d).Good i ∧ Same i P (V.activate m d) ∧
      ((V.activate m d).activate l b).Good i ∧
      Same i ((V.activate m d).activate l b) (Q.activate m d) ∧
      Link i ((V.activate m d).activate l b) (m, drawStart V.stock m d)
        (m, drawStart Q.stock m d) := by
  obtain ⟨w, hw, hl⟩ := competitor hne h
  have hwm : (m, w) ∈ P.tips := GSlot.tip_mem hw
  obtain ⟨u, ht⟩ := exists_top hwm (show w ≤ d from (hp.1.2.1 _ hw).2.1)
  have t := (top_draw hq.2.1 m d).congr h.2.1.symm
  have ho : ∀ x, x ∈ P.tips → x ∈ (P.activate l b).tips := by
    rw [tips_activate]
    exact fun _ hm => mem_cons_of_mem hm
  have hw' := ht.2.2 w hwm (hp.1.2.1 _ hw).2.1
  have hu := t.2.2 u (ho _ ht.1) ht.2.1
  have hwu := hl.restrict le_rfl hu hw' (ho _ hwm) (ho _ ht.1)
  have hut := hl.restrict hw' le_rfl hu (ho _ ht.1) t.1
  obtain ⟨R, hr, er, hrx, hrh, hm⟩ := adjust hp hx hw ht hwu
  obtain ⟨T, hc⟩ := exists_cons_of_mem hm
  have hsp : 0 < R.spare i := by rw [spare_activate hrx]; omega
  obtain ⟨V, hv, back⟩ := refund hr hsp hc (ht.congr er.2.1)
  have he := top_draw hv.2.1 m d
  rw [back] at he
  have eq := he.unique (ht.congr er.2.1)
  refine ⟨V, hv, ?_⟩
  rw [back, eq]
  exact ⟨hr, er, hrx, hrh.symm.trans h, by rwa [← hrh.link_eq]⟩

private theorem tips_comm (V : Profile) (m : Bool) (d : ℕ) (l : Bool) (b : ℕ) :
    ((V.activate m d).activate l b).tips = ((V.activate l b).activate m d).tips := by
  have hc := congrArg (fun s : Stock => s + V.tips) (drawTips_comm V.stock m d l b)
  simp only [insert_eq_cons, Multiset.cons_add, Multiset.singleton_add] at hc
  simp only [tips_activate]
  exact (cons_swap ..).trans (hc.trans (cons_swap ..))

private theorem second_equal {K : Stock} (h : drawStart K m d = drawStart K m b) :
    drawStart (activate K m d) m b = drawStart (activate K m b) m d := by
  have hh := drawTips_comm K m d m b
  rw [insert_eq_cons, insert_eq_cons, h, cons_inj_right, singleton_inj] at hh
  exact (Prod.mk.inj hh).2

private theorem different_first {K : Stock}
    (hne : (m, drawStart K m d) ≠ (l, drawStart K l b)) :
    drawStart (activate K m d) l b = drawStart K l b ∧
      drawStart (activate K l b) m d = drawStart K m d := by
  have hh := drawTips_comm K m d l b
  rw [insert_eq_cons, insert_eq_cons] at hh
  have hm : (m, drawStart K m d) ∈
      (l, drawStart K l b) ::ₘ ({(m, drawStart (activate K l b) m d)} : Stock) := by
    rw [← hh]; exact mem_cons_self ..
  have ht := (Prod.mk.inj (mem_singleton.1 ((mem_cons.1 hm).resolve_left hne))).2.symm
  rw [ht, ← singleton_add, ← singleton_add, add_comm, Multiset.add_left_inj,
    singleton_inj] at hh
  exact ⟨(Prod.mk.inj hh).2, ht⟩

private theorem flip_order (h : ((V.activate m d).activate l b).Good i)
    (hl : Link i ((V.activate m d).activate l b) (m, drawStart V.stock m d)
      (m, drawStart (activate V.stock l b) m d)) :
    ((V.activate l b).activate m d).Good i ∧
      Same i ((V.activate m d).activate l b) ((V.activate l b).activate m d) := by
  have hk : ((V.activate m d).activate l b).stock = ((V.activate l b).activate m d).stock :=
    activate_comm V.stock m d l b
  by_cases eq : (m, drawStart V.stock m d) = (l, drawStart V.stock l b)
  · obtain ⟨rfl, hfirst⟩ := Prod.mk.inj eq
    have hs := second_equal hfirst
    let a := GSlot.free m d (drawStart V.stock m d)
    let f := GSlot.free m b (drawStart (activate V.stock m d) m b)
    have hc : ((V.activate m d).activate m b).cols = a ::ₘ f ::ₘ V.cols := cons_swap ..
    have hd : ((V.activate m b).activate m d).cols = a.atTip f.u ::ₘ f.atTip a.u ::ₘ V.cols := by
      simp only [a, f, GSlot.atTip, GSlot.free, Profile.activate, hfirst, hs]
    rw [← hs] at hl
    have hu : a.u ≤ f.u := hfirst.le.trans (draw_anti (activate_le ..))
    have hb : f.u ≤ a.b := hs.le.trans (drawStart_le ..)
    exact swap_pair h hc hd hk hl hu hb
  · obtain ⟨hx, hy⟩ := different_first eq
    have he : (V.activate m d).activate l b = (V.activate l b).activate m d := by
      refine Profile.ext ?_ hk
      simp only [Profile.activate, hx, hy]
      exact cons_swap ..
    rw [← he]
    exact ⟨h, .refl⟩

-- In the competing case there is no surviving tip between the two drawn tips, hence the
-- existing link is itself a certificate of the joint gap.
private theorem fork_gap (hv : V.Good i) (hd : (V.activate l d).Good i)
    (hx : ((V.activate l d).activate l b).Good i)
    (hs : drawStart V.stock l b = drawStart V.stock l d)
    (hl : Link i ((V.activate l d).activate l b) (l, drawStart V.stock l d)
      (l, drawStart (activate V.stock l b) l d)) :
    JointGap (gc i) (V.spare i) V.stock l (min b d) (max b d) := by
  have sp : V.spare i - 2 = ((V.activate l d).activate l b).spare i := by
    rw [spare_activate hd, spare_activate hx]; omega
  have hle := draw_anti (l := l) (b := d) (activate_le V.stock l b)
  have hu := drawStart_le (activate V.stock l b) l d
  have he := second_equal hs.symm
  have hg : Gap (gc i) (V.spare i - 2) (activate (activate V.stock l d) l b) l
      (drawStart V.stock l d) (drawStart (activate V.stock l b) l d) := by
    rcases hle.eq_or_lt with eq | hlt
    · rw [eq]; exact .same
    rw [sp]
    apply hl.gap le_rfl le_rfl hlt
    intro z hz lo hi
    rw [tips_activate, tips_activate, mem_cons, mem_cons] at hz
    rcases hz with hz | hz | hz
    · have hzu : z = drawStart (activate V.stock l d) l b := (Prod.mk.inj hz).2
      exact ne_of_lt hi (hzu.trans he)
    · exact ne_of_lt lo (Prod.mk.inj hz).2.symm
    · exact (not_lt_of_ge (max_old hv.2.1 hz (hi.le.trans hu))) lo
  rcases le_total b d with h | h
  · rw [min_eq_left h, max_eq_right h, JointGap, hs, he]
    exact hg
  · rw [min_eq_right h, max_eq_left h, JointGap, activate_comm]
    exact hg

private theorem admit_transport (h : Same i P Q)
    (ha : Admit (gc i) (P.spare i) P.stock l b) : Admit (gc i) (Q.spare i) Q.stock l b := by
  rw [Profile.spare, ← h.card_eq, ← h.1]
  exact ha

private theorem different_ceiling (hp : P.Good i) (hx : (P.activate l b).Good i)
    (hq : Q.Good i) (hy : (Q.activate m d).Good i)
    (h₁ : Admit (gc i) (P.spare i) P.stock l b) (h₂ : Admit (gc i) (Q.spare i) Q.stock m d)
    (hne : (l, b) ≠ (m, d)) (h : Same i (P.activate l b) (Q.activate m d)) :
    ∃ V, Reduce i P V ∧ Reduce i Q V := by
  obtain ⟨V, hv, hd, ep, hx', hh, hl⟩ := prepare hp hx hq hne h
  have hset := settled_activate hv.2.1 l b
  have top := top_draw hset m d
  have tips := hh.2.1.symm.trans (tips_comm V m d l b)
  have ht := ((top_draw hq.2.1 m d).congr tips).unique top
  rw [ht] at hl
  obtain ⟨_, hswap⟩ := flip_order hx' hl
  have eq := cancel_same hq hy hset (hh.symm.trans hswap)
  have he : 2 ≤ V.spare i := by rw [spare_activate hd, spare_activate hx']; omega
  have hvb : Admit (gc i) (V.spare i - 1) (activate V.stock l b) m d := by
    have ha := admit_transport eq h₂
    have hs : (V.activate l b).spare i = V.spare i - 1 := by
      simp only [Profile.spare, Profile.activate, card_cons]; omega
    rw [hs] at ha
    exact ha
  have hvd : Admit (gc i) (V.spare i - 1) (activate V.stock m d) l b := by
    rw [spare_activate hd, Nat.add_sub_cancel]
    exact admit_transport ep h₁
  have gap : l = m → drawStart V.stock l b = drawStart V.stock m d →
      JointGap (gc i) (V.spare i) V.stock l (min b d) (max b d) := by
    rintro rfl hs
    exact fork_gap hv hd hx' hs hl
  obtain ⟨ha, hc⟩ := admit_diamond hv.thin hv.2.2 he hne hvb hvd gap
  have bound := hx.1.2.1 (GSlot.free l b (drawStart P.stock l b)) (mem_cons_self ..)
  have hb : (V.activate l b).Good i :=
    hv.activate ha.ready.1 (bound.1.trans bound.2.1) bound.2.2 ha.ready.2.2
  exact ⟨V, ⟨hp, _, ep, hv, hd, m, d, hc, rfl⟩, ⟨hq, _, eq, hv, hb, l, b, ha, rfl⟩⟩

theorem reduce_diamond (h : Reduce i P Q) (g : Reduce i P U) :
    Same i Q U ∨ ∃ V W, Reduce i Q V ∧ Reduce i U W ∧ Same i V W := by
  obtain ⟨-, _, h₁, hq, hx, l, b, hb, rfl⟩ := h
  obtain ⟨-, _, h₂, hu, hy, m, d, hd, rfl⟩ := g
  have he := h₁.symm.trans h₂
  by_cases eq : (l, b) = (m, d)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .inl (cancel_same hq hx hu.2.1 he)
  obtain ⟨V, hV, hV'⟩ := different_ceiling hq hx hu hy hb hd eq he
  exact .inr ⟨V, V, hV, hV', .refl⟩

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
