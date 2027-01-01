/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellProfile

/-!
# Physical states and interval profiles

For nonempty piles with deck suits, equal profiles determine the same geometry up to twin names
and order. Profiles retain the exact fixed prefixes. Empty reservations account for changes in
the number of occupied piles, not changes in the task's width.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation

/-! ### A pile as an interval above a fixed prefix -/

private def runPoints (a : GSlot) : List Point :=
  (List.range' a.u (a.b - a.u)).map fun r => (a.l, r)

private theorem pile_one (x : Card) : pileSlot [x] = .free (lane x) (x.2 + 1) x.2 := by
  simp [pileSlot, fixedPart, core_single, GSlot.free]

private theorem pile_push {p : List Card} {x : Card} (h : Matches x p) :
    (pileSlot p).l = lane x ∧ (pileSlot p).u = x.2 + 1 ∧
      pileSlot (p ++ [x]) = (pileSlot p).atTip x.2 := by
  have ht : (lane (p.reverse.headD (0, 0)), (p.reverse.headD (0, 0)).2) = (lane x, x.2 + 1) := by
    obtain ⟨b, y, rfl, hc, hv⟩ := h
    obtain ⟨hl, hv⟩ := (matchPair_iff_lane x y).1 ⟨hc, hv⟩
    simp [hl, hv]
  obtain ⟨hl, hv⟩ := Prod.mk.inj ht
  have hh : (p ++ [x]).headD (0, 0) = p.headD (0, 0) := by
    have hp : p ≠ [] := by obtain ⟨b, y, rfl, -⟩ := h; simp
    cases p <;> simp_all only [ne_eq, not_true_eq_false, cons_append, headD_cons]
  refine ⟨hl, hv, ?_⟩
  simp only [pileSlot, fixedPart_concat_match h, hh, hl, GSlot.atTip, reverse_append,
    reverse_singleton, singleton_append, headD_cons]

private theorem pile_mismatch {p : List Card} {x : Card} (hp : p ≠ []) (h : ¬ Matches x p) :
    fixedPart (p ++ [x]) = p ++ [x] := by
  have hr : runLen (p ++ [x]).reverse = 1 := by
    rcases eq_nil_or_concat p with rfl | ⟨b, y, rfl⟩
    · exact (hp rfl).elim
    have hxy : ¬ MatchPair x y := fun e => h ⟨b, y, concat_eq_append, e⟩
    simp [concat_eq_append, runLen, hxy]
  have hcore : core (p ++ [x]) = p := by rw [core, hr]; simp
  simp [fixedPart, hcore, hp]

private theorem pile_parts (p : List Card) (hp : p ≠ []) :
    (pileSlot p).u ≤ (pileSlot p).b ∧
    (p.map point).reverse = runPoints (pileSlot p) ++ ((pileSlot p).base.map point).reverse := by
  induction p using reverseRecOn with
  | nil => exact (hp rfl).elim
  | append_singleton p x ih =>
    by_cases hn : p = []
    · subst p
      simp [pile_one, runPoints, GSlot.free, point]
    by_cases hm : Matches x p
    · obtain ⟨hl, hv, hs⟩ := pile_push hm
      obtain ⟨hb, ht⟩ := ih hn
      rw [hs, map_append, reverse_append, ht]
      change x.2 ≤ (pileSlot p).b ∧ _
      have hd : (pileSlot p).b - x.2 = (pileSlot p).b - (pileSlot p).u + 1 := by omega
      refine ⟨by omega, ?_⟩
      simp only [runPoints, GSlot.atTip, hd, range'_succ, map_cons, map_nil, reverse_singleton,
        nil_append, cons_append, point, hl]
      rw [hv]
    · simp [pileSlot, pile_mismatch hn hm, runPoints]

private theorem pile_range {n : ℕ} {p : List Card} (hp : p ≠ [])
    (hv : ∀ z ∈ p, 1 ≤ z.2 ∧ z.2 ≤ n) :
    1 ≤ (pileSlot p).u ∧ (pileSlot p).u ≤ (pileSlot p).b ∧ (pileSlot p).b ≤ n + 1 := by
  have head (l : List Card) (h : l ≠ []) : l.headD (0, 0) ∈ l := by
    cases l <;> simp_all
  refine ⟨(hv _ (mem_reverse.1 (head _ (by simpa using hp)))).1, (pile_parts p hp).1, ?_⟩
  simp only [pileSlot]
  split
  · exact Nat.succ_le_succ (hv _ (head p hp)).2
  · rename_i hf
    have hm := mem_reverse.1 (head (fixedPart p).reverse (by simpa using hf))
    have hx : fixedPart p ⊆ p := by unfold fixedPart; split <;> simp [take_subset]
    exact Nat.le_succ_of_le (hv _ (hx hm)).2

/-! ### The inventory and the two capacity bounds -/

private theorem piles_bound {T : List (List Card)} (hne : ∀ p ∈ T, p ≠ []) :
    T.length ≤ T.flatten.length ∧
    (↑(T.map pileSlot) : Multiset GSlot).bind GSlot.cards ≤ ↑(T.flatten.map point) := by
  induction T with
  | nil => simp
  | cons p T ih =>
    obtain ⟨hp, ht⟩ := forall_mem_cons.1 hne
    obtain ⟨hl, hm⟩ := ih ht
    rw [length_cons, flatten_cons, length_append, map_cons, ← Multiset.cons_coe,
      Multiset.cons_bind, map_append, ← Multiset.coe_add]
    refine ⟨by have := length_pos_iff.2 hp; omega, add_le_add ?_ hm⟩
    rw [← Multiset.coe_reverse, (pile_parts p hp).2, ← Multiset.coe_add]
    exact Multiset.le_add_right _ _

private def pointCard (z : Point) : Card :=
  (if xor z.1 (decide (z.2 % 2 = 1)) then 0 else 2, z.2)

private theorem pointCard_point (x : Card) (hx : x.1 < 4) : pointCard (point x) = forgetCard x := by
  by_cases hc : x.1 < 2 <;> by_cases hp : x.2 % 2 = 1 <;>
    simp [pointCard, point, lane, hc, hp, forgetCard] <;> omega

private theorem point_count {l : List Card} (hnd : l.Nodup) (hv : ∀ x ∈ l, x.1 < 4)
    (z : Point) : (↑(l.map point) : Stock).count z ≤ 2 := by
  rw [Multiset.coe_count, count_eq_countP, countP_map, countP_eq_length_filter]
  let a := pointCard z
  let twins : List Card := [a, (a.1 + 1, a.2)]
  change _ ≤ twins.length
  apply (hnd.filter _).length_le_of_subset
  intro x hx
  obtain ⟨hmem, heq⟩ := mem_filter.1 hx
  have he : point x = z := eq_of_beq heq
  have ha : a = forgetCard x := (congrArg pointCard he.symm).trans (pointCard_point x (hv x hmem))
  obtain ⟨d, r⟩ := x
  simp only [twins, ha, forgetCard, mem_cons, not_mem_nil, or_false, Prod.mk.injEq, and_true]
  omega

theorem profile_physical {i : FreeCellInstance} {s : State} (hw : WellFormed i)
    (hs : ReachEq i s) : (profile s).Physical i := by
  obtain ⟨t, ht, he⟩ := hs
  obtain ⟨hsub, hne⟩ := reach_keeps hw ht
  have hne' : ∀ p ∈ s.1, p ≠ [] := fun p h => hne _ (he.1.mem_iff.2 h)
  have he' : cardsOf t ~ cardsOf s := he.1.flatten.append he.2
  have hcards := he'.subperm_right.1 hsub
  obtain ⟨hsize, hnd, hval⟩ := perm_deck_iff.1 hw.2.2
  have hv (x) (h : x ∈ cardsOf s) := hval x (hcards.subset h)
  have hn : (cardsOf s).Nodup := by
    obtain ⟨l, hl, hl'⟩ := hcards
    exact hl.nodup_iff.1 (hnd.sublist hl')
  have hlen := hcards.length_le
  rw [cardsOf, length_append, hsize] at hlen
  obtain ⟨htab, hcols⟩ := piles_bound hne'
  obtain ⟨hw', hc'⟩ := fits_reach hw ht
  rw [he.1.length_eq] at hw'
  rw [he.2.length_eq] at hc'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [profile, Multiset.coe_card, length_map, gw]; omega
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_map.1 (Multiset.mem_coe.1 ha)
    exact pile_range (hne' p hp) fun z hz =>
      (hv z (mem_append.2 (.inl (mem_flatten.2 ⟨p, hp, hz⟩)))).2
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_map.1 (Multiset.mem_coe.1 ha)
    exact (hv x (mem_append.2 (.inr hx))).2
  · intro z
    have hi : (profile s).inventory ≤ (↑((cardsOf s).map point) : Stock) := by
      rw [cardsOf, map_append, ← Multiset.coe_add]
      exact add_le_add hcols le_rfl
    exact (Multiset.count_le_of_le z hi).trans (point_count hn (fun x h => (hv x h).1) z)
  · simp only [profile, Multiset.coe_card, length_map, gc]; omega

/-! ### Projecting a move -/

-- Compare the two placements of the same card on the same intermediate profile.
-- That profile alone is not a vertex of the walk: it lacks the card being moved.
private def Placement (x : Card) (B P : Profile) : Prop :=
  P = ⟨B.cols, point x ::ₘ B.stock⟩ ∨ P = B.add (.free (lane x) (x.2 + 1) x.2) ∨
  ∃ (a : GSlot) (T : Multiset GSlot), B.cols = a ::ₘ T ∧ a.l = lane x ∧ a.u = x.2 + 1 ∧
    a.u ≤ a.b ∧ P = ⟨a.atTip x.2 ::ₘ T, B.stock⟩

private theorem mapped_middle {α β : Type} (f : α → β) (A B : List α) (x : α) :
    (↑((A ++ x :: B).map f) : Multiset β) = f x ::ₘ ↑((A ++ B).map f) := by
  rw [Multiset.cons_coe, Multiset.coe_eq_coe]
  exact perm_middle.map f

private theorem pickup_placement {s t : State} {x : Card} (hp : Pickup s x t)
    (he : pot t + 1 = pot s) : Placement x (profile t) (profile s) := by
  obtain ⟨T, K⟩ := s
  rcases hp with ⟨A, B, h, rfl⟩ | ⟨P, Q, h, rfl⟩ | ⟨P, Q, p, hn, h, rfl⟩ <;>
    simp only at h <;> subst h
  · left; simp only [profile, mapped_middle]
  · right; left; simp only [profile, Profile.add, mapped_middle, pile_one]
  · have hm : Matches x p := matches_of_nm hn (by
      simp only [pot, flatten_append, flatten_cons, length_append, map_append, map_cons,
        sum_append, sum_cons, length_singleton] at he
      omega)
    obtain ⟨hl, hu, hslot⟩ := pile_push hm
    right; right
    exact ⟨pileSlot p, ↑((P ++ Q).map pileSlot), mapped_middle _ _ _ _, hl, hu,
      (pile_parts p hn).1, by simp only [profile, mapped_middle, hslot]⟩

private theorem reserve_step {i : FreeCellInstance} {P : Profile} (h : P.Physical i)
    (hw : P.cols.card + 1 ≤ gw i) (l : Bool) {b : ℕ} (hb : 1 ≤ b) (hn : b ≤ i.1 + 1) :
    PhysStep i P (P.add (.free l b b)) := by
  refine ⟨h, ⟨⟨?_, ?_, h.1.2.2.1, ?_⟩, h.2⟩, .inl (.reserve P l b)⟩
  · exact (Multiset.card_cons _ _).trans_le hw
  · intro a ha
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact ⟨hb, le_rfl, hn⟩
    · exact h.1.2.1 a ha
  · simpa only [Profile.inventory, Profile.add, Multiset.cons_bind, GSlot.cards, GSlot.free,
      band, Nat.sub_self, range'_zero, map_nil, Multiset.coe_nil, zero_add] using h.1.2.2.2

private theorem phys_reverse {i : FreeCellInstance} {P Q : Profile}
    (h : ReflTransGen (PhysStep i) P Q) : ReflTransGen (PhysStep i) Q P := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.2.1, h.1, h.2.2.symm⟩ ih

private theorem from_cell {i : FreeCellInstance} {x : Card} {B Q : Profile}
    (hp : (Profile.mk B.cols (point x ::ₘ B.stock)).Physical i) (hq : Q.Physical i)
    (h : Placement x B Q) :
    ReflTransGen (PhysStep i) ⟨B.cols, point x ::ₘ B.stock⟩ Q := by
  rcases h with rfl | rfl | ⟨a, T, ht, hl, hu, _, rfl⟩
  · exact .refl
  · have hw := hq.1.1
    simp only [Profile.add, Multiset.card_cons] at hw
    have hn := (hp.1.2.2.1 (point x) (Multiset.mem_cons_self _ _)).2
    have h₁ := reserve_step hp hw (lane x) (b := x.2 + 1) (by omega) (Nat.succ_le_succ hn)
    exact .head h₁ (.single ⟨h₁.2.1, hq, .inl (.cell B.cols B.stock
      (.free (lane x) (x.2 + 1) (x.2 + 1)) x.2 rfl)⟩)
  · refine .single ⟨hp, hq, .inl ?_⟩
    rw [ht, point, ← hl]
    exact .cell T B.stock a x.2 hu

private theorem from_singleton {i : FreeCellInstance} {x : Card} {B Q : Profile}
    (hp : (B.add (.free (lane x) (x.2 + 1) x.2)).Physical i) (hq : Q.Physical i)
    (h : Placement x B Q) :
    ReflTransGen (PhysStep i) (B.add (.free (lane x) (x.2 + 1) x.2)) Q := by
  rcases h with rfl | rfl | ⟨a, T, ht, hl, hu, _, rfl⟩
  · exact phys_reverse (from_cell hq hp (.inr (.inl rfl)))
  · exact .refl
  · have hw := hp.1.1
    simp only [Profile.add, ht, Multiset.card_cons] at hw
    have hn := (hp.1.2.1 _ (Multiset.mem_cons_self _ _)).2.2
    have h₁ := reserve_step hq (by simpa only [Multiset.card_cons] using hw)
      (lane x) (b := x.2 + 1) (by omega) hn
    refine ReflTransGen.trans (.single ⟨hp, h₁.2.1, .inl ?_⟩) (phys_reverse (.single h₁))
    simp only [Profile.add, ht]
    have h₂ := GMove.exchange T B.stock (.free (lane x) (x.2 + 1) x.2) a hl.symm
      hu.symm (show a.u ≤ x.2 + 1 from hu.le)
    simpa only [GSlot.atTip, GSlot.free, hu] using h₂

private theorem placements_connected {i : FreeCellInstance} {x : Card} {B P Q : Profile}
    (hp : P.Physical i) (hq : Q.Physical i) (hs : Placement x B P) (ht : Placement x B Q) :
    ReflTransGen (PhysStep i) P Q := by
  rcases hs with rfl | rfl | ⟨a, A, ha, la, ua, ba, rfl⟩
  · exact from_cell hp hq ht
  · exact from_singleton hp hq ht
  have h : Placement x B ⟨a.atTip x.2 ::ₘ A, B.stock⟩ :=
    .inr (.inr ⟨a, A, ha, la, ua, ba, rfl⟩)
  rcases ht with rfl | rfl | ⟨d, D, hd, ld, ud, _, rfl⟩
  · exact phys_reverse (from_cell hq hp h)
  · exact phys_reverse (from_singleton hq hp h)
  rcases Multiset.cons_eq_cons.1 (ha.symm.trans hd) with ⟨rfl, rfl⟩ | ⟨-, T, rfl, rfl⟩
  · exact .refl
  refine .single ⟨hp, hq, .inl ?_⟩
  have hmove := GMove.exchange T B.stock (a.atTip x.2) d (la.trans ld.symm) ud.symm
    (show d.u ≤ a.b by omega)
  have he : (a.atTip x.2).atTip d.u = a := by simp [GSlot.atTip, ud, ← ua]
  rw [he, Multiset.cons_swap a] at hmove
  exact hmove

theorem rev_phys {i : FreeCellInstance} {s t : State} (hw : WellFormed i)
    (hs : ReachEq i s) (h : Rev i s t) : ReflTransGen (PhysStep i) (profile s) (profile t) := by
  have ht : ReachEq i t := by
    obtain ⟨u, hu, e⟩ := hs
    obtain ⟨v, hv, hm⟩ := move_equiv e.symm h.1
    exact ⟨v, hu.tail hm, hv.symm⟩
  obtain ⟨⟨x, v, hp, hd⟩, he⟩ := h
  have := pot_pickup hp
  have := pot_drop hd
  have hp' := pickup_of_drop hd (by rintro rfl; omega)
  exact placements_connected (profile_physical hw hs) (profile_physical hw ht)
    (pickup_placement hp (by omega)) (pickup_placement hp' (by omega))

/-! ### Reading off the geometry -/

private def slotImage (a : GSlot) : List Card :=
  (runPoints a ++ (a.base.map point).reverse).reverse.map pointCard

private theorem profile_image {s : State} (hs : ∀ p ∈ s.1, p ≠ [])
    (hv : ∀ z ∈ cardsOf s, z.1 < 4) :
    (profile s).cols.map slotImage = ↑(geomState s).1 ∧
    (profile s).stock.map pointCard = ↑(geomState s).2 := by
  simp only [profile, geomState, Multiset.map_coe, List.map_map]
  constructor
  · apply congrArg (fun l : List (List Card) => (↑l : Multiset (List Card)))
    apply map_congr_left
    intro p hp
    simp only [Function.comp_apply, slotImage, ← (pile_parts p (hs p hp)).2,
      reverse_reverse, List.map_map]
    exact map_congr_left fun z hz => pointCard_point z
      (hv z (mem_append.2 (.inl (mem_flatten.2 ⟨p, hp, hz⟩))))
  · apply congrArg (fun l : List Card => (↑l : Multiset Card))
    exact map_congr_left fun z hz => pointCard_point z (hv z (mem_append.2 (.inr hz)))

theorem geom_of_profile {s t : State} (hs : ∀ p ∈ s.1, p ≠ []) (ht : ∀ p ∈ t.1, p ≠ [])
    (hvs : ∀ z ∈ cardsOf s, z.1 < 4) (hvt : ∀ z ∈ cardsOf t, z.1 < 4)
    (h : profile s = profile t) : Equiv (geomState s) (geomState t) := by
  obtain ⟨h₁, h₂⟩ := profile_image hs hvs
  obtain ⟨h₃, h₄⟩ := profile_image ht hvt
  rw [h] at h₁ h₂
  exact ⟨Multiset.coe_eq_coe.1 (h₁.symm.trans h₃), Multiset.coe_eq_coe.1 (h₂.symm.trans h₄)⟩

/-! ### Reading and changing individual slots in a representative -/

-- For an empty reservation no physical pile is present. Otherwise the pile contains
-- exactly the ordered cards indicated by the slot, with the chosen twin names.
def SlotRep (a : GSlot) (p : List Card) : Prop :=
  (p = [] ∧ a.empty) ∨ (p ≠ [] ∧ pileSlot p = a)

def ColsRep (T : Multiset GSlot) (U : List (List Card)) : Prop :=
  (∀ p ∈ U, p ≠ []) ∧ (↑(U.map pileSlot) : Multiset GSlot) = T.filter (fun a => ¬ a.empty)

private theorem not_empty_pile {p : List Card} (hp : p ≠ []) : ¬ (pileSlot p).empty := by
  rintro ⟨he, hu⟩
  have h := (pile_parts p hp).2
  apply hp
  simpa [runPoints, he, hu] using h

theorem live_profile {s : State} (hs : ∀ p ∈ s.1, p ≠ []) : (profile s).live = profile s := by
  refine Profile.ext ?_ rfl
  simp only [Profile.live]
  apply Multiset.filter_eq_self.2
  intro a ha
  obtain ⟨p, hp, rfl⟩ := mem_map.1 (Multiset.mem_coe.1 ha)
  exact not_empty_pile (hs p hp)

variable {a d : GSlot} {T : Multiset GSlot} {U : List (List Card)} {K : Stock}
  {p q : List Card} {x : Card} {s t : State} {i : FreeCellInstance} {P Q : Profile}

theorem ColsRep.length_le (h : ColsRep T U) : U.length ≤ T.card := by
  have h₁ := congrArg Multiset.card h.2
  simp only [Multiset.coe_card, length_map] at h₁
  exact h₁.trans_le (Multiset.card_le_card (Multiset.filter_le _ _))

theorem ColsRep.cons (h : ColsRep T U) (hp : SlotRep a p) :
    ColsRep (a ::ₘ T) (slot p ++ U) := by
  rcases hp with ⟨rfl, ha⟩ | ⟨hn, rfl⟩
  · simpa [ColsRep, slot, ha] using h
  · have hne := not_empty_pile hn
    simpa [ColsRep, slot, hn, hne, ← Multiset.cons_coe] using h

theorem ColsRep.pop (h : ColsRep (a ::ₘ T) U) :
    ∃ p V, SlotRep a p ∧ ColsRep T V ∧ U.Perm (slot p ++ V) := by
  obtain ⟨hn, h⟩ := h
  by_cases he : a.empty
  · refine ⟨[], U, .inl ⟨rfl, he⟩, ⟨hn, ?_⟩, by simp [slot]⟩
    simpa [he] using h
  · simp only [Multiset.filter_cons, he, not_false_eq_true, ↓reduceIte] at h
    have hm : a ∈ U.map pileSlot :=
      Multiset.mem_coe.1 (h.symm ▸ Multiset.mem_cons_self _ _)
    obtain ⟨p, hp, rfl⟩ := mem_map.1 hm
    have hne := hn p hp
    obtain ⟨A, B, rfl⟩ := append_of_mem hp
    rw [mapped_middle, Multiset.singleton_add, Multiset.cons_inj_right] at h
    refine ⟨p, A ++ B, .inr ⟨hne, rfl⟩, ⟨?_, h⟩, by simp [slot, hne]⟩
    intro r hr
    exact hn r (by simp only [mem_append, mem_cons] at hr ⊢; tauto)

theorem SlotRep.push (h : SlotRep a p) (hl : a.l = lane x) (hu : a.u = x.2 + 1) :
    (p = [] ∨ Matches x p) ∧ SlotRep (a.atTip x.2) (p ++ [x]) := by
  rcases h with ⟨rfl, hb, he⟩ | ⟨hn, rfl⟩
  · exact ⟨.inl rfl, .inr ⟨by simp, by simp [pile_one, GSlot.free, GSlot.atTip, hb, hl, ← he, hu]⟩⟩
  · have hm : Matches x p := by
      rcases eq_nil_or_concat p with rfl | ⟨b, y, rfl⟩
      · exact (hn rfl).elim
      rw [concat_eq_append] at hl hu ⊢
      simp only [pileSlot, reverse_append, reverse_singleton, singleton_append, headD_cons] at hl hu
      exact ⟨b, y, rfl, (matchPair_iff_lane x y).2 ⟨hl.symm, hu.symm⟩⟩
    exact ⟨.inr hm, .inr ⟨by simp, (pile_push hm).2.2⟩⟩

theorem SlotRep.pop (h : SlotRep a p) (hu : a.u < a.b) :
    ∃ q x, p = q ++ [x] ∧ lane x = a.l ∧ x.2 = a.u ∧ (q = [] ∨ Matches x q) ∧
      SlotRep (a.atTip (a.u + 1)) q := by
  rcases h with ⟨_, _, he⟩ | ⟨hn, rfl⟩
  · exact (hu.ne he).elim
  rcases eq_nil_or_concat p with rfl | ⟨b, x, rfl⟩
  · exact (hn rfl).elim
  rw [concat_eq_append] at hu ⊢
  by_cases hb : b = []
  · subst b
    exact ⟨[], x, rfl, by simp [pile_one, GSlot.free], by simp [pile_one, GSlot.free],
      .inl rfl, .inl ⟨rfl, by simp [pile_one, GSlot.free, GSlot.atTip, GSlot.empty]⟩⟩
  have hm : Matches x b := by
    by_contra hm
    simp [pileSlot, pile_mismatch hb hm] at hu
  obtain ⟨hl, hx, he⟩ := pile_push hm
  refine ⟨b, x, rfl, ?_, ?_, .inr hm, .inr ⟨hb, ?_⟩⟩
  · rw [he]; exact hl.symm
  · rw [he]; rfl
  · rw [he]; simp [GSlot.atTip, ← hx]

private theorem pop_cell {F : List Card} {y : Point} (h : (↑(F.map point) : Stock) = y ::ₘ K) :
    ∃ x G, point x = y ∧ F.Perm (x :: G) ∧ (↑(G.map point) : Stock) = K := by
  have hm : y ∈ F.map point := Multiset.mem_coe.1 (h.symm ▸ Multiset.mem_cons_self _ _)
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hm
  obtain ⟨A, B, rfl⟩ := append_of_mem hx
  rw [mapped_middle, Multiset.cons_inj_right] at h
  exact ⟨x, A ++ B, rfl, perm_middle, h⟩

theorem profile_equiv (h : Equiv s t) : profile s = profile t :=
  Profile.ext (Multiset.coe_eq_coe.2 (h.1.map _)) (Multiset.coe_eq_coe.2 (h.2.map _))

-- Each placement is simultaneously an allowed drop and an allowed pickup in reverse.
private def Put (i : FreeCellInstance) (x : Card) (s t : State) :=
  Pickup t x s ∧ Drop i.2.1 i.2.2.1 s x t

private theorem Put.col (A : List (List Card)) {F : List Card}
    (hw : A.length + U.length + 1 ≤ i.2.1) (h : p = [] ∨ Matches x p) :
    Put i x (A ++ (slot p ++ U), F) (A ++ (slot (p ++ [x]) ++ U), F) := by
  rcases h with rfl | hm
  · constructor
    · exact .inr (.inl ⟨A, U, by simp [slot], by simp [slot]⟩)
    · exact .inr (.inl ⟨A, U, by simp [slot], by simpa [slot, Nat.lt_iff_add_one_le] using hw,
        by simp [slot]⟩)
  · have hn : p ≠ [] := by obtain ⟨b, y, rfl, -⟩ := hm; simp
    exact ⟨.inr (.inr ⟨A, U, p, hn, by simp [slot], by simp [slot, hn]⟩),
      .inr (.inr (.inl ⟨A, U, p, by simp [slot, hn], hm, by simp [slot]⟩))⟩

private theorem Put.cell {F : List Card} (h : F.length < i.2.2.1) :
    Put i x (U, F) (U, x :: F) :=
  ⟨.inl ⟨[], F, rfl, rfl⟩, .inl ⟨[], F, rfl, h, rfl⟩⟩

private theorem Put.rev {v : State} (h : Put i x v s) (k : Put i x v t) : Rev i s t := by
  have hst : Move i s t := ⟨x, v, h.1, k.2⟩
  exact ⟨hst, le_antisymm (pot_move hst) (pot_move (i := i) ⟨x, v, k.1, h.2⟩)⟩

private def Lifts (i : FreeCellInstance) (s : State) (Q : Profile) : Prop :=
  ∃ t, profile t = Q.live ∧ (s = t ∨ Rev i s t)

private theorem Lifts.move {s' : State} (e : Equiv s s') (h : Rev i s' t)
    (ht : profile t = Q.live) : Lifts i s Q := by
  obtain ⟨u, eu, hm⟩ := move_equiv e.symm h.1
  exact ⟨u, (profile_equiv eu).symm.trans ht, .inr
    ⟨hm, (pot_equiv eu).symm.trans (h.2.trans (pot_equiv e).symm)⟩⟩

private theorem lift_cell {y : ℕ} (hu : a.u = y + 1) (hw : T.card + 1 ≤ i.2.1)
    (hc : K.card + 1 ≤ i.2.2.1) (hs : ColsRep (a ::ₘ T) s.1)
    (hf : (↑(s.2.map point) : Stock) = (a.l, y) ::ₘ K) :
    Lifts i s ⟨a.atTip y ::ₘ T, K⟩ := by
  obtain ⟨p, V, hp, hv, ep⟩ := hs.pop
  obtain ⟨x, F, hx, ef, hk⟩ := pop_cell hf
  obtain ⟨hl, hx⟩ := Prod.mk.inj hx
  subst y
  obtain ⟨hm, ha⟩ := hp.push hl.symm hu
  rw [← hk, Multiset.coe_card, length_map] at hc
  have hw' := Nat.succ_le_succ hv.length_le |>.trans hw
  have h := Put.col (i := i) (p := p) (U := V) (F := F) [] (by simpa using hw') hm
  exact Lifts.move ⟨ep, ef⟩ ((Put.cell hc).rev h) (Profile.ext (hv.cons ha).2 hk)

private theorem lift_uncell {y : ℕ} (hu : a.u = y + 1) (hb : a.u ≤ a.b)
    (hw : T.card + 1 ≤ i.2.1) (hc : K.card + 1 ≤ i.2.2.1)
    (hs : ColsRep (a.atTip y ::ₘ T) s.1) (hf : (↑(s.2.map point) : Stock) = K) :
    Lifts i s ⟨a ::ₘ T, (a.l, y) ::ₘ K⟩ := by
  obtain ⟨p, V, hp, hv, ep⟩ := hs.pop
  obtain ⟨q, x, rfl, hl, hx, hm, ha⟩ := hp.pop (show y < a.b by omega)
  have he : (a.atTip y).atTip ((a.atTip y).u + 1) = a := by simp [GSlot.atTip, ← hu]
  rw [he] at ha
  rw [← hf, Multiset.coe_card, length_map] at hc
  have hw' := Nat.succ_le_succ hv.length_le |>.trans hw
  have h := Put.col (i := i) (p := q) (U := V) (F := s.2) [] (by simpa using hw') hm
  refine Lifts.move (s' := (slot (q ++ [x]) ++ V, s.2)) ⟨ep, .refl _⟩
    (h.rev (Put.cell hc)) (Profile.ext (hv.cons ha).2 ?_)
  change lane x = a.l at hl
  change x.2 = y at hx
  simp only [profile, Profile.live, map_cons, ← Multiset.cons_coe, point, hl, hx, hf]

private theorem lift_exchange (hl : a.l = d.l) (hu : a.u + 1 = d.u) (hb : d.u ≤ a.b)
    (hw : T.card + 2 ≤ i.2.1) (hs : ColsRep (a ::ₘ d ::ₘ T) s.1)
    (hf : (↑(s.2.map point) : Stock) = K) :
    Lifts i s ⟨a.atTip d.u ::ₘ d.atTip a.u ::ₘ T, K⟩ := by
  obtain ⟨p, U, hp, hU, ep⟩ := hs.pop
  obtain ⟨q, V, hq, hv, eq⟩ := hU.pop
  obtain ⟨r, x, rfl, hx, hx', hr, ha⟩ := hp.pop (by omega)
  obtain ⟨hm, hd⟩ := hq.push (hl.symm.trans hx.symm) (hu.symm.trans (congrArg Nat.succ hx'.symm))
  rw [hx'] at hd
  rw [hu] at ha
  have hw' := hv.length_le
  have slot_length (l : List Card) : (slot l).length ≤ 1 := by unfold slot; split <;> simp
  have pu : Put i x (slot r ++ (slot q ++ V), s.2) (slot (r ++ [x]) ++ (slot q ++ V), s.2) :=
    Put.col [] (by have := slot_length q; simp only [length_nil, length_append]; omega) hr
  have pd : Put i x (slot r ++ (slot q ++ V), s.2) (slot r ++ (slot (q ++ [x]) ++ V), s.2) :=
    Put.col (slot r) (by have := slot_length r; omega) hm
  exact Lifts.move (s' := (slot (r ++ [x]) ++ (slot q ++ V), s.2))
    ⟨ep.trans (eq.append_left _), .refl _⟩ (pu.rev pd) (Profile.ext ((hv.cons hd).cons ha).2 hf)

private theorem lifts_both (h : GMove P Q) (hp : P.Physical i) (hq : Q.Physical i)
    (hs : ∀ p ∈ s.1, p ≠ []) :
    (profile s = P.live → Lifts i s Q) ∧ (profile s = Q.live → Lifts i s P) := by
  cases h with
  | cell T K a y h =>
    have hw : T.card + 1 ≤ i.2.1 := by
      simpa only [Multiset.card_cons] using hp.1.1.trans (min_le_left _ _)
    have hc : K.card + 1 ≤ i.2.2.1 := by
      simpa only [Multiset.card_cons] using hp.2.trans (min_le_left _ _)
    have hb : a.u ≤ a.b := (hp.1.2.1 a (Multiset.mem_cons_self _ _)).2.1
    exact ⟨fun e => lift_cell h hw hc ⟨hs, congrArg Profile.cols e⟩ (congrArg Profile.stock e),
      fun e => lift_uncell h hb hw hc ⟨hs, congrArg Profile.cols e⟩ (congrArg Profile.stock e)⟩
  | reserve P l b =>
    have he : (P.add (.free l b b)).live = P.live := by
      simp [Profile.live, Profile.add, GSlot.empty, GSlot.free]
    unfold Lifts
    rw [he]
    exact ⟨fun e => ⟨s, e, .inl rfl⟩, fun e => ⟨s, e, .inl rfl⟩⟩
  | exchange T K a d hl hu hb =>
    have hw : T.card + 2 ≤ i.2.1 := by
      simpa only [Multiset.card_cons] using hp.1.1.trans (min_le_left _ _)
    refine ⟨fun e => lift_exchange hl hu hb hw ⟨hs, congrArg Profile.cols e⟩
      (congrArg Profile.stock e), ?_⟩
    intro e
    have hd : d.u ≤ d.b := (hp.1.2.1 d (by simp)).2.1
    have hT : ColsRep (d.atTip a.u ::ₘ a.atTip d.u ::ₘ T) s.1 := by
      rw [Multiset.cons_swap]
      exact ⟨hs, congrArg Profile.cols e⟩
    have rev := lift_exchange (a := d.atTip a.u) (d := a.atTip d.u) (K := K) hl.symm hu hd hw hT
      (congrArg Profile.stock e)
    have ea : (a.atTip d.u).atTip (d.atTip a.u).u = a := by simp [GSlot.atTip]
    have ed : (d.atTip a.u).atTip (a.atTip d.u).u = d := by simp [GSlot.atTip]
    rw [ea, ed, Multiset.cons_swap d] at rev
    exact rev

-- The scratch piles of a transfer need not themselves be a reachable state of a whole deck.
theorem phys_lift_raw (hs : ∀ p ∈ s.1, p ≠ []) (h : PhysStep i P Q) (e : profile s = P.live) :
    ∃ t, (∀ p ∈ t.1, p ≠ []) ∧ profile t = Q.live ∧ (s = t ∨ Rev i s t) := by
  have g : Lifts i s Q := h.2.2.elim (fun hm => (lifts_both hm h.1 h.2.1 hs).1 e)
    (fun hm => (lifts_both hm h.2.1 h.1 hs).2 e)
  obtain ⟨t, ht, he⟩ := g
  exact ⟨t, he.elim (fun eq => eq ▸ hs) (fun hm => (move_keeps hm.1).2 hs), ht, he⟩

theorem phys_lift (hw : WellFormed i) (hs : ReachEq i s) (h : PhysStep i P Q)
    (e : profile s = P.live) :
    ∃ t, ReachEq i t ∧ profile t = Q.live ∧ (s = t ∨ Rev i s t) := by
  obtain ⟨u, hu, eu⟩ := hs
  have hn := (reach_keeps hw hu).2
  obtain ⟨t, -, ht, he⟩ := phys_lift_raw (fun p hp => hn p (eu.1.mem_iff.2 hp)) h e
  refine ⟨t, ?_, ht, he⟩
  rcases he with rfl | hm
  · exact ⟨u, hu, eu⟩
  · obtain ⟨v, hv, hmv⟩ := move_equiv eu.symm hm.1
    exact ⟨v, hu.tail hmv, hv.symm⟩

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
