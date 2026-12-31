/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellProfileBridge
public import CSLibExt.Complexity.NPComplete.FreeCellTransferProof

/-!
# Naming the cards in an interval exchange

The card at index zero in a nonempty chunk has the largest rank. The two tips, the lane and
this order specify the chunk up to twin labels. Here we keep the actual labels throughout.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List

-- The half-open rank interval [u,v) in bottom-to-top order.
structure Chunk (l : Bool) (u v : ℕ) (C : List Card) : Prop where
  len : C.length = v - u
  atIdx : ∀ j, ∀ h : j < C.length, lane C[j] = l ∧ C[j].2 + j + 1 = v

variable {l : Bool} {u v m n : ℕ} {C D E : List Card} {a d : GSlot}
  {p q : List Card} {R T : Multiset GSlot} {U : List (List Card)}

private theorem Chunk.singleton (x : Card) (hu : x.2 = u) (hl : lane x = l) :
    Chunk l u (u + 1) [x] := by
  refine ⟨by simp, ?_⟩
  intro j hj
  have : j = 0 := by simpa using hj
  subst j
  exact ⟨hl, by simp [hu]⟩

private theorem Chunk.push (h : Chunk l (u + 1) v C) (hv : u < v) (x : Card)
    (hu : x.2 = u) (hl : lane x = l) : Chunk l u v (C ++ [x]) := by
  have hc := h.len
  refine ⟨by rw [length_append, length_singleton]; omega, ?_⟩
  intro j hj
  by_cases H : j < C.length
  · simpa only [getElem_append_left H] using h.atIdx j H
  · rw [length_append, length_singleton] at hj
    have : j = C.length := by omega
    subst j
    simp only [getElem_append_right le_rfl, Nat.sub_self, getElem_cons_zero, hl, hu, true_and]
    omega

theorem Chunk.ne (h : Chunk l u v C) (hu : u < v) : C ≠ [] := by
  have := h.len
  exact length_pos_iff.1 (by omega)

theorem Chunk.head (h : Chunk l u v C) (hu : u < v) :
    lane (C.headD (0, 0)) = l ∧ (C.headD (0, 0)).2 + 1 = v := by
  have hn := h.ne hu
  rcases C with _ | ⟨x, xs⟩
  · exact (hn rfl).elim
  exact h.atIdx 0 (by simp)

theorem Chunk.chain (h : Chunk l u v C) : chainB C = true := by
  rw [chainB_iff, isChain_iff_getElem]
  intro j hj
  obtain ⟨h₁, h₂⟩ := h.atIdx j (by omega)
  obtain ⟨h₃, h₄⟩ := h.atIdx (j + 1) hj
  exact (matchPair_iff_lane _ _).2 ⟨h₃.trans h₁.symm, by omega⟩

theorem Chunk.split (h : Chunk l u v C) (hu : u < m) (hv : m < v) :
    ∃ D E, C = D ++ E ∧ Chunk l m v D ∧ Chunk l u m E := by
  have hc := h.len
  refine ⟨C.take (v - m), C.drop (v - m), (take_append_drop _ _).symm,
    ⟨by rw [length_take]; omega, ?_⟩, ⟨by rw [length_drop]; omega, ?_⟩⟩
  · intro j hj
    have hj' : j < C.length := by rw [length_take] at hj; omega
    simpa only [getElem_take] using h.atIdx j hj'
  · intro j hj
    have hj' : v - m + j < C.length := by rw [length_drop] at hj; omega
    obtain ⟨hl, hr⟩ := h.atIdx _ hj'
    simp only [getElem_drop, hl, true_and]
    omega

theorem SlotRep.support (h : SlotRep d q) (hc : Chunk d.l u d.u C) (hu : u < d.u) :
    supB q (C.headD (0, 0)) = true := by
  obtain ⟨hl, hr⟩ := hc.head hu
  exact (supB_iff _ _).2 (h.push hl.symm hr.symm).1

-- Peel a suffix from its real source and attach the very same cards to the other pile.
theorem exchange_chunk {a d : GSlot} {p q : List Card} (hp : SlotRep a p) (hq : SlotRep d q)
    (hl : a.l = d.l) (hu : a.u < d.u) (hb : d.u ≤ a.b) :
    ∃ P C, p = P ++ C ∧ Chunk a.l a.u d.u C ∧ SlotRep (a.atTip d.u) P ∧
      SlotRep (d.atTip a.u) (q ++ C) := by
  obtain ⟨r, x, rfl, hx, hv, _, hr⟩ := hp.pop (hu.trans_le hb)
  by_cases he : d.u = a.u + 1
  · have hd := (hq.push (hl.symm.trans hx.symm) (by omega)).2
    rw [hv] at hd
    refine ⟨r, [x], rfl, ?_, ?_, hd⟩
    · rw [he]; exact Chunk.singleton x hv hx
    · rwa [he]
  · have hm : (a.atTip (a.u + 1)).u < d.u := show a.u + 1 < d.u by omega
    obtain ⟨P, C, hP, hc, hP', hd⟩ := exchange_chunk hr hq hl hm hb
    have h₁ := (hd.push (hl.symm.trans hx.symm) (show a.u + 1 = x.2 + 1 by omega)).2
    refine ⟨P, C ++ [x], by rw [hP, append_assoc],
      Chunk.push hc hu x hv hx, hP', ?_⟩
    rw [← append_assoc]
    rw [hv] at h₁
    exact h₁
termination_by d.u - a.u
decreasing_by simp only [GSlot.atTip]; omega

theorem ColsRep.separate (h : ColsRep (T + R) U) :
    ∃ V Z, ColsRep T V ∧ ColsRep R Z ∧ U.Perm (V ++ Z) := by
  induction T using Multiset.induction_on generalizing U with
  | empty =>
    rw [zero_add] at h
    exact ⟨[], U, by simp [ColsRep], h, by simp⟩
  | @cons a T ih =>
    rw [Multiset.cons_add] at h
    obtain ⟨p, V, hp, hv, hperm⟩ := h.pop
    obtain ⟨A, B, hA, hB, hperm'⟩ := ih hv
    refine ⟨slot p ++ A, B, hA.cons hp, hB, ?_⟩
    rw [append_assoc]
    exact hperm.trans (hperm'.append_left _)

/-! ### Maintaining numerical bounds on the scratch state -/

variable {W W' : State} {e f c : ℕ}

theorem Workshop.step (h : Workshop n e c W) (hs : Rev (n, e, c, []) W W') :
    Workshop n e c W' := by
  have hf := fits_move ⟨h.width, h.cells⟩ hs.1
  obtain ⟨hc, hp⟩ := move_keeps hs.1
  exact ⟨hf.1, hf.2, hp h.piles, hc.length_le.trans h.size,
    fun z hz => h.valid z (hc.subset hz)⟩

theorem Workshop.sub (h : Workshop n e c W) (hw : W'.1.length ≤ f)
    (he : Equiv W (U ++ W'.1, W'.2)) : Workshop n f c W' := by
  have hp : cardsOf W ~ U.flatten ++ cardsOf W' := by
    simpa only [cardsOf, flatten_append, append_assoc] using he.1.flatten.append he.2
  refine ⟨hw, he.2.length_eq.symm.trans_le h.cells,
    fun p hm => h.piles p (he.1.mem_iff.2 (mem_append.2 (.inr hm))), ?_, ?_⟩
  · have := hp.length_eq
    rw [length_append] at this
    have := h.size
    omega
  · exact fun z hz => h.valid z (hp.mem_iff.2 (mem_append.2 (.inr hz)))

theorem RecordInput.step (h : RecordInput n e c C W) (hs : Rev (n, e, c, []) W W') :
    RecordInput n e c C W' :=
  ⟨h.width, h.cells, h.ne, h.chain, h.size, h.valid, h.scratch.step hs⟩

theorem RecordInput.child (h : RecordInput n (e + 1) c C W) (hw : Workshop n e c W')
    (hd : D.Sublist C) (hD : Chunk l u v D) (hu : u < v) : RecordInput n e c D W' :=
  ⟨(Nat.le_succ _).trans h.width, h.cells, hD.ne hu, hD.chain, hd.length_le.trans h.size,
    fun z hz => h.valid z (hd.subset hz), hw⟩

-- A bounded scratch sequence can be placed before the child certificate. A change of
-- reservations only, with exactly the same labelled state, consumes no record.
theorem certify_after_phys {P Q : Profile} {ps : List Profile} (hh : ps.head? = some P)
    (hl : ps.getLast? = some Q) (hc : ps.IsChain (PhysStep (n, e, c, [])))
    (hw : RecordInput n e c C W) (he : profile W = P.live) :
    ∃ V, RecordInput n e c C V ∧ profile V = Q.live ∧
      ∀ d, Certified n e c C V d → Certified n e c C W (d + ps.length) := by
  rcases ps with _ | ⟨a, ps⟩
  · simp at hh
  · simp only [head?_cons, Option.some.injEq] at hh
    subst P
    induction ps generalizing W a with
    | nil =>
      simp only [getLast?_singleton, Option.some.injEq] at hl
      subst Q
      exact ⟨W, hw, he, fun d h => h.mono (Nat.le_add_right _ _)⟩
    | cons b ps ih =>
      obtain ⟨hab, ht⟩ := isChain_cons_cons.1 hc
      obtain ⟨V, -, hv, hm⟩ := phys_lift_raw hw.scratch.piles hab he
      rw [getLast?_cons_cons] at hl
      have hv' : RecordInput n e c C V := hm.elim (fun h => h ▸ hw) hw.step
      obtain ⟨Z, hz, ez, hz'⟩ := ih (W := V) (a := b) (hw := hv') (he := hv) (hl := hl) (hc := ht)
      refine ⟨Z, hz, ez, fun d h => ?_⟩
      rcases hm with rfl | hm
      · exact (hz' d h).mono (by simp only [length_cons]; omega)
      · exact Certified.scratch hw hm (hz' d h)

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
