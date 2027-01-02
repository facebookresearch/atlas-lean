/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellMacroRel

/-!
# Building bounded tables of FreeCell transfer records

Extend any earlier table, so the two children of a split can be certified consecutively.
The transfer of the upper chunk is used twice, but its records are added only once.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List

-- The bounds concern the witnesses we build, not extra tests for the verifier.
structure Workshop (n q c : ℕ) (W : State) : Prop where
  width : W.1.length ≤ q
  cells : W.2.length ≤ c
  piles : ∀ p ∈ W.1, p ≠ []
  size : (cardsOf W).length ≤ 4 * n
  valid : ∀ z ∈ cardsOf W, z.1 < 4 ∧ z.2 ≤ n

structure RecordInput (n q c : ℕ) (C : List Card) (W : State) : Prop where
  width : q ≤ 4 * n
  cells : c ≤ 4 * n
  ne : C ≠ []
  chain : chainB C = true
  size : C.length ≤ 4 * n
  valid : ∀ z ∈ C, z.1 < 4 ∧ z.2 ≤ n
  scratch : Workshop n q c W

def BoundedTable (n : ℕ) (ns : List MNode) : Prop :=
  nodesB ns = true ∧ ∀ r ∈ ns,
    (∀ z ∈ nodeCards r, z.1 < 4 ∧ z.2 ≤ n) ∧
    (ndChunk r).length ≤ 4 * n ∧ (cardsOf (ndScratch r)).length ≤ 4 * n ∧
    (ndScratch r).1.length ≤ 4 * n ∧ (cardsOf (ndNext r)).length ≤ 4 * n ∧
    (ndNext r).1.length ≤ 4 * n ∧ ndWidth r ≤ 4 * n ∧ ndCells r ≤ 4 * n ∧ ndTag r ≤ 3 ∧
    ndChild r ≤ ns.length ∧ ndChild' r ≤ ns.length ∧ ndStation r ≤ 4 * n ∧ ndCut r ≤ 4 * n

def Certified (n q c : ℕ) (C : List Card) (W : State) (d : ℕ) : Prop :=
  ∀ ns : List MNode, BoundedTable n ns → ∃ (ms : List MNode) (k : ℕ),
    ns <+: ms ∧ BoundedTable n ms ∧ ms.length ≤ ns.length + d ∧ k < ms.length ∧
    (ms.getD k default).1 = (C, W, q, c)

variable {n q c d f lp : ℕ} {C D E : List Card} {W W' : State}

theorem Certified.mono (h : Certified n q c C W d) (hle : d ≤ f) : Certified n q c C W f := by
  intro ns hn
  obtain ⟨ms, k, hp, hm, hl, hk, he⟩ := h ns hn
  exact ⟨ms, k, hp, hm, by omega, hk, he⟩

private theorem getD_app {ns l : List MNode} {j : ℕ} (h : j < ns.length) :
    (ns ++ l).getD j default = ns.getD j default := by
  simp only [getD_eq_getElem?_getD, getElem?_append_left h]

private theorem ruleB_app {ns l : List MNode} {j : ℕ} (hj : j ≤ ns.length) (r : MNode) :
    ruleB (ns ++ l) j r = ruleB ns j r := by
  unfold ruleB
  by_cases h1 : ndChild r < j
  · have e1 : (ns ++ l)[ndChild r]? = ns[ndChild r]? :=
      getElem?_append_left (Nat.lt_of_lt_of_le h1 hj)
    by_cases h2 : ndChild' r < j
    · have e2 : (ns ++ l)[ndChild' r]? = ns[ndChild' r]? :=
        getElem?_append_left (Nat.lt_of_lt_of_le h2 hj)
      simp [getD_eq_getElem?_getD, h1, h2, e1, e2]
    · simp [getD_eq_getElem?_getD, h1, h2, e1]
  · by_cases h2 : ndChild' r < j
    · have e2 : (ns ++ l)[ndChild' r]? = ns[ndChild' r]? :=
        getElem?_append_left (Nat.lt_of_lt_of_le h2 hj)
      simp [getD_eq_getElem?_getD, h1, h2, e2]
    · simp [getD_eq_getElem?_getD, h1, h2]

private theorem nodeB_app {ns l : List MNode} {j : ℕ} (hj : j < ns.length) :
    nodeB (ns ++ l) j = nodeB ns j := by
  unfold nodeB
  rw [getD_app hj, ruleB_app hj.le]

private theorem cards_sub_size {W W' : State} (h : cardsOf W' <+~ cardsOf W) :
    (cardsOf W').length ≤ (cardsOf W).length := h.length_le

private theorem piles_le_cards {W : State} (h : ∀ p ∈ W.1, p ≠ []) :
    W.1.length ≤ (cardsOf W).length := by
  have : W.1.length ≤ W.1.flatten.length := by
    rw [length_flatten]
    obtain ⟨T, F⟩ := W
    simp only at h ⊢
    induction T with
    | nil => rfl
    | cons p T ih =>
      rw [length_cons, map_cons, sum_cons]
      have := length_pos_of_ne_nil (h p (by simp))
      have := ih fun q hq => h q (by simp [hq])
      omega
  simp only [cardsOf, length_append]
  omega

/- Appending one checked record with the right bounds keeps a table bounded. -/
private theorem bounded_snoc {ns : List MNode} (hn : BoundedTable n ns) (r : MNode)
    (hb : nodeB (ns ++ [r]) ns.length = true)
    (hr : (∀ z ∈ nodeCards r, z.1 < 4 ∧ z.2 ≤ n) ∧
      (ndChunk r).length ≤ 4 * n ∧ (cardsOf (ndScratch r)).length ≤ 4 * n ∧
      (ndScratch r).1.length ≤ 4 * n ∧ (cardsOf (ndNext r)).length ≤ 4 * n ∧
      (ndNext r).1.length ≤ 4 * n ∧ ndWidth r ≤ 4 * n ∧ ndCells r ≤ 4 * n ∧ ndTag r ≤ 3 ∧
      ndChild r ≤ ns.length ∧ ndChild' r ≤ ns.length ∧ ndStation r ≤ 4 * n ∧
      ndCut r ≤ 4 * n) :
    BoundedTable n (ns ++ [r]) := by
  obtain ⟨hnb, hns⟩ := hn
  refine ⟨?_, ?_⟩
  · simp only [nodesB, List.all_eq_true, List.mem_range, length_append, length_singleton]
    intro j hj
    rcases Nat.lt_or_ge j ns.length with hj' | hj'
    · rw [nodeB_app hj']
      simp only [nodesB, List.all_eq_true, List.mem_range] at hnb
      exact hnb j hj'
    · have : j = ns.length := by omega
      rw [this]
      exact hb
  · intro r' hr'
    simp only [length_append, length_singleton]
    rcases mem_append.1 hr' with hr' | hr'
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hns r' hr'
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, by omega, by omega, a12, a13⟩
    · rw [mem_singleton.1 hr']
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hr
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, by omega, by omega, a12, a13⟩

private theorem getD_snoc (ns : List MNode) (r : MNode) :
    (ns ++ [r]).getD ns.length default = r := by
  simp only [getD_eq_getElem?_getD, getElem?_append_right le_rfl, Nat.sub_self,
    getElem?_cons_zero, Option.getD_some]

private theorem nodeCards_mem {r : MNode} {z : Card} (h : z ∈ nodeCards r) :
    z ∈ ndChunk r ∨ z ∈ cardsOf (ndScratch r) ∨ z ∈ cardsOf (ndNext r) := by
  simp only [nodeCards, cardsOf, mem_append] at h ⊢
  tauto

set_option hygiene false in
/- Unfold the fields of a freshly built record `r`. -/
local macro "fsimp" : tactic =>
  `(tactic| simp [r, ndTag, ndChild, ndChild', ndStation, ndCut, ndNext, cardsOf])

theorem Certified.cells (h : RecordInput n q c C W) (hc : C.length + W.2.length ≤ c + 1) :
    Certified n q c C W 1 := by
  intro ns hn
  let r : MNode := ((C, W, q, c), (0, 0, 0, 0, 0, ([], [])))
  refine ⟨ns ++ [r], ns.length, prefix_append _ _, bounded_snoc hn r ?_ ?_, by simp,
    by simp, by rw [getD_snoc]⟩
  · rw [nodeB, getD_snoc]
    simp only [r, baseB, ruleB, ndChunk, ndScratch, ndWidth, ndCells, ndTag, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff]
    exact ⟨⟨⟨⟨⟨h.ne, h.chain⟩, h.scratch.width⟩, h.scratch.cells⟩,
      fun p hp => by simpa using h.scratch.piles p hp⟩, hc⟩
  · refine ⟨fun z hz => ?_, h.size, h.scratch.size, ?_, by simp [r, cardsOf], by fsimp,
      h.width, h.cells, by fsimp, by fsimp, by fsimp, by fsimp, by fsimp⟩
    · rcases nodeCards_mem hz with hz | hz | hz
      · exact h.valid z hz
      · exact h.scratch.valid z hz
      · simp [r, cardsOf] at hz
    · exact (piles_le_cards h.scratch.piles).trans h.scratch.size

theorem Certified.scratch (h : RecordInput n q c C W) (hm : Rev (n, q, c, []) W W')
    (h' : Certified n q c C W' d) : Certified n q c C W (d + 1) := by
  intro ns hn
  obtain ⟨ms, k, hp, hm', hl, hk, he⟩ := h' ns hn
  have hfit : Fits (n, q, c, []) W := ⟨h.scratch.width, h.scratch.cells⟩
  have hback : Rev (n, q, c, []) W' W := rev_symm hfit hm
  have hkeep := move_keeps hm.1
  let r : MNode := ((C, W, q, c), (1, k, 0, 0, 0, W'))
  refine ⟨ms ++ [r], ms.length, hp.trans (prefix_append _ _), bounded_snoc hm' r ?_ ?_,
    by simp; omega, by simp, by rw [getD_snoc]⟩
  · rw [nodeB, getD_snoc]
    simp only [r, baseB, ruleB, ndChunk, ndScratch, ndWidth, ndCells, ndTag, ndChild, ndNext,
      Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff]
    refine ⟨⟨⟨⟨⟨h.ne, h.chain⟩, h.scratch.width⟩, h.scratch.cells⟩,
      fun p hp => by simpa using h.scratch.piles p hp⟩, ?_⟩
    refine ⟨⟨⟨hk, mem_succs.2 hm.1⟩, mem_succs.2 hback.1⟩, ?_⟩
    rw [getD_app hk, he]
  · have hsz : (cardsOf W').length ≤ 4 * n := (cards_sub_size hkeep.1).trans h.scratch.size
    have hne := hkeep.2 h.scratch.piles
    refine ⟨fun z hz => ?_, h.size, h.scratch.size, ?_, hsz, ?_, h.width, h.cells,
      by fsimp, by fsimp; omega, by fsimp, by fsimp, by fsimp⟩
    · rcases nodeCards_mem hz with hz | hz | hz
      · exact h.valid z hz
      · exact h.scratch.valid z hz
      · exact h.scratch.valid z (hkeep.1.subset hz)
    · exact (piles_le_cards h.scratch.piles).trans h.scratch.size
    · exact (piles_le_cards hne).trans hsz

theorem Certified.aside (h : RecordInput n (q + 1) c C W) (hl : lp ≤ W.1.length)
    (hw : (asideW W lp).1.length ≤ q) (h' : Certified n q c C (asideW W lp) d) :
    Certified n (q + 1) c C W (d + 1) := by
  intro ns hn
  obtain ⟨ms, k, hp, hm', hlen, hk, he⟩ := h' ns hn
  let r : MNode := ((C, W, q + 1, c), (2, k, 0, lp, 0, ([], [])))
  refine ⟨ms ++ [r], ms.length, hp.trans (prefix_append _ _), bounded_snoc hm' r ?_ ?_,
    by simp; omega, by simp, by rw [getD_snoc]⟩
  · rw [nodeB, getD_snoc]
    simp only [r, baseB, ruleB, ndChunk, ndScratch, ndWidth, ndCells, ndTag, ndChild, ndStation,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.add_sub_cancel]
    refine ⟨⟨⟨⟨⟨h.ne, h.chain⟩, h.scratch.width⟩, h.scratch.cells⟩,
      fun p hp => by simpa using h.scratch.piles p hp⟩, ⟨⟨hk, by omega⟩, ?_⟩⟩
    rw [getD_app hk, he]
  · refine ⟨fun z hz => ?_, h.size, h.scratch.size, ?_, by simp [r, cardsOf], by fsimp,
      h.width, h.cells, by fsimp, by fsimp; omega, by fsimp, ?_, by fsimp⟩
    · rcases nodeCards_mem hz with hz | hz | hz
      · exact h.valid z hz
      · exact h.scratch.valid z hz
      · simp [r, cardsOf] at hz
    · exact (piles_le_cards h.scratch.piles).trans h.scratch.size
    · exact hl.trans ((piles_le_cards h.scratch.piles).trans h.scratch.size)

theorem Certified.split (h : RecordInput n (q + 1) c (D ++ E) W) (hl : lp ≤ W.1.length)
    (hw : (asideW W lp).1.length ≤ q) (hd : D ≠ []) (he : E ≠ [])
    (hs : supB (asideP W lp) (E.headD (0, 0)) = true)
    (hD : Certified n q c D (asideW W lp) d) (hE : Certified n q c E (asideW W lp) f) :
    Certified n (q + 1) c (D ++ E) W (d + f + 1) := by
  intro ns hn
  obtain ⟨ms₁, k₁, hp₁, hm₁, hl₁, hk₁, he₁⟩ := hD ns hn
  obtain ⟨ms₂, k₂, hp₂, hm₂, hl₂, hk₂, he₂⟩ := hE ms₁ hm₁
  have hk₁' : k₁ < ms₂.length := Nat.lt_of_lt_of_le hk₁ hp₂.length_le
  have he₁' : (ms₂.getD k₁ default).1 = (D, asideW W lp, q, c) := by
    obtain ⟨t, rfl⟩ := hp₂
    rw [getD_app hk₁, he₁]
  let r : MNode := ((D ++ E, W, q + 1, c), (3, k₁, k₂, lp, D.length, ([], [])))
  refine ⟨ms₂ ++ [r], ms₂.length, (hp₁.trans hp₂).trans (prefix_append _ _),
    bounded_snoc hm₂ r ?_ ?_, by simp; omega, by simp, by rw [getD_snoc]⟩
  · rw [nodeB, getD_snoc]
    have hD0 : 0 < D.length := length_pos_of_ne_nil hd
    have hE0 : 0 < E.length := length_pos_of_ne_nil he
    have hget : (D ++ E).getD D.length (0, 0) = E.headD (0, 0) := by
      obtain ⟨x, E', rfl⟩ := exists_cons_of_ne_nil he
      simp [getD_eq_getElem?_getD]
    simp only [r, baseB, ruleB, ndChunk, ndScratch, ndWidth, ndCells, ndTag, ndChild, ndChild',
      ndStation, ndCut, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.add_sub_cancel, take_left, drop_left, hget, hs, length_append]
    refine ⟨⟨⟨⟨⟨h.ne, h.chain⟩, h.scratch.width⟩, h.scratch.cells⟩,
      fun p hp => by simpa using h.scratch.piles p hp⟩, ?_⟩
    simp only [getD_app hk₁', getD_app hk₂, he₁', he₂]
    simp [hk₁', hk₂, hD0, hE0, hw]
  · refine ⟨fun z hz => ?_, h.size, h.scratch.size, ?_, by simp [r, cardsOf], by fsimp,
      h.width, h.cells, by fsimp, by fsimp; omega, by fsimp; omega, ?_, ?_⟩
    · rcases nodeCards_mem hz with hz | hz | hz
      · exact h.valid z hz
      · exact h.scratch.valid z hz
      · simp [r, cardsOf] at hz
    · exact (piles_le_cards h.scratch.piles).trans h.scratch.size
    · exact hl.trans ((piles_le_cards h.scratch.piles).trans h.scratch.size)
    · simp only [r, ndCut]
      have := h.size
      simp only [length_append] at this
      omega

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
