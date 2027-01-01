/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellMacroVerify
public import CSLibExt.Complexity.NPComplete.FreeCellTwins
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists

/-!
# Macro steps for reversible FreeCell play

A macro step is a move that keeps the potential, or a certified transfer whose record, with the
names of twin cards forgotten, has a bounded encoding. From states respecting both capacities,
macro steps can be undone and preserve those bounds. They commute with twin exchanges and can
start from any reordering of the source, up to reordering the result (`twin_lift_gen`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding

/- The canonical twin of a card: the suit with its lowest bit cleared (suit `0` for a red card of
the deck, suit `2` for a black one). -/
def forgetCard (x : Card) : Card := (x.1 / 2 * 2, x.2)

/- A state with the names of twin cards forgotten. -/
def geomState (s : State) : State := (s.1.map (List.map forgetCard), s.2.map forgetCard)

/- Apply a map to every card of a justification record. -/
def mapNode (f : Card → Card) (r : MNode) : MNode :=
  (((ndChunk r).map f, ((ndScratch r).1.map (List.map f), (ndScratch r).2.map f), ndWidth r,
    ndCells r), (ndTag r, ndChild r, ndChild' r, ndStation r, ndCut r,
    ((ndNext r).1.map (List.map f), (ndNext r).2.map f)))

/- Apply a map to every card of a step record. -/
def mapStep (f : Card → Card) (e : MStep) : MStep :=
  (stKind e, (stNodes e).map (mapNode f), stRoot e, (stP e).map f, (stQ e).map f,
    (stU e).map (List.map f))

/- All cards listed in a justification record. -/
def nodeCards (r : MNode) : List Card :=
  ndChunk r ++ (ndScratch r).1.flatten ++ (ndScratch r).2 ++ (ndNext r).1.flatten ++ (ndNext r).2

/- All cards listed in a step record. -/
def stepCards (e : MStep) : List Card :=
  (stNodes e).flatMap nodeCards ++ stP e ++ stQ e ++ (stU e).flatten

/- One macro step: a move keeping the potential, or a certified transfer whose record, with twin
names forgotten, has encoding length at most `B`. -/
def MacroRel (i : FreeCellInstance) (B : ℕ) (x y : State) : Prop :=
  Rev i x y ∨ ∃ e : MStep, stKind e ≠ 0 ∧ transferB i x y e = true ∧
    (bitEncode (mapStep forgetCard e)).length ≤ B

/-! ### Fields of renamed records -/

section Fields

variable (f : Card → Card) (r : MNode) (e : MStep)

@[simp] private theorem ndChunk_map : ndChunk (mapNode f r) = (ndChunk r).map f := rfl
@[simp] private theorem ndScratch_map :
    ndScratch (mapNode f r) = ((ndScratch r).1.map (List.map f), (ndScratch r).2.map f) := rfl
@[simp] private theorem ndWidth_map : ndWidth (mapNode f r) = ndWidth r := rfl
@[simp] private theorem ndCells_map : ndCells (mapNode f r) = ndCells r := rfl
@[simp] private theorem ndTag_map : ndTag (mapNode f r) = ndTag r := rfl
@[simp] private theorem ndChild_map : ndChild (mapNode f r) = ndChild r := rfl
@[simp] private theorem ndChild'_map : ndChild' (mapNode f r) = ndChild' r := rfl
@[simp] private theorem ndStation_map : ndStation (mapNode f r) = ndStation r := rfl
@[simp] private theorem ndCut_map : ndCut (mapNode f r) = ndCut r := rfl
@[simp] private theorem ndNext_map :
    ndNext (mapNode f r) = ((ndNext r).1.map (List.map f), (ndNext r).2.map f) := rfl
@[simp] private theorem stKind_map : stKind (mapStep f e) = stKind e := rfl
@[simp] private theorem stNodes_map : stNodes (mapStep f e) = (stNodes e).map (mapNode f) := rfl
@[simp] private theorem stRoot_map : stRoot (mapStep f e) = stRoot e := rfl
@[simp] private theorem stP_map : stP (mapStep f e) = (stP e).map f := rfl
@[simp] private theorem stQ_map : stQ (mapStep f e) = (stQ e).map f := rfl
@[simp] private theorem stU_map : stU (mapStep f e) = (stU e).map (List.map f) := rfl

private theorem mapNode_default : mapNode f default = default := rfl

private theorem getD_mapNode (ns : List MNode) (k : ℕ) :
    (ns.map (mapNode f)).getD k default = mapNode f (ns.getD k default) := by
  rw [← mapNode_default f, getD_map, mapNode_default]

@[simp] private theorem stRec_map : stRec (mapStep f e) = mapNode f (stRec e) :=
  getD_mapNode f _ _

end Fields

/- The same record with its two bases exchanged. -/
private def swapStep (e : MStep) : MStep := (stKind e, stNodes e, stRoot e, stQ e, stP e, stU e)

section Swap

variable (e : MStep)

@[simp] private theorem stKind_swap : stKind (swapStep e) = stKind e := rfl
@[simp] private theorem stNodes_swap : stNodes (swapStep e) = stNodes e := rfl
@[simp] private theorem stRoot_swap : stRoot (swapStep e) = stRoot e := rfl
@[simp] private theorem stP_swap : stP (swapStep e) = stQ e := rfl
@[simp] private theorem stQ_swap : stQ (swapStep e) = stP e := rfl
@[simp] private theorem stU_swap : stU (swapStep e) = stU e := rfl
@[simp] private theorem stRec_swap : stRec (swapStep e) = stRec e := rfl

end Swap

/-! ### Transfers with the potential kept -/

private theorem rev_equiv {i : FreeCellInstance} {a b a' : State} (e : Equiv a a')
    (h : Rev i a b) : ∃ b', Rev i a' b' ∧ Equiv b b' := by
  obtain ⟨b', hb', hm⟩ := move_equiv e h.1
  exact ⟨b', ⟨hm, (pot_equiv hb').symm.trans (h.2.trans (pot_equiv e))⟩, hb'⟩

private theorem rev_reach_equiv {i : FreeCellInstance} {a b : State}
    (h : ReflTransGen (Rev i) a b) :
    ∀ {a'}, Equiv a a' → ∃ b', Equiv b b' ∧ ReflTransGen (Rev i) a' b' := by
  induction h with
  | refl => intro a' e; exact ⟨a', e, .refl⟩
  | tail _ hm ih =>
    intro a' e
    obtain ⟨u, hu, hr⟩ := ih e
    obtain ⟨v, hrv, hv⟩ := rev_equiv hu hm
    exact ⟨v, hv, hr.tail hrv⟩

private theorem root_base {e : MStep} (hn : nodesB (stNodes e) = true)
    (hk : stRoot e < (stNodes e).length) : baseB (stRec e) = true := by
  simp only [nodesB, all_eq_true, mem_range] at hn
  have := hn _ hk
  unfold nodeB at this
  simp only [Bool.and_eq_true] at this
  exact this.1

private theorem transferB_rev {i : FreeCellInstance} {s s' : State} {e : MStep}
    (h : transferB i s s' e = true) : ∃ t, Equiv s' t ∧ ReflTransGen (Rev i) s t := by
  simp only [transferB, Bool.and_eq_true, decide_eq_true_eq, permB_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hk⟩, hP⟩, hQ⟩, hw⟩, hc⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have hb := root_base hn hk
  simp only [baseB, Bool.and_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff,
    decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨hC, hch⟩, hwq⟩, hwc⟩, -⟩ := hb
  obtain ⟨t, ht, he⟩ := nodesB_sound hn i _ hk (stP e) (stQ e) (stU e) (by omega) hwq hwc hc hC
    (nm_append_run hch hP) (nm_append_run hch hQ)
  have hs : Equiv s (transferState (stP e ++ ndChunk (stRec e)) (stQ e) (stU e)
      (ndScratch (stRec e))) := ⟨h1, h2⟩
  obtain ⟨t', ht', hr⟩ := rev_reach_equiv ht hs.symm
  have hs' : Equiv s' (transferState (stP e) (stQ e ++ ndChunk (stRec e)) (stU e)
      (ndScratch (stRec e))) := ⟨h3, h4⟩
  exact ⟨t', hs'.trans (he.trans ht'), hr⟩

private theorem transferState_swap (A B : List Card) (U : List (List Card)) (W : State) :
    (transferState A B U W).1 ~ (transferState B A U W).1 :=
  (perm_append_comm.append_right U).append_right W.1

private theorem slot_length (p : List Card) : (slot p).length ≤ 1 := by
  unfold slot; split_ifs <;> simp

/-! ### Undoing, bounds, reordering -/

theorem macroRel_symm {i : FreeCellInstance} {B : ℕ} {x y : State} (hx : Fits i x)
    (h : MacroRel i B x y) : MacroRel i B y x := by
  rcases h with h | ⟨e, hk, ht, hb⟩
  · exact .inl (rev_symm hx h)
  · refine .inr ⟨swapStep e, hk, ?_, le_trans (le_of_eq ?_) hb⟩
    · unfold transferB at ht ⊢
      simp only [Bool.and_eq_true] at ht ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hr⟩, hP⟩, hQ⟩, hw⟩, hcl⟩, h1⟩, h2⟩, h3⟩, h4⟩ := ht
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hr⟩, hQ⟩, hP⟩, hw⟩, hcl⟩, ?_⟩, h4⟩, ?_⟩, h2⟩
      · rw [permB_iff] at h3 ⊢
        exact h3.trans (transferState_swap _ _ _ _)
      · rw [permB_iff] at h1 ⊢
        exact h1.trans (transferState_swap _ _ _ _)
    · simp only [mapStep, stKind_swap, stNodes_swap, stRoot_swap, stP_swap, stQ_swap, stU_swap,
        PolyRaw.length_encode_prod]
      omega

theorem macroRel_fits {i : FreeCellInstance} {B : ℕ} {x y : State} (hx : Fits i x)
    (h : MacroRel i B x y) : Fits i y := by
  rcases h with h | ⟨e, -, ht, -⟩
  · exact fits_move hx h.1
  · simp only [transferB, Bool.and_eq_true, decide_eq_true_eq, permB_iff] at ht
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hk⟩, -⟩, -⟩, hw⟩, hc⟩, -⟩, -⟩, h3⟩, h4⟩ := ht
    have hb := root_base hn hk
    simp only [baseB, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨-, -⟩, hwq⟩, hwc⟩, -⟩ := hb
    refine ⟨?_, ?_⟩
    · rw [h3.length_eq]
      simp only [transferState, length_append]
      have := slot_length (stP e)
      have := slot_length (stQ e ++ ndChunk (stRec e))
      omega
    · rw [h4.length_eq]
      omega

theorem macroRel_equiv {i : FreeCellInstance} {B : ℕ} {x x' y : State} (e : Equiv x x')
    (h : MacroRel i B x y) : ∃ y', MacroRel i B x' y' ∧ Equiv y y' := by
  rcases h with h | ⟨r, hk, ht, hb⟩
  · obtain ⟨y', h', hy⟩ := rev_equiv e h
    exact ⟨y', .inl h', hy⟩
  · refine ⟨y, .inr ⟨r, hk, ?_, hb⟩, ⟨.refl _, .refl _⟩⟩
    simp only [transferB, Bool.and_eq_true, decide_eq_true_eq, permB_iff] at ht ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hr⟩, hP⟩, hQ⟩, hw⟩, hcl⟩, h1⟩, h2⟩, h3⟩, h4⟩ := ht
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hr⟩, hP⟩, hQ⟩, hw⟩, hcl⟩, e.1.symm.trans h1⟩, e.2.symm.trans h2⟩, h3⟩, h4⟩

/- A macro step is realised by moves that keep the potential, up to the order of piles and
cells. -/
theorem macroRel_rev {i : FreeCellInstance} {B : ℕ} {x y : State} (h : MacroRel i B x y) :
    ∃ t, Equiv y t ∧ ReflTransGen (Rev i) x t := by
  rcases h with h | ⟨e, -, ht, -⟩
  · exact ⟨y, ⟨.refl _, .refl _⟩, .single h⟩
  · exact transferB_rev ht

/-! ### Exchanging twin names -/

section Flip

variable {n : ℕ} (g : Bool × Fin n → Bool)

private theorem flip_red (x : Card) : decide ((flipCard n g x).1 < 2) = decide (x.1 < 2) := by
  have h (a : ℕ) : a ^^^ 1 < 2 ↔ a < 2 := by
    have aux (b : ℕ) (hb : b < 2) : b ^^^ 1 < 2 := Nat.xor_lt_two_pow (n := 1) hb (by decide)
    exact ⟨fun hb => by simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using aux _ hb,
      aux a⟩
  unfold flipCard; split_ifs <;> simp [h]

private theorem flip_val (x : Card) : (flipCard n g x).2 = x.2 := by
  unfold flipCard; split_ifs <;> rfl

private theorem flip_zero : flipCard n g (0, 0) = (0, 0) := by
  unfold flipCard; simp

private theorem forget_flip (x : Card) : forgetCard (flipCard n g x) = forgetCard x := by
  unfold forgetCard flipCard
  split_ifs
  · simp [Nat.xor_div_two]
  · rfl
  · rfl

private theorem headD_map_flip (l : List Card) :
    (l.map (flipCard n g)).headD (0, 0) = flipCard n g (l.headD (0, 0)) := by
  cases l with
  | nil => simp [flip_zero]
  | cons a l => rfl

private theorem getD_map_flip (l : List Card) (k : ℕ) :
    (l.map (flipCard n g)).getD k (0, 0) = flipCard n g (l.getD k (0, 0)) := by
  calc (l.map (flipCard n g)).getD k (0, 0)
        = (l.map (flipCard n g)).getD k (flipCard n g (0, 0)) := by rw [flip_zero]
    _ = flipCard n g (l.getD k (0, 0)) := getD_map ..

private theorem matchB_flip (x : Card) (p : List Card) :
    matchB (flipCard n g x) (p.map (flipCard n g)) = matchB x p := by
  unfold matchB
  rw [← map_reverse, headD_map_flip, flip_red, flip_red, flip_val, flip_val]
  simp

private theorem chainB_flip (C : List Card) : chainB (C.map (flipCard n g)) = chainB C := by
  unfold chainB
  rw [← map_tail, zip_map, all_map]
  congr 1
  funext p
  simpa using matchB_flip g p.2 [p.1]

private theorem supB_flip (P : List Card) (x : Card) :
    supB (P.map (flipCard n g)) (flipCard n g x) = supB P x := by
  simp only [supB, isEmpty_map, matchB_flip]

private theorem slot_flip (p : List Card) :
    slot (p.map (flipCard n g)) = (slot p).map (List.map (flipCard n g)) := by
  unfold slot
  by_cases hp : p = [] <;> simp [hp]

private theorem asideP_flip (W : State) (lp : ℕ) :
    asideP (flipState n g W) lp = (asideP W lp).map (flipCard n g) := by
  unfold asideP flipState
  simp only [length_map]
  split_ifs with h
  · rw [getD_eq_getElem _ _ (by simpa using h), getD_eq_getElem _ _ h, getElem_map]
  · rfl

private theorem asideW_flip (W : State) (lp : ℕ) :
    asideW (flipState n g W) lp = flipState n g (asideW W lp) := by
  unfold asideW flipState
  simp only [length_map]
  split_ifs <;> simp [map_take, map_drop]

end Flip

private theorem rev_succs_flip {i : FreeCellInstance} (g : Bool × Fin i.1 → Bool) {q c : ℕ}
    {W W' : State} (h1 : W' ∈ succs q c W) (h2 : W ∈ succs q c W') :
    flipState i.1 g W' ∈ succs q c (flipState i.1 g W) := by
  have m1 := (mem_succs (i := (i.1, q, c, []))).1 h1
  have m2 := (mem_succs (i := (i.1, q, c, []))).1 h2
  have hr : Rev (i.1, q, c, []) W W' := ⟨m1, le_antisymm (pot_move m1) (pot_move m2)⟩
  exact (mem_succs (i := (i.1, q, c, []))).2 (rev_flip (i := (i.1, q, c, [])) g hr).1

private theorem nodeB_flip {i : FreeCellInstance} (g : Bool × Fin i.1 → Bool) {ns : List MNode}
    {k : ℕ} (h : nodeB ns k = true) :
    nodeB (ns.map (mapNode (flipCard i.1 g))) k = true := by
  unfold nodeB at h ⊢
  rw [getD_mapNode]
  generalize hr : ns.getD k default = r at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨hb, hru⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [baseB, ndChunk_map, ndScratch_map, ndWidth_map, ndCells_map, Bool.and_eq_true,
      isEmpty_map, chainB_flip, length_map, all_map, decide_eq_true_eq] at hb ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩
    simpa [Function.comp_def] using h5
  · unfold ruleB at hru ⊢
    simp only [ndTag_map]
    split_ifs at hru with h0 h1 h2
    · simp only [h0, ↓reduceIte]
      simpa only [ndChunk_map, ndScratch_map, ndCells_map, length_map] using hru
    · simp only [h0, ↓reduceIte]
      simp only [h1, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hru ⊢
      obtain ⟨⟨⟨ha, hf⟩, hbk⟩, he⟩ := hru
      simp only [ndChild_map, ndNext_map, ndScratch_map, ndWidth_map, ndCells_map, ndChunk_map]
      refine ⟨⟨⟨ha, rev_succs_flip g hf hbk⟩, rev_succs_flip g hbk hf⟩, ?_⟩
      rw [getD_mapNode, show ns.getD (ndChild r) default = ((ndChunk r, ndNext r, ndWidth r,
        ndCells r), (ns.getD (ndChild r) default).2) from Prod.ext he rfl]
      rfl
    · simp only [h0, h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hru ⊢
      obtain ⟨⟨ha, hw⟩, he⟩ := hru
      simp only [ndChild_map, ndScratch_map, ndWidth_map, ndCells_map, ndChunk_map, ndStation_map]
      have hW := asideW_flip g (ndScratch r) (ndStation r)
      simp only [flipState] at hW
      rw [hW]
      refine ⟨⟨ha, by simpa using hw⟩, ?_⟩
      rw [getD_mapNode, show ns.getD (ndChild r) default = ((ndChunk r, asideW (ndScratch r)
        (ndStation r), ndWidth r - 1, ndCells r), (ns.getD (ndChild r) default).2) from
        Prod.ext he rfl]
      rfl
    · simp only [h0, h1, h2, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hru ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨ha, hd⟩, hw⟩, hsp⟩, hsl⟩, hL⟩, hea⟩, hed⟩ := hru
      simp only [ndChild_map, ndChild'_map, ndScratch_map, ndWidth_map, ndCells_map, ndChunk_map,
        ndStation_map, ndCut_map]
      have hW := asideW_flip g (ndScratch r) (ndStation r)
      have hP := asideP_flip g (ndScratch r) (ndStation r)
      simp only [flipState] at hW hP
      rw [hW, hP, getD_map_flip, supB_flip]
      refine ⟨⟨⟨⟨⟨⟨⟨ha, hd⟩, by simpa using hw⟩, hsp⟩, by simpa using hsl⟩, hL⟩, ?_⟩, ?_⟩
      · rw [getD_mapNode, show ns.getD (ndChild r) default = (((ndChunk r).take (ndCut r),
          asideW (ndScratch r) (ndStation r), ndWidth r - 1, ndCells r),
          (ns.getD (ndChild r) default).2) from Prod.ext hea rfl]
        simp [mapNode, ndChunk, ndScratch, ndWidth, ndCells, map_take]
      · rw [getD_mapNode, show ns.getD (ndChild' r) default = (((ndChunk r).drop (ndCut r),
          asideW (ndScratch r) (ndStation r), ndWidth r - 1, ndCells r),
          (ns.getD (ndChild' r) default).2) from Prod.ext hed rfl]
        simp [mapNode, ndChunk, ndScratch, ndWidth, ndCells, map_drop]

private theorem nodesB_flip {i : FreeCellInstance} (g : Bool × Fin i.1 → Bool) {ns : List MNode}
    (h : nodesB ns = true) : nodesB (ns.map (mapNode (flipCard i.1 g))) = true := by
  simp only [nodesB, all_eq_true, mem_range, length_map] at h ⊢
  exact fun k hk => nodeB_flip g (h k hk)

private theorem transferState_flip {n : ℕ} (g : Bool × Fin n → Bool) (P Q : List Card)
    (U : List (List Card)) (W : State) :
    (transferState (P.map (flipCard n g)) (Q.map (flipCard n g)) (U.map (List.map (flipCard n g)))
      (flipState n g W)).1 = (transferState P Q U W).1.map (List.map (flipCard n g)) := by
  simp [transferState, slot_flip, flipState]

private theorem transferB_flip {i : FreeCellInstance} (g : Bool × Fin i.1 → Bool)
    {x y : State} {e : MStep} (h : transferB i x y e = true) :
    transferB i (flipState i.1 g x) (flipState i.1 g y) (mapStep (flipCard i.1 g) e) = true := by
  simp only [transferB, Bool.and_eq_true, decide_eq_true_eq, permB_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hk⟩, hP⟩, hQ⟩, hw⟩, hc⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  simp only [transferB, Bool.and_eq_true, decide_eq_true_eq, permB_iff, stNodes_map, stRoot_map,
    stP_map, stQ_map, stU_map, stRec_map, ndChunk_map, ndScratch_map, ndWidth_map, ndCells_map,
    length_map]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨nodesB_flip g hn, hk⟩, ?_⟩, ?_⟩, hw⟩, hc⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [headD_map_flip, supB_flip]; exact hP
  · rw [headD_map_flip, supB_flip]; exact hQ
  · have := transferState_flip g (stP e ++ ndChunk (stRec e)) (stQ e) (stU e) (ndScratch (stRec e))
    simp only [map_append, flipState] at this
    rw [this]
    exact h1.map _
  · exact h2.map _
  · have := transferState_flip g (stP e) (stQ e ++ ndChunk (stRec e)) (stU e) (ndScratch (stRec e))
    simp only [map_append, flipState] at this
    rw [this]
    exact h3.map _
  · exact h4.map _

private theorem mapNode_comp (f g : Card → Card) (r : MNode) :
    mapNode f (mapNode g r) = mapNode (f ∘ g) r := by
  simp [mapNode, ndChunk, ndScratch, ndWidth, ndCells, ndTag, ndChild, ndChild', ndStation, ndCut,
    ndNext, Function.comp_def]

private theorem mapStep_comp (f g : Card → Card) (e : MStep) :
    mapStep f (mapStep g e) = mapStep (f ∘ g) e := by
  simp [mapStep, stKind, stNodes, stRoot, stP, stQ, stU, List.map_map, mapNode_comp,
    Function.comp_def]

theorem macroRel_flip {i : FreeCellInstance} {B : ℕ} (g : Bool × Fin i.1 → Bool) {x y : State}
    (h : MacroRel i B x y) : MacroRel i B (flipState i.1 g x) (flipState i.1 g y) := by
  rcases h with h | ⟨e, hk, ht, hb⟩
  · exact .inl (rev_flip g h)
  · refine .inr ⟨mapStep (flipCard i.1 g) e, hk, transferB_flip g ht, ?_⟩
    rw [mapStep_comp, show forgetCard ∘ flipCard i.1 g = forgetCard from funext (forget_flip g)]
    exact hb

/-! ### Encodings with twin names forgotten -/

private theorem len_prod {β γ β' γ' : Type} [BitstringEncoding β] [BitstringEncoding γ]
    [BitstringEncoding β'] [BitstringEncoding γ'] {a : β} {b : γ} {a' : β'} {b' : γ'}
    (ha : (bitEncode a).length ≤ 3 * (bitEncode a').length)
    (hb : (bitEncode b).length ≤ 3 * (bitEncode b').length) :
    (bitEncode (a, b)).length ≤ 3 * (bitEncode (a', b')).length := by
  rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
  dsimp only
  omega

private theorem len_list {β β' : Type} [BitstringEncoding β] [BitstringEncoding β']
    (f : β → β') : ∀ {l : List β},
      (∀ x ∈ l, (bitEncode x).length ≤ 3 * (bitEncode (f x)).length) →
      (bitEncode l).length ≤ 3 * (bitEncode (l.map f)).length
  | [], _ => by simp [PolyRaw.encode_nil]
  | x :: l, h => by
    have h1 := h x mem_cons_self
    have h2 := len_list f (l := l) fun y hy => h y (mem_cons_of_mem _ hy)
    rw [map_cons, PolyRaw.encode_cons, PolyRaw.encode_cons, length_append, length_append,
      length_delimit, length_delimit]
    omega

private theorem len_nat (a : ℕ) : (bitEncode a).length ≤ 3 * (bitEncode a).length := by omega

private theorem len_card (x : Card) :
    (bitEncode x).length ≤ 3 * (bitEncode (forgetCard x)).length := by
  obtain ⟨a, v⟩ := x
  rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
  simp only [forgetCard, BinaryNatEncoding.length_bitEncode]
  have hs : a.size ≤ (a / 2 * 2).size + 1 := by
    have h1 := Nat.lt_size_self (a / 2 * 2)
    have h2 : a ≤ a / 2 * 2 + 1 := by omega
    refine Nat.size_le.2 ?_
    rw [pow_succ]
    omega
  omega

private theorem len_cards (l : List Card) :
    (bitEncode l).length ≤ 3 * (bitEncode (l.map forgetCard)).length :=
  len_list forgetCard fun x _ => len_card x

private theorem len_state (W : State) :
    (bitEncode W).length ≤
      3 * (bitEncode ((W.1.map (List.map forgetCard), W.2.map forgetCard) : State)).length :=
  len_prod (len_list _ fun p _ => len_cards p) (len_cards _)

private theorem len_node (r : MNode) :
    (bitEncode r).length ≤ 3 * (bitEncode (mapNode forgetCard r)).length := by
  obtain ⟨⟨C, W, q, c⟩, ⟨t, a, d, lp, sp, W'⟩⟩ := r
  exact len_prod (len_prod (len_cards C) (len_prod (len_state W) (len_prod (len_nat q)
    (len_nat c)))) (len_prod (len_nat t) (len_prod (len_nat a) (len_prod (len_nat d)
      (len_prod (len_nat lp) (len_prod (len_nat sp) (len_state W'))))))

/- The encoding of a step record is bounded by a fixed polynomial in the encoding of the record
with twin names forgotten. -/
theorem encode_step_le : ∃ P : Polynomial ℕ, ∀ e : MStep,
    (bitEncode e).length ≤ P.eval (bitEncode (mapStep forgetCard e)).length := by
  refine ⟨3 * Polynomial.X, fun e => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  obtain ⟨k, ns, r, P, Q, U⟩ := e
  exact len_prod (len_nat k) (len_prod (len_list _ fun x _ => len_node x) (len_prod (len_nat r)
    (len_prod (len_cards P) (len_prod (len_cards Q) (len_list _ fun p _ => len_cards p)))))

-- Align the underlying occurrences, not just their images under the forgetful map.
private theorem fibre_align {α β : Type} {f : α → β} {l r : List α} (h : l.map f ~ r.map f) :
    ∃ r', l.map f = r'.map f ∧ r' ~ r := by
  change Relation.Comp (fun a b => a = map f b) List.Perm (l.map f) r
  rwa [eq_map_comp_perm]

private theorem fibre_piles {l r : List (List Card)} (hs : l.map length = r.map length)
    (hf : l.flatten = r.flatten) : l = r := by
  induction l generalizing r with
  | nil => simpa using hs.symm
  | cons a l ih =>
    rcases r with _ | ⟨b, r⟩
    · simp at hs
    simp only [map_cons, cons.injEq] at hs
    simp only [flatten_cons] at hf
    obtain ⟨hab, htail⟩ := List.append_inj hf hs.1
    rw [hab, ih hs.2 htail]

-- Every pair of aligned cards has the same rank and colour. Among the pairs at one
-- rank and colour, a changed pair rules out a fixed pair: the two would share a card
-- in one of the two lists. Thus one bit suffices for all occurrences in that fibre.
private theorem fibre_mask {n : ℕ} {l r : List Card} (hl : l.Nodup) (hr : r.Nodup)
    (hv : ∀ z ∈ l, z.1 < 4 ∧ 1 ≤ z.2 ∧ z.2 ≤ n)
    (hg : l.map forgetCard = r.map forgetCard) :
    ∃ g : Bool × Fin n → Bool, l = r.map (flipCard n g) := by
  classical
  let pairs := l.zip r
  have hlen : l.length = r.length := by simpa using congrArg List.length hg
  have hx : pairs.map Prod.fst = l := map_fst_zip hlen.le
  have hy : pairs.map Prod.snd = r := map_snd_zip hlen.ge
  have hx' : (pairs.map Prod.fst).Nodup := hx.symm ▸ hl
  have hy' : (pairs.map Prod.snd).Nodup := hy.symm ▸ hr
  have hnd : pairs.Nodup := Nodup.of_map _ hx'
  have inj₁ := (nodup_map_iff_inj_on hnd).1 hx'
  have inj₂ := (nodup_map_iff_inj_on hnd).1 hy'
  have aligned : ∀ p ∈ pairs, forgetCard p.1 = forgetCard p.2 := by
    rw [← hx, ← hy, List.map_map, List.map_map, map_inj_left] at hg
    exact hg
  let g : Bool × Fin n → Bool := fun k => decide (∃ p ∈ pairs, p.1 ≠ p.2 ∧
    decide (p.2.1 < 2) = k.1 ∧ p.2.2 = k.2.val + 1)
  refine ⟨g, ?_⟩
  rw [← hx, ← hy, List.map_map]
  apply map_congr_left
  rintro ⟨⟨a, v⟩, ⟨b, w⟩⟩ hp
  have ha := hv (a, v) (by rw [← hx]; exact mem_map.2 ⟨_, hp, rfl⟩)
  have he := aligned _ hp
  simp only [forgetCard, Prod.mk.injEq] at he
  obtain ⟨hcol, rfl⟩ := he
  simp only at ha
  have hvn : 1 ≤ v ∧ v ≤ n := ha.2
  have bit : g (decide (b < 2), ⟨v - 1, by omega⟩) = true ↔ a ≠ b := by
    simp only [g, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨c, z⟩, ⟨d, t⟩⟩, hq, hne, hk, ht⟩ hab
      have eq := aligned _ hq
      have hc := hv (c, z) (by rw [← hx]; exact mem_map.2 ⟨_, hq, rfl⟩)
      have ne₁ : (c, z) ≠ (a, v) := fun h => hne (by rw [inj₁ _ hq _ hp h, hab])
      have ne₂ : (d, t) ≠ (b, v) := fun h => hne (by rw [inj₂ _ hq _ hp h, hab])
      simp only [forgetCard, Prod.mk.injEq, ne_eq, decide_eq_decide] at eq hne hk ht ne₁ ne₂ hc
      omega
    · exact fun hab => ⟨_, hp, fun h => hab (congrArg Prod.fst h), rfl, by simp; omega⟩
  simp only [Function.comp_apply, flipCard, hvn, bit]
  by_cases hab : a = b
  · simp [hab]
  · have hxor : b ^^^ 1 = a := by
      have hdiv : (b ^^^ 1) / 2 = b / 2 := by rw [Nat.xor_div_two]; simp
      have hne : b ^^^ 1 ≠ b := by
        intro eq
        have := congrArg (fun s => b ^^^ s) eq
        simp [← Nat.xor_assoc] at this
      omega
    simp [hab, hxor]

/- **Twin fibres.** Two states with the same cards, without repetitions, with suits below `4`
and values in `1, …, n`, whose twin-forgetting images agree up to order, differ by an exchange of
twin names up to order. -/
theorem geom_fibre {n : ℕ} {x y : State} (hc : cardsOf x ~ cardsOf y) (hnd : (cardsOf x).Nodup)
    (hv : ∀ z ∈ cardsOf x, z.1 < 4 ∧ 1 ≤ z.2 ∧ z.2 ≤ n) (hg : Equiv (geomState x) (geomState y)) :
    ∃ g : Bool × Fin n → Bool, Equiv x (flipState n g y) := by
  obtain ⟨T, hT, pT⟩ := fibre_align (f := List.map forgetCard) hg.1
  obtain ⟨F, hF, pF⟩ := fibre_align (f := forgetCard) hg.2
  have he : cardsOf x ~ T.flatten ++ F := hc.trans (pT.flatten.append pF).symm
  have hmap : (cardsOf x).map forgetCard = (T.flatten ++ F).map forgetCard := by
    simp only [cardsOf, map_append, map_flatten, hT, hF]
  obtain ⟨g, h⟩ := fibre_mask hnd (he.nodup_iff.1 hnd) hv hmap
  rw [cardsOf, map_append, map_flatten] at h
  have shape : x.1.map length = (T.map (List.map (flipCard n g))).map length := by
    simpa only [List.map_map, Function.comp_def, length_map] using congrArg (List.map length) hT
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [length_flatten, length_flatten, shape])
  refine ⟨g, ?_⟩
  unfold Equiv flipState
  simp only [fibre_piles shape h₁, h₂]
  exact ⟨pT.map _, pF.map _⟩

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
