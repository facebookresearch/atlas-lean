/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellTransfer
public import CSLibExt.Complexity.NPComplete.FreeCellVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Computability.TuringMachine.Composition

/-!
# GENERALIZED FREECELL: checking plans with certified transfers

A macro plan lists states, and each step between two consecutive states is either one move (a step
record of kind `0`) or a certified transfer: a run of named cards moved as a unit from one pile onto
another, justified by a list of records checked one by one. A record either parks all but the
bottom card of the run in vacant cells, or makes and undoes one move confined to the scratch piles
and cells, or sets a scratch pile aside, or splits the run at a station pile; its other records come
earlier in the list. A valid record list gives a `Transfer` for each record, and a valid macro plan
therefore gives a plan.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation

/- A justification record `((C, W, q, c), (tag, a, d, lp, sp, W'))` for the run `C` with scratch
state `W`, `q` scratch positions and `c` cells. -/
abbrev MNode := (List Card × State × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × State)

/- A step record `(kind, nodes, k, P, Q, U)`: kind `0` is one move, checked directly (the other
fields are then ignored); otherwise record `k` of `nodes` moves its run from base `P` onto base `Q`
beside the untouched piles `U`. -/
abbrev MStep := ℕ × List MNode × ℕ × List Card × List Card × List (List Card)

/- A macro plan: its states and one step record for each pair of consecutive states. -/
abbrev MCert := List State × List MStep

abbrev ndChunk (r : MNode) : List Card := r.1.1
abbrev ndScratch (r : MNode) : State := r.1.2.1
abbrev ndWidth (r : MNode) : ℕ := r.1.2.2.1
abbrev ndCells (r : MNode) : ℕ := r.1.2.2.2
abbrev ndTag (r : MNode) : ℕ := r.2.1
abbrev ndChild (r : MNode) : ℕ := r.2.2.1
abbrev ndChild' (r : MNode) : ℕ := r.2.2.2.1
abbrev ndStation (r : MNode) : ℕ := r.2.2.2.2.1
abbrev ndCut (r : MNode) : ℕ := r.2.2.2.2.2.1
abbrev ndNext (r : MNode) : State := r.2.2.2.2.2.2

abbrev stKind (e : MStep) : ℕ := e.1
abbrev stNodes (e : MStep) : List MNode := e.2.1
abbrev stRoot (e : MStep) : ℕ := e.2.2.1
abbrev stP (e : MStep) : List Card := e.2.2.2.1
abbrev stQ (e : MStep) : List Card := e.2.2.2.2.1
abbrev stU (e : MStep) : List (List Card) := e.2.2.2.2.2
abbrev stRec (e : MStep) : MNode := (stNodes e).getD (stRoot e) default

/-! ### The checks -/

/- Each card of a run, listed from the bottom, matches the card just below it (only adjacent pairs
are checked). -/
def chainB (C : List Card) : Bool := (C.zip C.tail).all fun p => matchB p.2 [p.1]

/- A base is empty or its top card accepts `x`. -/
def supB (P : List Card) (x : Card) : Bool := P.isEmpty || matchB x P

/- Equality up to order, by counting each entry. -/
def permB {α : Type} [DecidableEq α] (l l' : List α) : Bool :=
  decide (l.length = l'.length) && (l ++ l').all fun x =>
    decide ((l.filter fun y => decide (y = x)).length = (l'.filter fun y => decide (y = x)).length)

/- The scratch pile at index `lp`, or `[]` for an unused slot beyond the list. -/
def asideP (W : State) (lp : ℕ) : List Card := if lp < W.1.length then W.1.getD lp [] else []

/- The scratch state left when the pile at position `lp` is set aside. -/
def asideW (W : State) (lp : ℕ) : State :=
  if lp < W.1.length then (W.1.take lp ++ W.1.drop (lp + 1), W.2) else W

/- The checks common to all records. -/
def baseB (r : MNode) : Bool :=
  !(ndChunk r).isEmpty && chainB (ndChunk r) && decide ((ndScratch r).1.length ≤ ndWidth r) &&
    decide ((ndScratch r).2.length ≤ ndCells r) && (ndScratch r).1.all fun p => !p.isEmpty

/- The check of the justification of record `r` at position `k` of `ns`. -/
def ruleB (ns : List MNode) (k : ℕ) (r : MNode) : Bool :=
  if ndTag r = 0 then decide ((ndChunk r).length + (ndScratch r).2.length ≤ ndCells r + 1)
  else if ndTag r = 1 then
    decide (ndChild r < k) && decide (ndNext r ∈ succs (ndWidth r) (ndCells r) (ndScratch r)) &&
      decide (ndScratch r ∈ succs (ndWidth r) (ndCells r) (ndNext r)) &&
      decide ((ns.getD (ndChild r) default).1 = (ndChunk r, ndNext r, ndWidth r, ndCells r))
  else if ndTag r = 2 then
    decide (ndChild r < k) &&
      decide ((asideW (ndScratch r) (ndStation r)).1.length + 1 ≤ ndWidth r) &&
      decide ((ns.getD (ndChild r) default).1 =
        (ndChunk r, asideW (ndScratch r) (ndStation r), ndWidth r - 1, ndCells r))
  else
    decide (ndChild r < k) && decide (ndChild' r < k) &&
      decide ((asideW (ndScratch r) (ndStation r)).1.length + 1 ≤ ndWidth r) &&
      decide (0 < ndCut r) && decide (ndCut r < (ndChunk r).length) &&
      supB (asideP (ndScratch r) (ndStation r)) ((ndChunk r).getD (ndCut r) (0, 0)) &&
      decide ((ns.getD (ndChild r) default).1 = ((ndChunk r).take (ndCut r),
        asideW (ndScratch r) (ndStation r), ndWidth r - 1, ndCells r)) &&
      decide ((ns.getD (ndChild' r) default).1 = ((ndChunk r).drop (ndCut r),
        asideW (ndScratch r) (ndStation r), ndWidth r - 1, ndCells r))

/- The check of record `k` of `ns`. -/
def nodeB (ns : List MNode) (k : ℕ) : Bool :=
  baseB (ns.getD k default) && ruleB ns k (ns.getD k default)

/- The check of all records of `ns`. -/
def nodesB (ns : List MNode) : Bool := (List.range ns.length).all (nodeB ns)

/- The check of a certified transfer from `s` to `s'`. -/
def transferB (i : FreeCellInstance) (s s' : State) (e : MStep) : Bool :=
  nodesB (stNodes e) && decide (stRoot e < (stNodes e).length) &&
    supB (stP e) ((ndChunk (stRec e)).headD (0, 0)) &&
    supB (stQ e) ((ndChunk (stRec e)).headD (0, 0)) &&
    decide ((stU e).length + 2 + ndWidth (stRec e) ≤ i.2.1) &&
    decide (ndCells (stRec e) ≤ i.2.2.1) &&
    permB s.1
      (transferState (stP e ++ ndChunk (stRec e)) (stQ e) (stU e) (ndScratch (stRec e))).1 &&
    permB s.2 (ndScratch (stRec e)).2 &&
    permB s'.1
      (transferState (stP e) (stQ e ++ ndChunk (stRec e)) (stU e) (ndScratch (stRec e))).1 &&
    permB s'.2 (ndScratch (stRec e)).2

/- The check of one step from `s` to `s'`. -/
def stepB (i : FreeCellInstance) (s s' : State) (e : MStep) : Bool :=
  if stKind e = 0 then decide (s' ∈ succs i.2.1 i.2.2.1 s) else transferB i s s' e

/- The check of a macro plan. -/
def macroPlanB (i : FreeCellInstance) (m : MCert) : Bool :=
  !m.1.isEmpty && decide (m.1.headD ([], []) = (i.2.2.2, [])) &&
    decide (m.1.reverse.headD ([], []) = ([], [])) && decide (m.2.length + 1 = m.1.length) &&
    ((m.1.zip m.1.tail).zip m.2).all fun p => stepB i p.1.1 p.1.2 p.2

/-! ### What the checks mean -/

theorem permB_iff {α : Type} [DecidableEq α] (l l' : List α) : permB l l' = true ↔ l ~ l' := by
  constructor
  · intro h
    simp only [permB, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at h
    rw [perm_iff_count]
    intro x
    by_cases hx : x ∈ l ++ l'
    · have := h.2 x hx
      rw [count_eq_length_filter, count_eq_length_filter]
      exact this
    · rw [mem_append, not_or] at hx
      rw [count_eq_zero_of_not_mem hx.1, count_eq_zero_of_not_mem hx.2]
  · intro h
    simp only [permB, Bool.and_eq_true, decide_eq_true_eq, all_eq_true]
    exact ⟨h.length_eq, fun x _ => (h.filter _).length_eq⟩

theorem supB_iff (P : List Card) (x : Card) : supB P x = true ↔ P = [] ∨ Matches x P := by
  simp only [supB, Bool.or_eq_true, List.isEmpty_iff, matchB_iff]

private theorem matches_singleton (x y : Card) : Matches x [y] ↔ MatchPair x y := by
  constructor
  · rintro ⟨b, y', he, h1, h2⟩
    obtain ⟨-, rfl⟩ := append_singleton_inj.1 (show b ++ [y'] = [] ++ [y] from he.symm)
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨[], y, rfl, h1, h2⟩

theorem chainB_iff (C : List Card) :
    chainB C = true ↔ C.IsChain (fun y x => MatchPair x y) := by
  rw [chainB, all_eq_true, isChain_iff_zip]
  simp only [matchB_iff, matches_singleton]

private theorem nm_eq_zero_of_chain :
    ∀ l : List Card, l.IsChain (fun y x => MatchPair x y) → nm l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | y :: x :: l, h => by
    obtain ⟨hxy, h'⟩ := isChain_cons_cons.1 h
    simp only [nm, hxy, ↓reduceIte, nm_eq_zero_of_chain (x :: l) h']

private theorem nm_append_cons : ∀ (P : List Card) (x : Card) (l : List Card),
    nm (P ++ x :: l) = nm (P ++ [x]) + nm (x :: l)
  | [], x, l => by simp [nm]
  | [a], x, l => by simp [nm]
  | a :: b :: P, x, l => by
    have := nm_append_cons (b :: P) x l
    simp only [cons_append] at this ⊢
    simp only [nm] at this ⊢
    omega

/- A checked run with a supporting base adds no mismatch. -/
theorem nm_append_run {P C : List Card} (hC : chainB C = true)
    (hP : supB P (C.headD (0, 0)) = true) : nm (P ++ C) = nm P := by
  rcases C with _ | ⟨x, l⟩
  · simp
  · rw [nm_append_cons, nm_eq_zero_of_chain _ ((chainB_iff _).1 hC), Nat.add_zero]
    rcases (supB_iff _ _).1 hP with rfl | hm
    · rfl
    · exact nm_concat_match hm

theorem aside_spec {W : State} (hW : ∀ p ∈ W.1, p ≠ []) (lp : ℕ) :
    Equiv W (slot (asideP W lp) ++ (asideW W lp).1, (asideW W lp).2) := by
  unfold asideP asideW
  split_ifs with h
  · have hne : W.1.getD lp [] ≠ [] := by
      rw [getD_eq_getElem _ _ h]
      exact hW _ (getElem_mem h)
    refine ⟨?_, .refl _⟩
    simp only [slot, hne, ↓reduceIte, singleton_append]
    calc W.1 = W.1.take lp ++ W.1.drop lp := (take_append_drop _ _).symm
      _ = W.1.take lp ++ W.1.getD lp [] :: W.1.drop (lp + 1) := by
        rw [drop_eq_getElem_cons h, getD_eq_getElem _ _ h]
      _ ~ _ := perm_middle
  · exact ⟨by simp [slot], .refl _⟩

/-! ### Valid records give transfers -/

theorem nodesB_sound {ns : List MNode} (h : nodesB ns = true) (i : FreeCellInstance) :
    ∀ k < ns.length, Transfer i (ndChunk (ns.getD k default)) (ndScratch (ns.getD k default))
      (ndWidth (ns.getD k default)) (ndCells (ns.getD k default)) := by
  have hall : ∀ k < ns.length, nodeB ns k = true := by
    simp only [nodesB, all_eq_true, mem_range] at h
    exact h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hn := hall k hk
    unfold nodeB at hn
    generalize hr : ns.getD k default = r at hn ⊢
    simp only [Bool.and_eq_true] at hn
    obtain ⟨hb, hru⟩ := hn
    simp only [baseB, Bool.and_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff,
      decide_eq_true_eq, all_eq_true] at hb
    obtain ⟨⟨⟨⟨hC, hch⟩, hwq⟩, hwc⟩, hpiles⟩ := hb
    have hWne : ∀ p ∈ (ndScratch r).1, p ≠ [] := fun p hp => by
      have := hpiles p hp
      simpa [Bool.not_eq_true', isEmpty_eq_false_iff] using this
    unfold ruleB at hru
    split_ifs at hru with h0 h1 h2
    · exact transfer_cells (by simpa using hru)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hru
      obtain ⟨⟨⟨ha, hf⟩, hbk⟩, he⟩ := hru
      have hc := ih _ ha (lt_trans ha hk)
      rw [show ns.getD (ndChild r) default = ((ndChunk r, ndNext r, ndWidth r, ndCells r),
        (ns.getD (ndChild r) default).2) from Prod.ext he rfl] at hc
      have hf' := (mem_succs (i := (i.1, ndWidth r, ndCells r, []))).1 hf
      have hbk' := (mem_succs (i := (i.1, ndWidth r, ndCells r, []))).1 hbk
      exact transfer_scratch ⟨hf', le_antisymm (pot_move hf') (pot_move hbk')⟩ hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hru
      obtain ⟨⟨ha, hw⟩, he⟩ := hru
      have hc := ih _ ha (lt_trans ha hk)
      rw [show ns.getD (ndChild r) default = ((ndChunk r, asideW (ndScratch r) (ndStation r),
        ndWidth r - 1, ndCells r), (ns.getD (ndChild r) default).2) from Prod.ext he rfl] at hc
      have hq : ndWidth r = ndWidth r - 1 + 1 := by omega
      rw [hq]
      exact transfer_aside (aside_spec hWne _) (by omega) hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hru
      obtain ⟨⟨⟨⟨⟨⟨⟨ha, hd⟩, hw⟩, hsp⟩, hsl⟩, hL⟩, hea⟩, hed⟩ := hru
      have hca := ih _ ha (lt_trans ha hk)
      have hcd := ih _ hd (lt_trans hd hk)
      rw [show ns.getD (ndChild r) default = (((ndChunk r).take (ndCut r),
        asideW (ndScratch r) (ndStation r), ndWidth r - 1, ndCells r),
        (ns.getD (ndChild r) default).2) from Prod.ext hea rfl] at hca
      rw [show ns.getD (ndChild' r) default = (((ndChunk r).drop (ndCut r),
        asideW (ndScratch r) (ndStation r), ndWidth r - 1, ndCells r),
        (ns.getD (ndChild' r) default).2) from Prod.ext hed rfl] at hcd
      -- the upper part's own record checks that it is a run
      have hEchain : chainB ((ndChunk r).drop (ndCut r)) = true := by
        have hnd := hall _ (lt_trans hd hk)
        unfold nodeB at hnd
        rw [show ns.getD (ndChild' r) default = (((ndChunk r).drop (ndCut r),
          asideW (ndScratch r) (ndStation r), ndWidth r - 1, ndCells r),
          (ns.getD (ndChild' r) default).2) from Prod.ext hed rfl] at hnd
        simp only [Bool.and_eq_true, baseB] at hnd
        exact hnd.1.1.1.1.2
      have hq : ndWidth r = ndWidth r - 1 + 1 := by omega
      have hsplit : ndChunk r = (ndChunk r).take (ndCut r) ++ (ndChunk r).drop (ndCut r) :=
        (take_append_drop _ _).symm
      have hL' : nm (asideP (ndScratch r) (ndStation r) ++ (ndChunk r).drop (ndCut r)) =
          nm (asideP (ndScratch r) (ndStation r)) := by
        refine nm_append_run hEchain ?_
        have : ((ndChunk r).drop (ndCut r)).headD (0, 0) = (ndChunk r).getD (ndCut r) (0, 0) := by
          simp [List.headD_eq_head?_getD, List.getD_eq_getElem?_getD, List.head?_drop]
        rwa [this]
      rw [hq, hsplit]
      exact transfer_split (by rw [ne_eq, take_eq_nil_iff, not_or]; exact ⟨by omega, hC⟩)
        (by simpa using hsl) (aside_spec hWne _)
        (by omega) hL' hca hcd

/-! ### Valid macro plans give plans -/

private theorem reach_equiv {i : FreeCellInstance} {a b : State} (h : ReflTransGen (Move i) a b) :
    ∀ {a'}, Equiv a a' → ∃ b', Equiv b b' ∧ ReflTransGen (Move i) a' b' := by
  induction h with
  | refl => intro a' e; exact ⟨a', e, .refl⟩
  | tail _ hm ih =>
    intro a' e
    obtain ⟨u, hu, hr⟩ := ih e
    obtain ⟨v, hv, hm'⟩ := move_equiv hu hm
    exact ⟨v, hv, hr.tail hm'⟩

private theorem transferB_sound {i : FreeCellInstance} {s s' : State} {e : MStep}
    (h : transferB i s s' e = true) : ∃ t, Equiv s' t ∧ ReflTransGen (Move i) s t := by
  simp only [transferB, Bool.and_eq_true, decide_eq_true_eq, permB_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hk⟩, hP⟩, hQ⟩, hw⟩, hc⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have hb : baseB (stRec e) = true := by
    have := (show ∀ k < (stNodes e).length, nodeB (stNodes e) k = true by
      simp only [nodesB, all_eq_true, mem_range] at hn
      exact hn) _ hk
    unfold nodeB at this
    simp only [Bool.and_eq_true] at this
    exact this.1
  simp only [baseB, Bool.and_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff,
    decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨hC, hch⟩, hwq⟩, hwc⟩, -⟩ := hb
  obtain ⟨t, ht, he⟩ := nodesB_sound hn i _ hk (stP e) (stQ e) (stU e) (by omega) hwq hwc hc hC
    (nm_append_run hch hP) (nm_append_run hch hQ)
  have hs : Equiv s (transferState (stP e ++ ndChunk (stRec e)) (stQ e) (stU e)
      (ndScratch (stRec e))) := ⟨h1, h2⟩
  obtain ⟨t', ht', hr⟩ := reach_equiv (rev_moves ht) hs.symm
  have hs' : Equiv s' (transferState (stP e) (stQ e ++ ndChunk (stRec e)) (stU e)
      (ndScratch (stRec e))) := ⟨h3, h4⟩
  exact ⟨t', hs'.trans (he.trans ht'), hr⟩

private theorem stepB_sound {i : FreeCellInstance} {s s' : State} {e : MStep}
    (h : stepB i s s' e = true) : ∃ t, Equiv s' t ∧ ReflTransGen (Move i) s t := by
  unfold stepB at h
  split_ifs at h
  · exact ⟨s', ⟨.refl _, .refl _⟩, .single (mem_succs.1 (of_decide_eq_true h))⟩
  · exact transferB_sound h

private theorem headD_rev_cons (s b : State) (l : List State) (d : State) :
    (s :: b :: l).reverse.headD d = (b :: l).reverse.headD d := by
  rw [reverse_cons]
  cases h : (b :: l).reverse with
  | nil => simp at h
  | cons x xs => rfl

private theorem macro_reach {i : FreeCellInstance} :
    ∀ (l : List State) (st : List MStep) (s : State),
    (((s :: l).zip l).zip st).all (fun p => stepB i p.1.1 p.1.2 p.2) = true →
    st.length = l.length → ReflTransGen (Move i) ((s :: l).reverse.headD ([], [])) ([], []) →
    ReflTransGen (Move i) s ([], [])
  | [], _, s, _, _, hg => by simpa using hg
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | b :: l, e :: st, s, h, hl, hg => by
    simp only [zip_cons_cons, all_cons, Bool.and_eq_true] at h
    obtain ⟨t, hbt, hst⟩ := stepB_sound h.1
    have hb := macro_reach l st b h.2 (by simpa using hl) (by rwa [headD_rev_cons] at hg)
    exact hst.trans (reach_goal_equiv hb hbt)

/- **A valid macro plan gives a plan.** -/
theorem macroPlanB_sound {i : FreeCellInstance} {m : MCert} (h : macroPlanB i m = true) :
    FreeCellFeasible i := by
  obtain ⟨l, st⟩ := m
  simp only [macroPlanB, Bool.and_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hne, hhead⟩, hlast⟩, hlen⟩, hall⟩ := h
  rcases l with _ | ⟨s, l⟩
  · exact absurd rfl hne
  · simp only [headD_cons] at hhead
    subst hhead
    exact macro_reach l st _ (by simpa using hall) (by simp at hlen; omega) (by rw [hlast])

/-! ### Short macro plans -/

/- A state equal, up to the order of piles and cells, to a state reached from the start. -/
def ReachEq (i : FreeCellInstance) (s : State) : Prop :=
  ∃ t, ReflTransGen (Move i) (i.2.2.2, []) t ∧ Equiv t s

/- The step records `st` lead validly from `s` through the states `l`. -/
def PathOK (i : FreeCellInstance) (s : State) (l : List State) (st : List MStep) : Prop :=
  st.length = l.length ∧ (((s :: l).zip l).zip st).all (fun p => stepB i p.1.1 p.1.2 p.2) = true

private theorem PathOK.append {i : FreeCellInstance} {w : State} {l₂ : List State}
    {st₂ : List MStep}
    {e : MStep} (h₂ : PathOK i w l₂ st₂) :
    ∀ {s : State} {l₁ : List State} {st₁ : List MStep}, PathOK i s l₁ st₁ →
      stepB i ((s :: l₁).getLast (cons_ne_nil _ _)) w e = true →
      PathOK i s (l₁ ++ w :: l₂) (st₁ ++ e :: st₂)
  | s, [], [], _, he => by
    simp only [PathOK, nil_append, zip_cons_cons, all_cons, Bool.and_eq_true, length_cons] at h₂ ⊢
    exact ⟨by omega, he, h₂.2⟩
  | _, [], _ :: _, h₁, _ => by simp [PathOK] at h₁
  | _, _ :: _, [], h₁, _ => by simp [PathOK] at h₁
  | s, b :: r, e₁ :: st', h₁, he => by
    simp only [PathOK, zip_cons_cons, all_cons, Bool.and_eq_true, length_cons] at h₁
    have := PathOK.append h₂ (s := b) (l₁ := r) (st₁ := st') ⟨by omega, h₁.2.2⟩
      (by rwa [getLast_cons_cons] at he)
    simp only [PathOK, cons_append, zip_cons_cons, all_cons, Bool.and_eq_true, length_cons,
      length_append] at this ⊢
    exact ⟨by omega, h₁.2.1, this.2⟩

private theorem PathOK.reach {i : FreeCellInstance} :
    ∀ {s : State} {l : List State} {st : List MStep}, ReachEq i s → PathOK i s l st →
      ReachEq i ((s :: l).getLast (cons_ne_nil _ _))
  | _, [], _, hs, _ => hs
  | _, _ :: _, [], _, h => by simp [PathOK] at h
  | s, b :: r, e :: st, hs, h => by
    simp only [PathOK, zip_cons_cons, all_cons, Bool.and_eq_true, length_cons] at h
    obtain ⟨t, hbt, hst⟩ := stepB_sound h.2.1
    obtain ⟨t₀, h₀, e₀⟩ := hs
    obtain ⟨t', ht', hr⟩ := reach_equiv hst e₀.symm
    rw [getLast_cons_cons]
    exact PathOK.reach (st := st) ⟨t', h₀.trans hr, (hbt.trans ht').symm⟩ ⟨by omega, h.2.2⟩

/- The record of one move. -/
abbrev moveStep : MStep := (0, [], 0, [], [], [])

section Completeness

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding

/- Given bounds on the state count and record sizes for reversible segments from states reached
up to order, a path to the goal from such a state of potential at most `k` has a macro replacement
with at most `(k + 1) * (D + 1)` states and the stated record-size bound. -/
theorem macro_short_from {i : FreeCellInstance} {D E : ℕ}
    (hD : ∀ s s', ReachEq i s → ReflTransGen (Rev i) s s' →
      ∃ (l : List State) (st : List MStep), PathOK i s l st ∧
        Equiv s' ((s :: l).getLast (cons_ne_nil _ _)) ∧ l.length + 1 ≤ D ∧
        ∀ e ∈ st, (bitEncode e).length ≤ E) :
    ∀ k s, ReachEq i s → pot s ≤ k → ReflTransGen (Move i) s ([], []) →
      ∃ (l : List State) (st : List MStep), PathOK i s l st ∧
        (s :: l).getLast (cons_ne_nil _ _) = ([], []) ∧ l.length + 1 ≤ (k + 1) * (D + 1) ∧
        ∀ e ∈ st, (bitEncode e).length ≤ E + (bitEncode moveStep).length := by
  intro k
  induction k with
  | zero =>
    intro s hs hk hg
    rcases split_lowering hg with h | ⟨u, u', h1, -, h3, -⟩
    · obtain ⟨l, st, hp, he, hl, hb⟩ := hD s _ hs h
      exact ⟨l, st, hp, equiv_goal he, by omega, fun e he' => (hb e he').trans (by omega)⟩
    · have := pot_rev h1; omega
  | succ k ih =>
    intro s hs hk hg
    rcases split_lowering hg with h | ⟨u, u', h1, h2, h3, h4⟩
    · obtain ⟨l, st, hp, he, hl, hb⟩ := hD s _ hs h
      refine ⟨l, st, hp, equiv_goal he, ?_, fun e he' => (hb e he').trans (by omega)⟩
      have : (k + 1 + 1) * (D + 1) = (k + 1) * (D + 1) + (D + 1) := Nat.succ_mul _ _
      omega
    · obtain ⟨l₁, st₁, hp₁, he₁, hl₁, hb₁⟩ := hD s u hs h1
      have hu := pot_rev h1
      obtain ⟨v', hv', hm⟩ := move_equiv he₁ h2
      have hrv : ReachEq i v' := by
        obtain ⟨t, ht, et⟩ := hp₁.reach hs
        obtain ⟨t', et', hm'⟩ := move_equiv et.symm hm
        exact ⟨t', ht.tail hm', et'.symm⟩
      have hpv : pot v' = pot u' := (pot_equiv hv').symm
      obtain ⟨l₂, st₂, hp₂, hg₂, hl₂, hb₂⟩ := ih v' hrv (by omega) (reach_goal_equiv h4 hv')
      refine ⟨l₁ ++ v' :: l₂, st₁ ++ moveStep :: st₂, hp₂.append hp₁ ?_, ?_, ?_, ?_⟩
      · simp only [stepB, ↓reduceIte, decide_eq_true_eq]
        exact mem_succs.2 hm
      · rw [← hg₂]
        simp only [← cons_append, getLast_append_of_ne_nil _ (cons_ne_nil v' l₂)]
      · have : (k + 1 + 1) * (D + 1) = (k + 1) * (D + 1) + (D + 1) := Nat.succ_mul _ _
        simp only [length_append, length_cons]
        omega
      · intro e he
        rcases mem_append.1 he with he | he
        · exact (hb₁ e he).trans (by omega)
        · rcases mem_cons.1 he with rfl | he
          · omega
          · exact hb₂ e he

theorem PathOK.reach_all {i : FreeCellInstance} :
    ∀ {s : State} {l : List State} {st : List MStep}, ReachEq i s → PathOK i s l st →
      ∀ y ∈ s :: l, ReachEq i y
  | _, [], _, hs, _, y, hy => by rw [mem_singleton.1 hy]; exact hs
  | _, _ :: _, [], _, h, _, _ => by simp [PathOK] at h
  | s, b :: r, e :: st, hs, h, y, hy => by
    simp only [PathOK, zip_cons_cons, all_cons, Bool.and_eq_true, length_cons] at h
    obtain ⟨t, hbt, hst⟩ := stepB_sound h.2.1
    obtain ⟨t₀, h₀, e₀⟩ := hs
    obtain ⟨t', ht', hr⟩ := reach_equiv hst e₀.symm
    rcases mem_cons.1 hy with rfl | hy
    · exact ⟨t₀, h₀, e₀⟩
    · exact PathOK.reach_all (st := st) ⟨t', h₀.trans hr, (hbt.trans ht').symm⟩
        ⟨by omega, h.2.2⟩ y hy

theorem reach_keeps {i : FreeCellInstance} (hw : WellFormed i) {t : State}
    (h : ReflTransGen (Move i) (i.2.2.2, []) t) :
    cardsOf t <+~ i.2.2.2.flatten ∧ ∀ p ∈ t.1, p ≠ [] := by
  induction h with
  | refl => exact ⟨by simp only [cardsOf, append_nil]; exact Subperm.refl _, hw.2.1⟩
  | tail _ hm ih => exact ⟨(move_keeps hm).1.trans ih.1, (move_keeps hm).2 ih.2⟩

theorem len_encode_reachEq {i : FreeCellInstance} (hw : WellFormed i) {s : State}
    (h : ReachEq i s) : (bitEncode s).length ≤ 6 * (bitEncode i).length + 1 := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨hsub, hne⟩ := reach_keeps hw ht
  have hperm : cardsOf s ~ cardsOf t := ((e.1.flatten).append e.2).symm
  have hne' : ∀ p ∈ s.1, p ≠ [] := fun p hp => hne p (e.1.mem_iff.2 hp)
  have := len_encode_state_le hne'
  have := sum_le_of_subperm (hperm.subperm.trans hsub)
  have := len_encode_task_ge i
  omega

end Completeness

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
