/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellDefs
public import CSLibExt.Complexity.NPComplete.FreeCellShortPlans
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.NPComplete.FreeCellGadgetFacts
import CSLibExt.Complexity.NPComplete.FreeCellMoves
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists

/-!
# GENERALIZED FREECELL: checking a plan

The states that one move of a task leads to are listed by trying every pickup and every drop at
every position; a state follows another by a legal move exactly when it is in that list. A move
never adds a card or an empty pile. For a well-formed task every state along a plan therefore has
encoding length at most linear in that of the task.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List

/-! ### Splitting a list at a position -/

private theorem exists_split_cons {α : Type*} {l : List α} {P : List α → α → List α → Prop} :
    (∃ A a B, l = A ++ a :: B ∧ P A a B) ↔
      ∃ j, ∃ h : j < l.length, P (l.take j) l[j] (l.drop (j + 1)) := by
  constructor
  · rintro ⟨A, a, B, rfl, hP⟩
    exact ⟨A.length, by simp, by simpa using hP⟩
  · rintro ⟨j, hj, hP⟩
    exact ⟨_, _, _, list_eq_take_cons_drop l hj, hP⟩

private theorem exists_split_append {α : Type*} {l : List α} {P : List α → List α → Prop} :
    (∃ A B, l = A ++ B ∧ P A B) ↔ ∃ j ≤ l.length, P (l.take j) (l.drop j) := by
  constructor
  · rintro ⟨A, B, rfl, hP⟩
    exact ⟨A.length, by simp, by simpa using hP⟩
  · rintro ⟨j, -, hP⟩
    exact ⟨_, _, (take_append_drop j l).symm, hP⟩

private theorem mem_range_append {n j : ℕ} : j ∈ List.range n ++ [n] ↔ j ≤ n := by
  simp only [mem_append, mem_range, mem_singleton]; omega

/-! ### Matching a pile -/

/- The test of `Matches`. -/
def matchB (x : Card) (p : List Card) : Bool :=
  !p.isEmpty && (decide (x.1 < 2) != decide ((p.reverse.headD (0, 0)).1 < 2)) &&
    decide (x.2 + 1 = (p.reverse.headD (0, 0)).2)

theorem matchB_iff (x : Card) (p : List Card) : matchB x p = true ↔ Matches x p := by
  rcases eq_nil_or_concat p with rfl | ⟨b, y, rfl⟩
  · simp [matchB, Matches]
  · rw [concat_eq_append]
    have : Matches x (b ++ [y]) ↔ (IsRed x ↔ ¬ IsRed y) ∧ x.2 + 1 = y.2 := by
      constructor
      · rintro ⟨b', y', he, h1, h2⟩
        obtain ⟨-, rfl⟩ := append_singleton_inj.1 he
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨b, y, rfl, h1, h2⟩
    rw [this]
    simp only [matchB, isEmpty_append, isEmpty_cons, Bool.and_false, Bool.not_false,
      reverse_append, reverse_cons, reverse_nil, nil_append, cons_append, headD_cons,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, IsRed]
    by_cases h1 : x.1 < 2 <;> by_cases h2 : y.1 < 2 <;> simp [h1, h2]

/-! ### Pickups and drops at every position -/

/- The pickups of a state: the card picked up and the state it leaves. -/
def pickups (s : State) : List (Card × State) :=
  (List.range s.2.length).map (fun j => (s.2.getD j (0, 0), (s.1, s.2.take j ++ s.2.drop (j + 1))))
    ++ (List.range s.1.length).flatMap fun j =>
      if (s.1.getD j []).length = 1 then
        [((s.1.getD j []).headD (0, 0), (s.1.take j ++ s.1.drop (j + 1), s.2))]
      else if (s.1.getD j []).length = 0 then []
      else [((s.1.getD j []).reverse.headD (0, 0),
        (s.1.take j ++ (s.1.getD j []).take ((s.1.getD j []).length - 1) :: s.1.drop (j + 1),
          s.2))]

/- The drops of card `x` in state `t`, for tableau width `w` and `c` free cells. -/
def drops (w c : ℕ) (t : State) (x : Card) : List State :=
  (if t.2.length < c then
      (List.range t.2.length ++ [t.2.length]).map fun j => (t.1, t.2.take j ++ x :: t.2.drop j)
    else []) ++
  (if t.1.length < w then
      (List.range t.1.length ++ [t.1.length]).map fun j => (t.1.take j ++ [x] :: t.1.drop j, t.2)
    else []) ++
  ((List.range t.1.length).flatMap fun j => if matchB x (t.1.getD j []) then
      [(t.1.take j ++ (t.1.getD j [] ++ [x]) :: t.1.drop (j + 1), t.2)] else []) ++
  (if (t.1.flatten ++ t.2).all (fun y => !(decide (y.1 = x.1) && decide (y.2 < x.2))) then [t]
    else [])

/- The states that one move leads to. -/
def succs (w c : ℕ) (s : State) : List State :=
  (pickups s).flatMap fun xt => drops w c xt.2 xt.1

private theorem mem_pickups {s : State} {x : Card} {t : State} :
    (x, t) ∈ pickups s ↔ Pickup s x t := by
  have hcell : (x, t) ∈ (List.range s.2.length).map (fun j => (s.2.getD j (0, 0),
      (s.1, s.2.take j ++ s.2.drop (j + 1)))) ↔ ∃ A B, s.2 = A ++ x :: B ∧ t = (s.1, A ++ B) := by
    have : (∃ A B, s.2 = A ++ x :: B ∧ t = (s.1, A ++ B)) ↔
        ∃ A a B, s.2 = A ++ a :: B ∧ (a = x ∧ t = (s.1, A ++ B)) :=
      ⟨fun ⟨A, B, h1, h2⟩ => ⟨A, x, B, h1, rfl, h2⟩, fun ⟨A, a, B, h1, h2, h3⟩ =>
        ⟨A, B, h2 ▸ h1, h3⟩⟩
    rw [this, exists_split_cons]
    simp only [mem_map, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      exact ⟨j, hj, by rw [← h1, getD_eq_getElem _ _ hj], h2.symm⟩
    · rintro ⟨j, hj, h1, h2⟩
      exact ⟨j, hj, by rw [getD_eq_getElem _ _ hj, h1], h2.symm⟩
  have hpile : (x, t) ∈ ((List.range s.1.length).flatMap fun j =>
      if (s.1.getD j []).length = 1 then
        [((s.1.getD j []).headD (0, 0), (s.1.take j ++ s.1.drop (j + 1), s.2))]
      else if (s.1.getD j []).length = 0 then []
      else [((s.1.getD j []).reverse.headD (0, 0),
        (s.1.take j ++ (s.1.getD j []).take ((s.1.getD j []).length - 1) :: s.1.drop (j + 1),
          s.2))]) ↔
      (∃ P Q, s.1 = P ++ [x] :: Q ∧ t = (P ++ Q, s.2)) ∨
        (∃ P Q b, b ≠ [] ∧ s.1 = P ++ (b ++ [x]) :: Q ∧ t = (P ++ b :: Q, s.2)) := by
    have : ((∃ P Q, s.1 = P ++ [x] :: Q ∧ t = (P ++ Q, s.2)) ∨
        (∃ P Q b, b ≠ [] ∧ s.1 = P ++ (b ++ [x]) :: Q ∧ t = (P ++ b :: Q, s.2))) ↔
        ∃ P p Q, s.1 = P ++ p :: Q ∧ ((p = [x] ∧ t = (P ++ Q, s.2)) ∨
          ∃ b, b ≠ [] ∧ p = b ++ [x] ∧ t = (P ++ b :: Q, s.2)) := by
      constructor
      · rintro (⟨P, Q, h1, h2⟩ | ⟨P, Q, b, hb, h1, h2⟩)
        · exact ⟨P, _, Q, h1, .inl ⟨rfl, h2⟩⟩
        · exact ⟨P, _, Q, h1, .inr ⟨b, hb, rfl, h2⟩⟩
      · rintro ⟨P, p, Q, h1, ⟨rfl, h2⟩ | ⟨b, hb, rfl, h2⟩⟩
        · exact .inl ⟨P, Q, h1, h2⟩
        · exact .inr ⟨P, Q, b, hb, h1, h2⟩
    rw [this, exists_split_cons]
    simp only [mem_flatMap, mem_range]
    constructor
    · rintro ⟨j, hj, hmem⟩
      refine ⟨j, hj, ?_⟩
      rw [getD_eq_getElem _ _ hj] at hmem
      generalize s.1[j] = p at hmem ⊢
      split_ifs at hmem with h1 h0
      · obtain ⟨y, rfl⟩ := length_eq_one_iff.1 h1
        simp only [headD_cons, mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        exact .inl ⟨rfl, rfl⟩
      · simp at hmem
      · simp only [mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        rcases eq_nil_or_concat p with rfl | ⟨b, y, rfl⟩
        · simp at h0
        · rw [concat_eq_append] at h1 ⊢
          refine .inr ⟨b, fun hb => h1 (by simp [hb]), by simp, by simp⟩
    · rintro ⟨j, hj, hP⟩
      refine ⟨j, hj, ?_⟩
      rw [getD_eq_getElem _ _ hj]
      generalize s.1[j] = p at hP ⊢
      rcases hP with ⟨rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩
      · simp
      · have hl : (b ++ [x]).length ≠ 1 := by
          rw [length_append, length_singleton]; exact fun h => hb (length_eq_zero_iff.1 (by omega))
        rw [ite_eq_right hl, ite_eq_right (by simp)]
        simp
  simp only [pickups, mem_append, Pickup, hcell, hpile]

private theorem mem_drops {w c : ℕ} {t : State} {x : Card} {s : State} :
    s ∈ drops w c t x ↔ Drop w c t x s := by
  have hcell : s ∈ (if t.2.length < c then
      (List.range t.2.length ++ [t.2.length]).map fun j => (t.1, t.2.take j ++ x :: t.2.drop j)
      else []) ↔ ∃ A B, t.2 = A ++ B ∧ t.2.length < c ∧ s = (t.1, A ++ x :: B) := by
    rw [exists_split_append]
    split_ifs with h
    · simp only [mem_map, mem_range_append]
      exact ⟨fun ⟨j, hj, he⟩ => ⟨j, hj, h, he.symm⟩, fun ⟨j, hj, _, he⟩ => ⟨j, hj, he.symm⟩⟩
    · simp [h]
  have hnew : s ∈ (if t.1.length < w then
      (List.range t.1.length ++ [t.1.length]).map fun j => (t.1.take j ++ [x] :: t.1.drop j, t.2)
      else []) ↔ ∃ P Q, t.1 = P ++ Q ∧ t.1.length < w ∧ s = (P ++ [x] :: Q, t.2) := by
    rw [exists_split_append]
    split_ifs with h
    · simp only [mem_map, mem_range_append]
      exact ⟨fun ⟨j, hj, he⟩ => ⟨j, hj, h, he.symm⟩, fun ⟨j, hj, _, he⟩ => ⟨j, hj, he.symm⟩⟩
    · simp [h]
  have honto : s ∈ ((List.range t.1.length).flatMap fun j => if matchB x (t.1.getD j []) then
      [(t.1.take j ++ (t.1.getD j [] ++ [x]) :: t.1.drop (j + 1), t.2)] else []) ↔
      ∃ P Q q, t.1 = P ++ q :: Q ∧ Matches x q ∧ s = (P ++ (q ++ [x]) :: Q, t.2) := by
    have : (∃ P Q q, t.1 = P ++ q :: Q ∧ Matches x q ∧ s = (P ++ (q ++ [x]) :: Q, t.2)) ↔
        ∃ P q Q, t.1 = P ++ q :: Q ∧ (Matches x q ∧ s = (P ++ (q ++ [x]) :: Q, t.2)) :=
      ⟨fun ⟨P, Q, q, h⟩ => ⟨P, q, Q, h⟩, fun ⟨P, q, Q, h⟩ => ⟨P, Q, q, h⟩⟩
    rw [this, exists_split_cons]
    simp only [mem_flatMap, mem_range]
    constructor
    · rintro ⟨j, hj, hmem⟩
      rw [getD_eq_getElem _ _ hj] at hmem
      split_ifs at hmem with hm
      · exact ⟨j, hj, (matchB_iff _ _).1 hm, mem_singleton.1 hmem⟩
      · simp at hmem
    · rintro ⟨j, hj, hm, rfl⟩
      refine ⟨j, hj, ?_⟩
      rw [getD_eq_getElem _ _ hj, ite_eq_left ((matchB_iff _ _).2 hm)]
      simp
  have hfound : s ∈ (if (t.1.flatten ++ t.2).all
      (fun y => !(decide (y.1 = x.1) && decide (y.2 < x.2))) then [t] else []) ↔
      (∀ y ∈ t.1.flatten ++ t.2, y.1 = x.1 → ¬ y.2 < x.2) ∧ s = t := by
    have : (t.1.flatten ++ t.2).all (fun y => !(decide (y.1 = x.1) && decide (y.2 < x.2))) =
        true ↔ ∀ y ∈ t.1.flatten ++ t.2, y.1 = x.1 → ¬ y.2 < x.2 := by
      simp only [all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact forall₂_congr fun y _ => by tauto
    split_ifs with h
    · rw [mem_singleton]; exact ⟨fun he => ⟨this.1 h, he⟩, fun h' => h'.2⟩
    · simp only [not_mem_nil, false_iff, not_and]; exact fun h' => absurd (this.2 h') h
  simp only [drops, mem_append, Drop, hcell, hnew, honto, hfound, or_assoc]

theorem mem_succs {i : FreeCellInstance} {s s' : State} :
    s' ∈ succs i.2.1 i.2.2.1 s ↔ Move i s s' := by
  simp only [succs, mem_flatMap, mem_drops, Move]
  constructor
  · rintro ⟨⟨x, t⟩, hp, hd⟩
    exact ⟨x, t, mem_pickups.1 hp, hd⟩
  · rintro ⟨x, t, hp, hd⟩
    exact ⟨(x, t), mem_pickups.2 hp, hd⟩

/-! ### Well-formed tasks and plans -/

/- The test of `WellFormed`. -/
def wfB (i : FreeCellInstance) : Bool :=
  decide (i.2.2.2.length ≤ i.2.1) && i.2.2.2.all (fun p => !p.isEmpty) &&
    decide (i.2.2.2.flatten.length = 4 * i.1) &&
    decide (i.2.2.2.flatten.dedup = i.2.2.2.flatten) &&
    i.2.2.2.flatten.all (fun c => decide (c.1 < 4) && decide (1 ≤ c.2) && decide (c.2 ≤ i.1))

private theorem length_deck (n : ℕ) : (deck n).length = 4 * n := by
  simp [deck, length_flatMap]; omega

theorem perm_deck_iff {l : List Card} {n : ℕ} :
    l ~ deck n ↔ l.length = 4 * n ∧ l.Nodup ∧ ∀ c ∈ l, c.1 < 4 ∧ 1 ≤ c.2 ∧ c.2 ≤ n := by
  constructor
  · intro h
    exact ⟨h.length_eq.trans (length_deck n), h.nodup_iff.2 (Gadget.nodup_deck n),
      fun c hc => Gadget.mem_deck.1 (h.mem_iff.1 hc)⟩
  · rintro ⟨hl, hnd, hmem⟩
    exact (hnd.subperm fun c hc => Gadget.mem_deck.2 (hmem c hc)).perm_of_length_le
      (by rw [length_deck, hl])

theorem wfB_iff (i : FreeCellInstance) : wfB i = true ↔ WellFormed i := by
  simp only [wfB, WellFormed, perm_deck_iff, Bool.and_eq_true, decide_eq_true_eq, all_eq_true,
    Bool.not_eq_true', isEmpty_eq_false_iff, dedup_eq_self, and_assoc]

/- The test of `IsPlan`. -/
private def planB (i : FreeCellInstance) (l : List State) : Bool :=
  !l.isEmpty && decide (l.headD ([], []) = (i.2.2.2, [])) &&
    decide (l.reverse.headD ([], []) = ([], [])) &&
    (l.zip l.tail).all fun p => decide (p.2 ∈ succs i.2.1 i.2.2.1 p.1)

theorem isChain_iff_zip {α : Type*} {R : α → α → Prop} :
    ∀ l : List α, l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    rw [isChain_cons_cons, isChain_iff_zip (b :: l)]
    simp

private theorem planB_iff (i : FreeCellInstance) (l : List State) :
    planB i l = true ↔ IsPlan i l := by
  rcases eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩
  · simp [planB, IsPlan]
  · rw [concat_eq_append]
    have hchain : (((l' ++ [b]).zip (l' ++ [b]).tail).all fun p =>
        decide (p.2 ∈ succs i.2.1 i.2.2.1 p.1)) = true ↔ (l' ++ [b]).IsChain (Move i) := by
      rw [isChain_iff_zip]
      simp only [all_eq_true, decide_eq_true_eq, mem_succs]
    have hhead : (l' ++ [b]).head? = some ((l' ++ [b]).headD ([], [])) := by
      cases l' <;> rfl
    simp only [planB, Bool.and_eq_true]
    rw [hchain]
    simp only [IsPlan, Bool.not_eq_true', isEmpty_eq_false_iff, decide_eq_true_eq, hhead,
      Option.some.injEq, getLast?_append, getLast?_singleton, reverse_append, reverse_cons,
      reverse_nil, nil_append, cons_append, headD_cons]
    simp [and_assoc]

/-! ### What a plan keeps -/

/- The cards in play of a state. -/
def cardsOf (s : State) : List Card := s.1.flatten ++ s.2

theorem pickup_keeps {s t : State} {x : Card} (h : Pickup s x t) :
    cardsOf t ++ [x] ~ cardsOf s ∧ ((∀ p ∈ s.1, p ≠ []) → ∀ p ∈ t.1, p ≠ []) := by
  obtain ⟨T, F⟩ := s
  rcases h with ⟨A, B, h1, rfl⟩ | ⟨P, Q, h1, rfl⟩ | ⟨P, Q, b, hb, h1, rfl⟩ <;>
    simp only at h1 <;> subst h1 <;> refine ⟨?_, ?_⟩
  · rw [perm_iff_count]; intro y; simp only [cardsOf, count_append, count_cons, count_nil]; omega
  · exact id
  · rw [perm_iff_count]; intro y
    simp only [cardsOf, flatten_append, flatten_cons, count_append, count_cons, count_nil]; omega
  · intro hp p hpm
    exact hp p (by simp only [mem_append, mem_cons] at hpm ⊢; tauto)
  · rw [perm_iff_count]; intro y
    simp only [cardsOf, flatten_append, flatten_cons, count_append, count_cons, count_nil]; omega
  · intro hp p hpm
    simp only [mem_append, mem_cons] at hpm
    rcases hpm with h | rfl | h
    · exact hp p (by simp [h])
    · exact hb
    · exact hp p (by simp [h])

private theorem drop_keeps {w c : ℕ} {t s : State} {x : Card} (h : Drop w c t x s) :
    cardsOf s <+~ cardsOf t ++ [x] ∧ ((∀ p ∈ t.1, p ≠ []) → ∀ p ∈ s.1, p ≠ []) := by
  obtain ⟨T, F⟩ := t
  rcases h with ⟨A, B, h1, -, rfl⟩ | ⟨P, Q, h1, -, rfl⟩ | ⟨P, Q, q, h1, -, rfl⟩ | ⟨-, rfl⟩
  · simp only at h1; subst h1
    refine ⟨Perm.subperm ?_, id⟩
    rw [perm_iff_count]; intro y; simp only [cardsOf, count_append, count_cons, count_nil]; omega
  · simp only at h1; subst h1
    refine ⟨Perm.subperm ?_, fun hp p hpm => ?_⟩
    · rw [perm_iff_count]; intro y
      simp only [cardsOf, flatten_append, flatten_cons, count_append, count_cons, count_nil]
      omega
    · simp only [mem_append, mem_cons] at hpm
      rcases hpm with h | rfl | h
      · exact hp p (by simp [h])
      · simp
      · exact hp p (by simp [h])
  · simp only at h1; subst h1
    refine ⟨Perm.subperm ?_, fun hp p hpm => ?_⟩
    · rw [perm_iff_count]; intro y
      simp only [cardsOf, flatten_append, flatten_cons, count_append, count_cons, count_nil]
      omega
    · simp only [mem_append, mem_cons] at hpm
      rcases hpm with h | rfl | h
      · exact hp p (by simp [h])
      · simp
      · exact hp p (by simp [h])
  · exact ⟨(sublist_append_left _ _).subperm, id⟩

theorem move_keeps {i : FreeCellInstance} {s s' : State} (h : Move i s s') :
    cardsOf s' <+~ cardsOf s ∧ ((∀ p ∈ s.1, p ≠ []) → ∀ p ∈ s'.1, p ≠ []) := by
  obtain ⟨x, t, hp, hd⟩ := h
  obtain ⟨h1, h2⟩ := pickup_keeps hp
  obtain ⟨h3, h4⟩ := drop_keeps hd
  exact ⟨h3.trans h1.subperm, fun h => h4 (h2 h)⟩

private theorem chain_forall {α : Type*} {R : α → α → Prop} {P : α → Prop}
    (hR : ∀ x y, R x y → P x → P y) :
    ∀ {a : α} {l : List α}, (a :: l).IsChain R → P a → ∀ y ∈ a :: l, P y
  | a, [], _, ha, y, hy => by rw [mem_singleton.1 hy]; exact ha
  | a, b :: l, hc, ha, y, hy => by
    obtain ⟨hab, hc'⟩ := isChain_cons_cons.1 hc
    rcases mem_cons.1 hy with rfl | hy
    · exact ha
    · exact chain_forall hR hc' (hR a b hab ha) y hy

/- Every state of a plan of a well-formed task has no empty pile and holds cards of the task. -/
private theorem plan_states {i : FreeCellInstance} (hw : WellFormed i) {l : List State}
    (hl : IsPlan i l) :
    ∀ s ∈ l, cardsOf s <+~ i.2.2.2.flatten ∧ ∀ p ∈ s.1, p ≠ [] := by
  obtain ⟨hh, -, hc⟩ := hl
  rcases l with _ | ⟨a, l⟩
  · simp at hh
  · simp only [head?_cons, Option.some.injEq] at hh
    subst hh
    refine chain_forall (P := fun s => cardsOf s <+~ i.2.2.2.flatten ∧ ∀ p ∈ s.1, p ≠ [])
      (fun x y hxy hx => ⟨(move_keeps hxy).1.trans hx.1, (move_keeps hxy).2 hx.2⟩) hc
      ⟨by simp only [cardsOf, append_nil]; exact Subperm.refl _, hw.2.1⟩

/-! ### Encoding lengths -/

section Lengths

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding

theorem len_encode_list {β : Type} [BitstringEncoding β] (l : List β) :
    (bitEncode l).length = (l.map fun x => 2 * (bitEncode x).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [PolyRaw.encode_cons, length_append, length_delimit, ih, map_cons, sum_cons]

/- The encoding weight of a card in a list. -/
abbrev wt (x : Card) : ℕ := 2 * (bitEncode x).length + 1

theorem len_encode_cards (l : List Card) : (bitEncode l).length = (l.map wt).sum :=
  len_encode_list l

private theorem sum_le_of_sublist {l₁ l₂ : List ℕ} (h : l₁ <+ l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => rfl
  | cons a _ ih => rw [sum_cons]; omega
  | cons_cons a _ ih => rw [sum_cons, sum_cons]; omega

theorem sum_le_of_subperm {l₁ l₂ : List Card} (h : l₁ <+~ l₂) :
    (l₁.map wt).sum ≤ (l₂.map wt).sum := by
  obtain ⟨l, hp, hs⟩ := h
  rw [← (hp.map wt).sum_eq]
  exact sum_le_of_sublist (hs.map wt)

theorem len_encode_piles (T : List (List Card)) :
    (bitEncode T).length = 2 * (T.flatten.map wt).sum + T.length := by
  induction T with
  | nil => rfl
  | cons p T ih =>
    rw [len_encode_list] at ih ⊢
    rw [map_cons, sum_cons, ih, len_encode_cards, flatten_cons, map_append, sum_append,
      length_cons]
    omega

private theorem length_le_sum (l : List Card) : l.length ≤ (l.map wt).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [length_cons, map_cons, sum_cons]; simp only [wt] at ih ⊢; omega

theorem len_encode_state_le {s : State} (hs : ∀ p ∈ s.1, p ≠ []) :
    (bitEncode s).length ≤ 6 * ((cardsOf s).map wt).sum + 1 := by
  have hlen : s.1.length ≤ s.1.flatten.length := by
    rw [length_flatten]
    have : ∀ T : List (List Card), (∀ p ∈ T, p ≠ []) → T.length ≤ (T.map length).sum := by
      intro T hT
      induction T with
      | nil => rfl
      | cons p T ih =>
        rw [length_cons, map_cons, sum_cons]
        have := length_pos_of_ne_nil (hT p (by simp))
        have := ih fun q hq => hT q (by simp [hq])
        omega
    exact this _ hs
  rw [PolyRaw.length_encode_prod, len_encode_piles, len_encode_cards]
  have := length_le_sum s.1.flatten
  simp only [cardsOf, map_append, sum_append]
  omega

theorem len_encode_task_ge (i : FreeCellInstance) :
    (i.2.2.2.flatten.map wt).sum ≤ (bitEncode i).length := by
  have h1 := PolyRaw.length_encode_snd_le i
  have h2 := PolyRaw.length_encode_snd_le i.2
  have h3 := PolyRaw.length_encode_snd_le i.2.2
  rw [len_encode_piles] at h3
  omega

/- Every state of a plan of a well-formed task has an encoding at most linear in that of the
task. -/
private theorem len_encode_plan_state {i : FreeCellInstance} (hw : WellFormed i) {l : List State}
    (hl : IsPlan i l) {s : State} (hs : s ∈ l) :
    (bitEncode s).length ≤ 6 * (bitEncode i).length + 1 := by
  obtain ⟨hsub, hne⟩ := plan_states hw hl s hs
  have := len_encode_state_le hne
  have := sum_le_of_subperm hsub
  have := len_encode_task_ge i
  omega

theorem suit_le_encode {i : FreeCellInstance} (hw : WellFormed i) :
    i.1 ≤ (bitEncode i).length := by
  have h1 := hw.2.2.length_eq
  rw [length_deck] at h1
  have := length_le_sum i.2.2.2.flatten
  have := len_encode_task_ge i
  omega

end Lengths

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
