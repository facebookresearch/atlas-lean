/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellDefs
public import CSLibExt.Complexity.NPComplete.FreeCellMoves
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Moves that keep the potential in GENERALIZED FREECELL

The potential of a state is the number of cards in play plus the number of cards lying on a card
they do not match. No move raises it, and it is at most twice the number of cards at the start, so
a plan has at most that many moves that lower it: the moves to the foundations and the moves of a
card off a card it does not match. Moves keeping the potential preserve the cores (`cores_rev`)
and can be undone from states respecting both capacities (`rev_symm`). A path consists of such
moves or splits at the first lowering move (`split_lowering`).

Splitting plans at the moves that cannot be undone immediately, the moves to the foundations and the
moves of a card off a card it does not match, follows the proof of Theorem 46 of the source (as read
in the author's preprint of 24 June 2002, §4.3).

Source: [M. Helmert, *Complexity results for standard benchmark domains in planning*
(proof of Theorem 46)][helmert2003complexity].
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation
open scoped List

/- The list `l` starts at the initial state of `i`, ends at the goal, and each consecutive pair
is a legal move of `i`. -/
def IsPlan (i : FreeCellInstance) (l : List State) : Prop :=
  l.head? = some (i.2.2.2, []) ∧ l.getLast? = some ([], []) ∧ l.IsChain (Move i)

/-! ### The potential -/

/- The number of cards of a pile lying on a card they do not match. -/
def nm : List Card → ℕ
  | [] => 0
  | [_] => 0
  | y :: x :: l => (if MatchPair x y then 0 else 1) + nm (x :: l)

/- The potential of a state: the cards in play and the cards lying on a card they do not
match. -/
def pot (s : State) : ℕ := s.1.flatten.length + s.2.length + (s.1.map nm).sum

private theorem nm_le_length : ∀ p : List Card, nm p ≤ p.length
  | [] => le_rfl
  | [_] => Nat.zero_le _
  | y :: x :: l => by
    have := nm_le_length (x :: l)
    simp only [nm, length_cons] at this ⊢
    split_ifs <;> omega

private theorem nm_append_pair (b : List Card) (y x : Card) :
    nm (b ++ [y, x]) = nm (b ++ [y]) + (if MatchPair x y then 0 else 1) := by
  induction b with
  | nil => simp [nm]
  | cons a b ih =>
    rcases b with _ | ⟨c, b⟩
    · simp only [nil_append, cons_append, nm]; omega
    · simp only [cons_append] at ih ⊢
      simp only [nm] at ih ⊢
      omega

theorem nm_concat_le (q : List Card) (x : Card) : nm q ≤ nm (q ++ [x]) := by
  rcases eq_nil_or_concat q with rfl | ⟨b, y, rfl⟩
  · exact Nat.zero_le _
  · rw [concat_eq_append, append_assoc, singleton_append, nm_append_pair]; omega

theorem nm_concat_match {q : List Card} {x : Card} (h : Matches x q) :
    nm (q ++ [x]) = nm q := by
  obtain ⟨b, y, rfl, h1, h2⟩ := h
  rw [append_assoc, singleton_append, nm_append_pair,
    ite_eq_left (show MatchPair x y from ⟨h1, h2⟩), Nat.add_zero]

theorem pot_pickup {s t : State} {x : Card} (h : Pickup s x t) : pot t + 1 ≤ pot s := by
  obtain ⟨T, F⟩ := s
  rcases h with ⟨A, B, h1, rfl⟩ | ⟨P, Q, h1, rfl⟩ | ⟨P, Q, b, -, h1, rfl⟩ <;>
    simp only at h1 <;> subst h1
  · simp only [pot, length_append, length_cons]; omega
  · simp only [pot, flatten_append, flatten_cons, length_append, map_append, map_cons,
      sum_append, sum_cons, length_singleton, nm]
    omega
  · have := nm_concat_le b x
    simp only [pot, flatten_append, flatten_cons, length_append, map_append, map_cons,
      sum_append, sum_cons, length_singleton]
    omega

theorem pot_drop {w c : ℕ} {t s : State} {x : Card} (h : Drop w c t x s) : pot s ≤ pot t + 1 := by
  obtain ⟨T, F⟩ := t
  rcases h with ⟨A, B, h1, -, rfl⟩ | ⟨P, Q, h1, -, rfl⟩ | ⟨P, Q, q, h1, hm, rfl⟩ | ⟨-, rfl⟩
  · simp only at h1; subst h1
    simp only [pot, length_append, length_cons]; omega
  · simp only at h1; subst h1
    simp only [pot, flatten_append, flatten_cons, length_append, map_append, map_cons,
      sum_append, sum_cons, length_singleton, nm]
    omega
  · simp only at h1; subst h1
    have := nm_concat_match hm
    simp only [pot, flatten_append, flatten_cons, length_append, map_append, map_cons,
      sum_append, sum_cons, length_singleton]
    omega
  · omega

/- No move raises the potential. -/
theorem pot_move {i : FreeCellInstance} {s s' : State} (h : Move i s s') : pot s' ≤ pot s := by
  obtain ⟨x, t, hp, hd⟩ := h
  have := pot_pickup hp
  have := pot_drop hd
  omega

theorem pot_init_le {i : FreeCellInstance} (hw : WellFormed i) : pot (i.2.2.2, []) ≤ 8 * i.1 := by
  have h1 := hw.2.2.length_eq
  have hdeck : (deck i.1).length = 4 * i.1 := by simp [deck, length_flatMap]; omega
  have h2 : (i.2.2.2.map nm).sum ≤ i.2.2.2.flatten.length := by
    rw [length_flatten]
    induction i.2.2.2 with
    | nil => rfl
    | cons p T ih =>
      simp only [map_cons, sum_cons]
      have := nm_le_length p
      omega
  simp only [pot, length_nil]
  omega

/-! ### The order of the piles and of the free cells -/

/- Two states are equal up to the order of the piles and of the free cell cards. -/
def Equiv (s t : State) : Prop := s.1 ~ t.1 ∧ s.2 ~ t.2

theorem Equiv.symm {s t : State} (h : Equiv s t) : Equiv t s := ⟨h.1.symm, h.2.symm⟩

theorem Equiv.trans {s t u : State} (h : Equiv s t) (h' : Equiv t u) : Equiv s u :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem pot_equiv {s t : State} (h : Equiv s t) : pot s = pot t := by
  simp only [pot]
  rw [(h.1.flatten).length_eq, h.2.length_eq, (h.1.map nm).sum_eq]

private theorem split_of_perm {α : Type*} {l l' A B : List α} {a : α} (hl : l ~ l')
    (he : l = A ++ a :: B) : ∃ A' B', l' = A' ++ a :: B' ∧ A ++ B ~ A' ++ B' := by
  obtain ⟨A', B', he'⟩ := List.append_of_mem (hl.mem_iff.1 (show a ∈ l by rw [he]; simp))
  refine ⟨A', B', he', ?_⟩
  have := (List.perm_middle.symm.trans (he ▸ hl)).trans (he' ▸ List.perm_middle)
  exact this.cons_inv

private theorem pickup_equiv {s s' t : State} {x : Card} (hs : Equiv s s') (h : Pickup s x t) :
    ∃ t', Equiv t t' ∧ Pickup s' x t' := by
  rcases h with ⟨A, B, h1, rfl⟩ | ⟨P, Q, h1, rfl⟩ | ⟨P, Q, b, hb, h1, rfl⟩
  · obtain ⟨A', B', h2, hp⟩ := split_of_perm hs.2 h1
    exact ⟨(s'.1, A' ++ B'), ⟨hs.1, hp⟩, .inl ⟨A', B', h2, rfl⟩⟩
  · obtain ⟨P', Q', h2, hp⟩ := split_of_perm hs.1 h1
    exact ⟨(P' ++ Q', s'.2), ⟨hp, hs.2⟩, .inr (.inl ⟨P', Q', h2, rfl⟩)⟩
  · obtain ⟨P', Q', h2, hp⟩ := split_of_perm hs.1 h1
    refine ⟨(P' ++ b :: Q', s'.2), ⟨?_, hs.2⟩, .inr (.inr ⟨P', Q', b, hb, h2, rfl⟩)⟩
    exact List.perm_middle.trans ((hp.cons b).trans List.perm_middle.symm)

private theorem drop_equiv {w c : ℕ} {t t' s : State} {x : Card} (ht : Equiv t t')
    (h : Drop w c t x s) : ∃ s', Equiv s s' ∧ Drop w c t' x s' := by
  rcases h with ⟨A, B, h1, h2, rfl⟩ | ⟨P, Q, h1, h2, rfl⟩ | ⟨P, Q, q, h1, hm, rfl⟩ | ⟨hf, rfl⟩
  · refine ⟨(t'.1, x :: t'.2), ⟨ht.1, ?_⟩, .inl ⟨[], t'.2, rfl, ht.2.length_eq ▸ h2, rfl⟩⟩
    exact List.perm_middle.trans ((h1 ▸ ht.2).cons x)
  · refine ⟨([x] :: t'.1, t'.2), ⟨?_, ht.2⟩, .inr (.inl ⟨[], t'.1, rfl,
      ht.1.length_eq ▸ h2, rfl⟩)⟩
    exact List.perm_middle.trans ((h1 ▸ ht.1).cons [x])
  · obtain ⟨P', Q', h3, hp⟩ := split_of_perm ht.1 h1
    refine ⟨(P' ++ (q ++ [x]) :: Q', t'.2), ⟨?_, ht.2⟩,
      .inr (.inr (.inl ⟨P', Q', q, h3, hm, rfl⟩))⟩
    exact List.perm_middle.trans ((hp.cons _).trans List.perm_middle.symm)
  · refine ⟨t', ht, .inr (.inr (.inr ⟨fun y hy => hf y ?_, rfl⟩))⟩
    exact ((ht.1.flatten).append ht.2).mem_iff.2 hy

theorem move_equiv {i : FreeCellInstance} {s s' u : State} (hs : Equiv s s')
    (h : Move i s u) : ∃ u', Equiv u u' ∧ Move i s' u' := by
  obtain ⟨x, t, hp, hd⟩ := h
  obtain ⟨t', ht, hp'⟩ := pickup_equiv hs hp
  obtain ⟨u', hu, hd'⟩ := drop_equiv ht hd
  exact ⟨u', hu, x, t', hp', hd'⟩

theorem equiv_goal {s : State} (h : Equiv ([], []) s) : s = ([], []) := by
  obtain ⟨T, F⟩ := s
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  rw [List.nil_perm.1 h1, List.nil_perm.1 h2]

theorem reach_goal_equiv {i : FreeCellInstance} {s : State}
    (h : ReflTransGen (Move i) s ([], [])) :
    ∀ {s'}, Equiv s s' → ReflTransGen (Move i) s' ([], []) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => intro s' hs; rw [equiv_goal hs]
  | head hab _ ih =>
    intro s' hs
    obtain ⟨u', hu, hm⟩ := move_equiv hs hab
    exact .head hm (ih hu)

/-! ### Moves that keep the potential -/

/- A move that keeps the potential: it does not go to the foundations, nor take a card off a card
it does not match. -/
def Rev (i : FreeCellInstance) (s s' : State) : Prop := Move i s s' ∧ pot s' = pot s

/-! ### Moves that keep the potential can be undone -/

/- A state respects the tableau width and the free cell count of a task. -/
def Fits (i : FreeCellInstance) (s : State) : Prop := s.1.length ≤ i.2.1 ∧ s.2.length ≤ i.2.2.1

theorem fits_move {i : FreeCellInstance} {s s' : State} (hs : Fits i s) (h : Move i s s') :
    Fits i s' := by
  obtain ⟨x, t, hp, hd⟩ := h
  have ht : t.1.length ≤ i.2.1 ∧ t.2.length ≤ i.2.2.1 := by
    obtain ⟨T, F⟩ := s
    rcases hp with ⟨A, B, h1, rfl⟩ | ⟨P, Q, h1, rfl⟩ | ⟨P, Q, b, -, h1, rfl⟩ <;>
      simp only at h1 <;> subst h1 <;> simp only [Fits, length_append, length_cons] at hs ⊢ <;>
      omega
  obtain ⟨T, F⟩ := t
  rcases hd with ⟨A, B, h1, h2, rfl⟩ | ⟨P, Q, h1, h2, rfl⟩ | ⟨P, Q, q, h1, -, rfl⟩ | ⟨-, rfl⟩
  · simp only at h1 h2 ⊢; subst h1
    simp only [Fits, length_append, length_cons] at ht h2 ⊢; omega
  · simp only at h1 h2 ⊢; subst h1
    simp only [Fits, length_append, length_cons] at ht h2 ⊢; omega
  · simp only at h1 ⊢; subst h1
    simp only [Fits, length_append, length_cons] at ht ⊢; omega
  · exact ht

theorem fits_reach {i : FreeCellInstance} (hw : WellFormed i) {s : State}
    (h : ReflTransGen (Move i) (i.2.2.2, []) s) : Fits i s := by
  induction h with
  | refl => exact ⟨hw.1, Nat.zero_le _⟩
  | tail _ hm ih => exact fits_move ih hm

theorem matches_of_nm {b : List Card} {x : Card} (hb : b ≠ []) (h : nm (b ++ [x]) = nm b) :
    Matches x b := by
  rcases eq_nil_or_concat b with rfl | ⟨b', y, rfl⟩
  · exact absurd rfl hb
  · rw [concat_eq_append] at h ⊢
    rw [append_assoc, singleton_append, nm_append_pair] at h
    have hm : MatchPair x y := by
      by_contra hn; rw [ite_eq_right hn] at h; omega
    exact ⟨b', y, rfl, hm.1, hm.2⟩

theorem pickup_of_drop {w c : ℕ} {t s : State} {x : Card} (h : Drop w c t x s) (hs : s ≠ t) :
    Pickup s x t := by
  obtain ⟨T, F⟩ := t
  rcases h with ⟨A, B, h1, -, rfl⟩ | ⟨P, Q, h1, -, rfl⟩ | ⟨P, Q, q, h1, hm, rfl⟩ | ⟨-, rfl⟩
  · simp only at h1; subst h1; exact .inl ⟨A, B, rfl, rfl⟩
  · simp only at h1; subst h1; exact .inr (.inl ⟨P, Q, rfl, rfl⟩)
  · simp only at h1; subst h1
    obtain ⟨b, y, rfl, -, -⟩ := hm
    exact .inr (.inr ⟨P, Q, b ++ [y], by simp, rfl, rfl⟩)
  · exact absurd rfl hs

/- **Moves that keep the potential can be undone**, in a state that respects the tableau width
and the free cell count. -/
theorem rev_symm {i : FreeCellInstance} {s s' : State} (hs : Fits i s) (h : Rev i s s') :
    Rev i s' s := by
  obtain ⟨⟨x, t, hp, hd⟩, hpot⟩ := h
  have hp' := pot_pickup hp
  have hd' := pot_drop hd
  -- the drop is not to the foundations
  have hne : s' ≠ t := by
    rintro rfl; omega
  refine ⟨⟨x, t, pickup_of_drop hd hne, ?_⟩, hpot.symm⟩
  have hdrop : pot s' = pot t + 1 := by
    obtain ⟨T, F⟩ := t
    rcases hd with ⟨A, B, h1, -, rfl⟩ | ⟨P, Q, h1, -, rfl⟩ | ⟨P, Q, q, h1, hm, rfl⟩ | ⟨-, rfl⟩
    · simp only at h1; subst h1; simp only [pot, length_append, length_cons]; omega
    · simp only at h1; subst h1
      simp only [pot, flatten_append, flatten_cons, length_append, map_append, map_cons,
        sum_append, sum_cons, length_singleton, nm]
      omega
    · simp only at h1; subst h1
      have := nm_concat_match hm
      simp only [pot, flatten_append, flatten_cons, length_append, map_append, map_cons,
        sum_append, sum_cons, length_singleton]
      omega
    · exact absurd rfl hne
  obtain ⟨T, F⟩ := s
  rcases hp with ⟨A, B, h1, rfl⟩ | ⟨P, Q, h1, rfl⟩ | ⟨P, Q, b, hb, h1, rfl⟩ <;>
    simp only at h1 <;> subst h1
  · refine .inl ⟨A, B, rfl, ?_, rfl⟩
    have := hs.2; simp only [length_append, length_cons] at this ⊢; omega
  · refine .inr (.inl ⟨P, Q, rfl, ?_, rfl⟩)
    have := hs.1; simp only [length_append, length_cons] at this ⊢; omega
  · refine .inr (.inr (.inl ⟨P, Q, b, rfl, matches_of_nm hb ?_, rfl⟩))
    have := nm_concat_le b x
    simp only [pot, flatten_append, flatten_cons, length_append, map_append, map_cons,
      sum_append, sum_cons, length_singleton] at hpot hdrop
    omega

private theorem rev_reach_symm {i : FreeCellInstance} {s s' : State} (hs : Fits i s)
    (h : ReflTransGen (Rev i) s s') : ReflTransGen (Rev i) s' s := by
  induction h with
  | refl => exact .refl
  | tail hsu hm ih =>
    rename_i u v
    have hu : Fits i u := by
      clear ih hm
      induction hsu with
      | refl => exact hs
      | tail _ hm' ih' => exact fits_move ih' hm'.1
    exact .head (rev_symm hu hm) ih

/-! ### Moves that keep the potential leave the cores of the piles alone -/

/- The length of the run at the top of a pile listed from its top card down: the cards each
lying on a card they match, and the card under the last of them. -/
def runLen : List Card → ℕ
  | [] => 0
  | [_] => 1
  | x :: y :: l => if MatchPair x y then runLen (y :: l) + 1 else 1

/- The core of a pile: what lies under the run at its top. -/
def core (p : List Card) : List Card := p.take (p.length - runLen p.reverse)

theorem runLen_le : ∀ l : List Card, runLen l ≤ l.length
  | [] => le_rfl
  | [_] => le_rfl
  | x :: y :: l => by
    have := runLen_le (y :: l)
    simp only [runLen, length_cons] at this ⊢
    split_ifs <;> omega

theorem core_single (x : Card) : core [x] = [] := rfl

theorem core_concat_match {q : List Card} {x : Card} (h : Matches x q) :
    core (q ++ [x]) = core q := by
  obtain ⟨b, y, rfl, h1, h2⟩ := h
  have hm : MatchPair x y := ⟨h1, h2⟩
  have hr : runLen (b ++ [y] ++ [x]).reverse = runLen (b ++ [y]).reverse + 1 := by
    simp only [reverse_append, reverse_cons, reverse_nil, nil_append, cons_append, runLen,
      ite_eq_left hm]
  have hl := runLen_le (b ++ [y]).reverse
  rw [length_reverse, length_append, length_singleton] at hl
  simp only [core, hr, length_append, length_singleton]
  rw [show b.length + 1 + 1 - (runLen (b ++ [y]).reverse + 1) =
    b.length + 1 - runLen (b ++ [y]).reverse by omega]
  exact take_append_of_le_length (by simp only [length_append, length_singleton]; omega)

/- The cores that are not empty, pile by pile. -/
private def cores (T : List (List Card)) : List (List Card) := (T.map core).filter (· ≠ [])

private theorem cores_append (P Q : List (List Card)) : cores (P ++ Q) = cores P ++ cores Q := by
  simp [cores, filter_append]

private theorem cores_cons (p : List Card) (T : List (List Card)) :
    cores (p :: T) = (if core p ≠ [] then [core p] else []) ++ cores T := by
  simp only [cores, map_cons, filter_cons]; split_ifs <;> simp_all

/- **Moves that keep the potential leave the cores alone.** -/
private theorem cores_rev {i : FreeCellInstance} {s s' : State} (h : Rev i s s') :
    cores s'.1 = cores s.1 := by
  obtain ⟨⟨x, t, hp, hd⟩, hpot⟩ := h
  have hp' := pot_pickup hp
  have hd' := pot_drop hd
  have hne : s' ≠ t := by rintro rfl; omega
  have hdrop : cores s'.1 = cores t.1 := by
    obtain ⟨T, F⟩ := t
    rcases hd with ⟨A, B, h1, -, rfl⟩ | ⟨P, Q, h1, -, rfl⟩ | ⟨P, Q, q, h1, hm, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · simp only at h1 ⊢; subst h1
      rw [cores_append, cores_append, cores_cons, core_single]; simp
    · simp only at h1 ⊢; subst h1
      rw [cores_append, cores_append, cores_cons, cores_cons, core_concat_match hm]
    · exact absurd rfl hne
  rw [hdrop]
  have hdrop' : pot s' = pot t + 1 := by
    obtain ⟨T, F⟩ := t
    rcases hd with ⟨A, B, h1, -, rfl⟩ | ⟨P, Q, h1, -, rfl⟩ | ⟨P, Q, q, h1, hm, rfl⟩ | ⟨-, rfl⟩
    · simp only at h1; subst h1; simp only [pot, length_append, length_cons]; omega
    · simp only at h1; subst h1
      simp only [pot, flatten_append, flatten_cons, length_append, map_append, map_cons,
        sum_append, sum_cons, length_singleton, nm]
      omega
    · simp only at h1; subst h1
      have := nm_concat_match hm
      simp only [pot, flatten_append, flatten_cons, length_append, map_append, map_cons,
        sum_append, sum_cons, length_singleton]
      omega
    · exact absurd rfl hne
  obtain ⟨T, F⟩ := s
  rcases hp with ⟨A, B, h1, rfl⟩ | ⟨P, Q, h1, rfl⟩ | ⟨P, Q, b, hb, h1, rfl⟩
  · rfl
  · simp only at h1 ⊢; subst h1
    rw [cores_append, cores_append, cores_cons, core_single]; simp
  · simp only at h1 ⊢; subst h1
    have hm : Matches x b := matches_of_nm hb (by
      have := nm_concat_le b x
      simp only [pot, flatten_append, flatten_cons, length_append, map_append, map_cons,
        sum_append, sum_cons, length_singleton] at hpot hdrop'
      omega)
    rw [cores_append, cores_append, cores_cons, cores_cons, core_concat_match hm]

theorem pot_rev {i : FreeCellInstance} {s u : State} (h : ReflTransGen (Rev i) s u) :
    pot u = pot s := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact h.2.trans ih

private theorem reach_of_isChain {γ : Type*} {R : γ → γ → Prop} :
    ∀ {a : γ} {l : List γ}, (a :: l).IsChain R →
      ReflTransGen R a ((a :: l).getLast (cons_ne_nil a l))
  | _, [], _ => ReflTransGen.refl
  | a, b :: l, h => by
    obtain ⟨hab, h'⟩ := isChain_cons_cons.1 h
    rw [getLast_cons_cons]
    exact ReflTransGen.head hab (reach_of_isChain h')

theorem rev_moves {i : FreeCellInstance} {s u : State} (h : ReflTransGen (Rev i) s u) :
    ReflTransGen (Move i) s u := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h.1

theorem split_lowering {i : FreeCellInstance} {s g : State} (h : ReflTransGen (Move i) s g) :
    ReflTransGen (Rev i) s g ∨ ∃ u u', ReflTransGen (Rev i) s u ∧ Move i u u' ∧
      pot u' < pot u ∧ ReflTransGen (Move i) u' g := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .inl .refl
  | head hab hbc ih =>
    rename_i a b
    by_cases hp : pot b = pot a
    · rcases ih with h | ⟨u, u', h1, h2, h3, h4⟩
      · exact .inl (.head ⟨hab, hp⟩ h)
      · exact .inr ⟨u, u', .head ⟨hab, hp⟩ h1, h2, h3, h4⟩
    · exact .inr ⟨a, b, .refl, hab, lt_of_le_of_ne (pot_move hab) hp, hbc⟩

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
