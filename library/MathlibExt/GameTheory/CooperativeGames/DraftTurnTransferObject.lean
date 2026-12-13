/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Transferring the opening turn in a two-captain draft -/

@[expose] public section
namespace MathlibExt.GameTheory.DraftTurnTransferObject
open Finset

/-- **Basket of the first captain after sincere sequential picks.** The remaining
objects form a finite set. A true turn belongs to the first captain, a false turn
to the other. A nonempty menu yields the owner's favorite; that object is removed
before the next turn. An empty menu terminates play.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
choices. The draft order and sincere choice rule are specified here. -/
def basket {I : Type*} [DecidableEq I] (pick : Bool → Finset I → I) :
    List Bool → Finset I → Finset I
  | [], _ => ∅
  | t::ts, S => if S.Nonempty then
      let x := pick t S; let rest := basket pick ts (S.erase x)
      if t then insert x rest else rest
    else ∅

/-- **Donating one turn can alter later picks but costs exactly one object in the final basket.**
Use fixed choices from nonempty menus, staying with a favorite whenever it remains
in a smaller menu. Give the first captain's opening turn to the second captain
without changing any later turn. Provided the menu contains enough objects for
both calendars, every object the donor ultimately receives after the change was
also in its original basket, and the latter contains exactly one additional
object. Thus the only loss is a single object, not necessarily the one the donor
would originally have taken on the transferred turn.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the choice
comparison. The change of turn and basket containment are derived here. -/
theorem transfer {I : Type*} [DecidableEq I] (pick : Bool → Finset I → I)
    (valid : ∀ t (S : Finset I), S.Nonempty → pick t S ∈ S)
    (keep : ∀ t (S T : Finset I), T ⊆ S → pick t S ∈ T → pick t T = pick t S)
    (turns : List Bool) (S : Finset I) (room : turns.length < S.card) :
    let old := basket pick (true::turns) S; let new := basket pick (false::turns) S
    new ⊆ old ∧ old.card=new.card + 1 := by
  classical
  intro old new
  have sub L (T : Finset I) : basket pick L T ⊆ T := by
    induction L generalizing T with
    | nil => simp [basket]
    | cons t L ih =>
      by_cases ht : T.Nonempty
      · have inside := valid t T ht; have a := (ih (T.erase (pick t T))).trans (erase_subset ..)
        cases t <;> simp only [basket, ht,↓reduceIte, Bool.false_eq_true] at *
        · exact a
        · exact insert_subset inside a
      · simp [basket, ht]
  have count L (T : Finset I) (fits : List.length L≤T.card) :
      (basket pick L T).card=L.count true := by
    induction L generalizing T with
    | nil => simp [basket]
    | cons t L ih =>
      have ht : T.Nonempty := card_pos.mp (by simp only [List.length_cons] at fits; omega)
      let x := pick t T; have inT := valid t T ht
      have left : L.length≤(T.erase x).card := by rw [card_erase_of_mem inT]; simp at fits; omega
      have absent : x ∉ basket pick L (T.erase x) := by
        intro hh; have e := sub L _ hh; simp at e
      have tally := ih (T.erase x) left
      cases t <;> simp_all [basket, x]
  -- The two suffix menus share T. The unmatched item on one side is its captain's favorite.
  have relay L (T : Finset I) a b (na : a ∉ T) (nb : b ∉ T)
      (pa : pick true (insert a T)=a) (pb : pick false (insert b T)=b) :
      basket pick L (insert a T) ⊆ insert a (basket pick L (insert b T)) := by
    induction L generalizing T a b with
    | nil => simp [basket]
    | cons t L ih =>
      have la : (insert a T).Nonempty := insert_nonempty ..
      have lb : (insert b T).Nonempty := insert_nonempty ..
      cases t
      · let q := pick false (insert a T); have mem := valid false _ la
        change q ∈ insert a T at mem
        simp only [basket, la, lb,↓reduceIte, Bool.false_eq_true, pb, erase_insert nb]
        by_cases e : q=a
        · change basket pick L ((insert a T).erase q) ⊆ _
          rw [e, erase_insert na]; exact subset_insert ..
        · have qT : q ∈ T := (mem_insert.mp mem).resolve_left e
          let R := T.erase q; have rq : insert q R=T := insert_erase qT
          have id : (insert a T).erase q=insert a R := erase_insert_of_ne (Ne.symm e)
          have f : pick true (insert a R)=a := by
            exact (keep true (insert a T) (insert a R) (insert_subset_insert _ (erase_subset ..))
              (by rw [pa]; exact mem_insert_self ..)).trans pa
          have g : pick false (insert q R)=q := by
            rw [rq]; exact keep false _ _ (subset_insert ..) qT
          change basket pick L ((insert a T).erase q) ⊆ insert a (basket pick L T)
          rw [id,← rq]; apply ih R a q (fun e => na (mem_of_mem_erase e)) (by simp [R]) f g
      · let q := pick true (insert b T); have mem := valid true _ lb; change q ∈ insert b T at mem
        simp only [basket, la, lb,↓reduceIte, pa, erase_insert na]
        change insert a (basket pick L T) ⊆
          insert a (insert q (basket pick L ((insert b T).erase q)))
        apply insert_subset_insert
        by_cases e : q=b
        · rw [e, erase_insert nb]; exact subset_insert ..
        · have qT : q ∈ T := (mem_insert.mp mem).resolve_left e
          let R := T.erase q; have rq : insert q R=T := insert_erase qT
          have id : (insert b T).erase q=insert b R := erase_insert_of_ne (Ne.symm e)
          have f : pick true (insert q R)=q := by
            rw [rq]; exact keep true _ _ (subset_insert ..) qT
          have g : pick false (insert b R)=b := (keep false (insert b T) (insert b R)
            (insert_subset_insert _ (erase_subset ..))
            (by rw [pb]; exact mem_insert_self ..)).trans pb
          rw [id,← rq]; apply ih R q b (by simp [R]) (fun h => nb (mem_of_mem_erase h)) f g
  have live := card_pos.mp (Nat.zero_lt_of_lt room)
  have fits : (true::turns).length≤S.card := by simpa using room
  have sizeA := count (true::turns) S fits; have sizeB := count (false::turns) S fits
  refine ⟨?_, ?_⟩
  swap
  · dsimp only [old, new]; rw [sizeA, sizeB]; simp
  let a := pick true S; let b := pick false S
  have ma : a ∈ S := valid true S live; have mb : b ∈ S := valid false S live
  change basket pick (false::turns) S ⊆ basket pick (true::turns) S
  simp only [basket, live,↓reduceIte, Bool.false_eq_true]
  change basket pick turns (S.erase b) ⊆ insert a (basket pick turns (S.erase a))
  by_cases e : a=b
  · rw [e]; exact subset_insert ..
  · let T := (S.erase b).erase a
    have A : insert a T=S.erase b := insert_erase (mem_erase.mpr ⟨e, ma⟩)
    have B : insert b T=S.erase a := by ext i; simp [T]; grind
    have pa : pick true (insert a T)=a := by
      rw [A]; exact keep true S _ (erase_subset ..) (mem_erase.mpr ⟨e, ma⟩)
    have pb : pick false (insert b T)=b := by
      rw [B]; exact keep false S _ (erase_subset ..) (mem_erase.mpr ⟨Ne.symm e, mb⟩)
    rw [← A,← B]; exact relay turns T a b (by simp [T]) (by simp [T]) pa pb

end MathlibExt.GameTheory.DraftTurnTransferObject
