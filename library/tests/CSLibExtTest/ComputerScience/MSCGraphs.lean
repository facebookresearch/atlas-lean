/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.MSCGraphs

/-!
# Tests for MSC graphs

The examples paste a valid chart with itself, read the language specifications of
`mscGraphSemantics`, and check two charts: the chart with no events, and a chart with one message.
For the one-message chart they prove validity and compare the two sends of its paste with itself.
They also unfold the chart of a walk with one edge.
-/

namespace CSLibExtTest.ComputerScience.MSCGraphs

open Cslib.MessageSequenceCharts

/-- Pasting two valid charts gives a valid chart, here a chart with itself. -/
example (P A : Type*) [Fintype P] (M : ChartData P A) (hM : M.Valid) : (M.paste M).Valid :=
  (mscGraphSemantics P A).paste_valid M M hM hM

/-- A word is in the language of an MSC graph exactly when it is a linearization of the pasted
chart of some accepting walk. -/
example (P A : Type*) [Fintype P] (G : Graph P A) (w : List (Label P A)) :
    w ∈ (mscGraphSemantics P A).language G ↔
      ∃ (k : Nat) (path : Fin (k + 1) → G.Vertex), G.Accepting k path ∧
        w ∈ (G.pathChart k path).linearizations := by
  rw [(mscGraphSemantics P A).language_iff]
  constructor
  · rintro ⟨L, hL, hw⟩
    obtain ⟨k, path, hacc, rfl⟩ := ((mscGraphSemantics P A).mscLanguage_iff G L).1 hL
    exact ⟨k, path, hacc, hw⟩
  · rintro ⟨k, path, hacc, hw⟩
    exact ⟨_, ((mscGraphSemantics P A).mscLanguage_iff G _).2 ⟨k, path, hacc, rfl⟩, hw⟩

/-- The chart of a walk with one edge pastes the chart of its second vertex after the chart of
its first. -/
example (P A : Type*) (G : Graph P A) (path : Fin 2 → G.Vertex) :
    G.pathChart 1 path = (G.chart (path 0)).paste (G.chart (path 1)) :=
  rfl

/-- The chart with no events. -/
def emptyChart (P A : Type*) : ChartData P A where
  Send := Empty
  Receive := Empty
  sendFintype := inferInstance
  receiveFintype := inferInstance
  matching := Equiv.refl Empty
  process := fun e => e.elim Empty.elim Empty.elim
  label := fun e => e.elim Empty.elim Empty.elim
  processLE := fun _ _ => True

/-- The chart with no events is valid, and so is its paste with itself. -/
example (P A : Type*) [Fintype P] :
    (emptyChart P A).Valid ∧ ((emptyChart P A).paste (emptyChart P A)).Valid := by
  have h : (emptyChart P A).Valid :=
    { labels := fun s => s.elim
      sameProcess := fun e => e.elim Empty.elim Empty.elim
      reflexive := fun _ => trivial
      transitive := fun _ _ _ _ _ => trivial
      antisymmetric := fun e => e.elim Empty.elim Empty.elim
      total := fun _ _ _ => Or.inl trivial
      partialOrder := ⟨{ le := fun _ _ => True
                         le_refl := fun _ => trivial
                         le_trans := fun _ _ _ _ _ => trivial
                         le_antisymm := fun e => e.elim Empty.elim Empty.elim },
        fun e => e.elim Empty.elim Empty.elim⟩
      fifo := fun s => s.elim }
  exact ⟨h, (mscGraphSemantics P A).paste_valid _ _ h h⟩

/-- The chart of one message `a` from process `p` to process `q`: one send, on `p`, one receive,
on `q`, and the identity relation as the process order. -/
def oneMessage {P A : Type*} (p q : P) (a : A) : ChartData P A where
  Send := Unit
  Receive := Unit
  sendFintype := inferInstance
  receiveFintype := inferInstance
  matching := Equiv.refl Unit
  process := Sum.elim (fun _ => p) (fun _ => q)
  label := Sum.elim (fun _ => .send p q a) (fun _ => .receive p q a)
  processLE := fun e e' => e = e'

/-- A causal chain of the one-message chart either stays at one event or runs from the send to the
receive. -/
theorem oneMessage_causal {P A : Type*} {p q : P} {a : A} {e e' : (oneMessage p q a).Event}
    (h : (oneMessage p q a).Causal e e') : e = e' ∨ e = .inl () ∧ e' = .inr () := by
  induction h with
  | single h =>
    rcases h with h | ⟨s, rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl⟩
  | tail _ h ih =>
    rcases h with rfl | ⟨s, rfl, rfl⟩
    · exact ih
    · rcases ih with rfl | ⟨-, h⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · cases h

/-- For two different processes, the one-message chart is valid. -/
theorem oneMessage_valid {P A : Type*} {p q : P} (a : A) (hpq : p ≠ q) :
    (oneMessage p q a).Valid where
  labels _ := ⟨p, q, a, rfl, rfl, rfl, rfl⟩
  sameProcess _ _ h := h ▸ rfl
  reflexive _ := rfl
  transitive _ _ _ h h' := h.trans h'
  antisymmetric _ _ h _ := h
  total e e' h := by
    rcases e with ⟨⟩ | ⟨⟩ <;> rcases e' with ⟨⟩ | ⟨⟩
    · exact Or.inl rfl
    · exact absurd h hpq
    · exact absurd h.symm hpq
    · exact Or.inl rfl
  partialOrder := ⟨{ le := (oneMessage p q a).Causal
                     le_refl := fun _ => .single (Or.inl rfl)
                     le_trans := fun _ _ _ h h' => h.trans h'
                     le_antisymm := fun e e' h h' => by
                       rcases oneMessage_causal h with h | ⟨rfl, rfl⟩
                       · exact h
                       · rcases oneMessage_causal h' with h' | ⟨h', -⟩ <;> cases h' },
    fun _ _ => Iff.rfl⟩
  fifo _ _ _ _ _ := rfl

/-- In the paste of the one-message chart with itself, the send of the first copy comes before the
send of the second on process `p`, and not the other way round. -/
example {P A : Type*} [Fintype P] (p q : P) (a : A) (hpq : p ≠ q) :
    ((oneMessage p q a).paste (oneMessage p q a)).Valid ∧
      ((oneMessage p q a).paste (oneMessage p q a)).processLE (.inl (.inl ())) (.inl (.inr ())) ∧
      ¬ ((oneMessage p q a).paste (oneMessage p q a)).processLE (.inl (.inr ())) (.inl (.inl ())) :=
  ⟨(mscGraphSemantics P A).paste_valid _ _ (oneMessage_valid a hpq) (oneMessage_valid a hpq), rfl,
    id⟩

end CSLibExtTest.ComputerScience.MSCGraphs
