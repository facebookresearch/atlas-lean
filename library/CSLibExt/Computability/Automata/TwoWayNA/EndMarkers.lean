/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.BlindAlternatingFiniteAutomata
public import Cslib.Computability.Automata.TwoWayNA.Basic
public import Mathlib.Computability.NFA

/-!
# Two-way automata on words with end-markers

Use the configuration transitions of `TwoWayNA`, not its acceptance predicate: a final
configuration must scan the last cell rather than stand beyond it. Numbering the states
and letters lets a transducer read and write explicit transition tables. The codes describe
finite relations extensionally; computing a translation is a separate requirement on a
machine operating on the resulting bit strings.
-/

public section

namespace Cslib.Automata.TwoWayNA

open BlindAlternatingFiniteAutomataWanted (markedInput)

variable {n k : ℕ}

/-- **Restrictions for two-way automata with end-markers.** There is exactly one initial
state. No transition leaves the head stationary, moves left on the left marker or moves
right on the right marker. The markers are the extra symbols numbered zero and one,
respectively, disjoint from the ordinary letters. -/
def IsEndMarked {Q : Type*} (A : TwoWayNA Q (Fin k ⊕ Fin 2)) : Prop :=
  (∃ q, A.start = {q}) ∧ ∀ p q, (∀ a, ¬ A.Tr p a 0 q) ∧
    ¬ A.Tr p (.inr 0) .neg q ∧ ¬ A.Tr p (.inr 1) .pos q

lemma isEndMarked_iff {Q : Type*} (A : TwoWayNA Q (Fin k ⊕ Fin 2)) :
    A.IsEndMarked ↔ (∃ q, A.start = {q}) ∧ ∀ p q, (∀ a, ¬ A.Tr p a 0 q) ∧
      ¬ A.Tr p (.inr 0) .neg q ∧ ¬ A.Tr p (.inr 1) .pos q := Iff.rfl

/-- **Language with acceptance on the right marker.** Frame the word by the left and right
markers, in that order. Start in an initial state at the left marker. Each step follows a
transition for the scanned symbol and displaces the head by the indicated sign. A finite
run must reach a final state at the right marker, even if further moves are available.
For the empty word the two markers are adjacent. -/
def markedLanguage {Q : Type*} (A : TwoWayNA Q (Fin k ⊕ Fin 2)) : Language (Fin k) :=
  {w | let R := A.toCfgNA (markedInput w)
       ∃ c ∈ R.start, ∃ d moves, R.MTr c moves d ∧ d.state ∈ A.accept ∧ d.pos.val = w.length + 1}

lemma mem_markedLanguage_iff {Q : Type*} (A : TwoWayNA Q (Fin k ⊕ Fin 2)) (w : List (Fin k)) :
    w ∈ A.markedLanguage ↔
      let R := A.toCfgNA (markedInput w)
      ∃ c ∈ R.start, ∃ d moves, R.MTr c moves d ∧ d.state ∈ A.accept ∧ d.pos.val = w.length + 1 :=
  Iff.rfl

open Classical in
/-- **Header of a finite automaton table.** For $k$ letters and $n$ states, write $k$ ones
and a zero, then $n$ ones and a zero. Append the characteristic vectors of the initial
and final state sets, each in increasing state order. -/
noncomputable def tableHeader (k : ℕ) (initial final : Set (Fin n)) : List Bool :=
  List.replicate k true ++ [false] ++ List.replicate n true ++ [false] ++
    (List.finRange n).map (fun q => decide (q ∈ initial)) ++
    (List.finRange n).map (fun q => decide (q ∈ final))

open Classical in
lemma tableHeader_def (k : ℕ) (initial final : Set (Fin n)) :
    tableHeader k initial final =
      List.replicate k true ++ [false] ++ List.replicate n true ++ [false] ++
        (List.finRange n).map (fun q => decide (q ∈ initial)) ++
        (List.finRange n).map (fun q => decide (q ∈ final)) := by rfl

open Classical in
/-- **Input table of a two-way automaton.** After the header for the ordinary alphabet
and state sets, give one transition bit per source state, scanned symbol, direction and
next state, in that nesting order. States and ordinary letters are in increasing order;
the left and right markers bracket the letters. Directions are left then right; the code
is for machines without stationary moves. -/
noncomputable def markedCode (A : TwoWayNA (Fin n) (Fin k ⊕ Fin 2)) : List Bool :=
  tableHeader k A.start A.accept ++ (List.finRange n).flatMap fun p =>
    (markedInput (List.finRange k)).flatMap fun a =>
      [SignType.neg, SignType.pos].flatMap fun s =>
        (List.finRange n).map fun q => decide (A.Tr p a s q)

open Classical in
lemma markedCode_def (A : TwoWayNA (Fin n) (Fin k ⊕ Fin 2)) :
    A.markedCode = tableHeader k A.start A.accept ++ (List.finRange n).flatMap fun p =>
      (markedInput (List.finRange k)).flatMap fun a =>
        [SignType.neg, SignType.pos].flatMap fun s =>
          (List.finRange n).map fun q => decide (A.Tr p a s q) := by rfl

open Classical in
/-- **Output table of a one-way automaton.** After the header for the alphabet and state
sets, append one bit for each possible transition, ordered first by source state, then
by input letter, then by target state, with each index increasing. -/
noncomputable def oneWayCode (B : NFA (Fin k) (Fin n)) : List Bool :=
  tableHeader k B.start B.accept ++ (List.finRange n).flatMap fun p =>
    (List.finRange k).flatMap fun a =>
      (List.finRange n).map fun q => decide (q ∈ B.step p a)

open Classical in
lemma oneWayCode_def (B : NFA (Fin k) (Fin n)) :
    oneWayCode B = tableHeader k B.start B.accept ++ (List.finRange n).flatMap fun p =>
      (List.finRange k).flatMap fun a =>
        (List.finRange n).map fun q => decide (q ∈ B.step p a) := by rfl

end Cslib.Automata.TwoWayNA
