/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Decidability.SetAutomaton

open SetAutomaton

-- An epsilon label leaves the input unchanged; a symbol label consumes exactly that symbol.
example : Reads (none : Option (Option Unit)) [none] [none] := rfl
example : Reads (some (some ())) [some (), none] [none] := rfl
example : Reads (some none : Option (Option Unit)) [none] [] := rfl
example : ¬ Reads (some none : Option (Option Unit)) [some (), none] [none] := by
  simp [Reads]

-- The initial configuration appends the right endmarker and starts with empty tape and storage.
example : (initialConfiguration false [(), ()] : Configuration Bool Unit Unit).input =
    [some (), some (), none] := rfl
example : (initialConfiguration false [()] : Configuration Bool Unit Unit).storage = ∅ := rfl

private def tapeOne (storage : Set (List Unit)) (h : storage.Finite) :
    Configuration Bool Unit Unit :=
  ⟨false, [none], [()], storage, h⟩

private def cleared (state : Bool) (storage : Set (List Unit)) (h : storage.Finite) :
    Configuration Bool Unit Unit :=
  ⟨state, [none], [], storage, h⟩

-- A write appends to the tape and keeps the storage.
example : Performs (.write true [(), ()]) (tapeOne ∅ Set.finite_empty)
    ⟨true, [none], [(), (), ()], ∅, Set.finite_empty⟩ := ⟨rfl, rfl, rfl⟩

-- Insertion adds the tape word to the storage and clears the tape.
example : Performs (.insert true) (tapeOne ∅ Set.finite_empty)
    (cleared true (insert [()] ∅) (Set.finite_empty.insert _)) := ⟨rfl, rfl, rfl⟩

-- Removal deletes the tape word from the storage and clears the tape.
example : Performs (.remove true) (tapeOne {[()]} (Set.finite_singleton _))
    (cleared true ({[()]} \ {[()]}) ((Set.finite_singleton _).subset Set.sdiff_subset)) := ⟨rfl, rfl, rfl⟩

-- A test moves to the positive state exactly when the tape word is stored.
example : Performs (.test true false) (tapeOne {[()]} (Set.finite_singleton _))
    (cleared true {[()]} (Set.finite_singleton _)) :=
  ⟨Or.inl ⟨Set.mem_singleton _, rfl⟩, rfl, rfl⟩
example : ¬ Performs (.test true false) (tapeOne ∅ Set.finite_empty)
    (cleared true ∅ Set.finite_empty) := by
  rintro ⟨⟨h, -⟩ | ⟨-, h⟩, -, -⟩
  · exact h
  · cases h
example : Performs (.test true false) (tapeOne ∅ Set.finite_empty)
    (cleared false ∅ Set.finite_empty) :=
  ⟨Or.inr ⟨Set.notMem_empty _, rfl⟩, rfl, rfl⟩

/-- One transition: from state `false`, on the right endmarker, write nothing and move to
`true`. -/
private def toyTransition : Bool → Option (Option Unit) → Action Bool Unit → Prop :=
  fun state label action => state = false ∧ label = some none ∧ action = .write true []

private theorem toyTransition_finite :
    {t : Bool × Option (Option Unit) × Action Bool Unit |
      toyTransition t.1 t.2.1 t.2.2}.Finite :=
  (Set.finite_singleton ((false, some none, .write true []) :
    Bool × Option (Option Unit) × Action Bool Unit)).subset (by
      rintro ⟨s, l, a⟩ ⟨rfl, rfl, rfl⟩
      rfl)

private def toy :=
  semantics Bool Unit Unit toyTransition toyTransition_finite false {true}

-- The toy automaton accepts the empty word: one step reads the endmarker and reaches `true`.
example : toy.1.accepts [] := by
  rw [toy.2.2.1]
  refine ⟨⟨true, [], [], ∅, Set.finite_empty⟩, Relation.ReflTransGen.single ?_, rfl, rfl⟩
  rw [toy.2.1]
  exact ⟨some none, .write true [], ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

-- No step leaves the state `true`, which has no transitions.
example (c c' : Configuration Bool Unit Unit) (h : c.state = true) : ¬ toy.1.step c c' := by
  rw [toy.2.1]
  rintro ⟨-, -, ⟨hs, -, -⟩, -, -⟩
  simp [h] at hs

-- A step needs a transition whose label matches the unread input.
example : ¬ toy.1.step (initialConfiguration false [()])
    ⟨true, [some (), none], [], ∅, Set.finite_empty⟩ := by
  rw [toy.2.1]
  rintro ⟨-, -, ⟨-, rfl, -⟩, h, -⟩
  simp [Reads, initialConfiguration] at h

-- The toy automaton is deterministic: one action per state and label, and no epsilon moves.
example : toy.1.deterministic := by
  rw [toy.2.2.2]
  constructor
  · rintro s l a b ⟨-, -, rfl⟩ ⟨-, -, rfl⟩
    rfl
  · rintro s e a act ⟨-, ⟨⟩, -⟩

/-- Two writes from the same state on the same label. -/
private def branching : Bool → Option (Option Unit) → Action Bool Unit → Prop :=
  fun state label action => state = false ∧ label = some none ∧
    (action = .write true [] ∨ action = .write false [])

private theorem branching_finite :
    {t : Bool × Option (Option Unit) × Action Bool Unit |
      branching t.1 t.2.1 t.2.2}.Finite :=
  ((Set.finite_singleton ((false, some none, .write true []) :
    Bool × Option (Option Unit) × Action Bool Unit)).insert
      (false, some none, .write false [])).subset (by
      rintro ⟨s, l, a⟩ ⟨rfl, rfl, rfl | rfl⟩
      · exact Or.inr rfl
      · exact Or.inl rfl)

-- Two actions for one state and label make the automaton nondeterministic.
example :
    ¬ (semantics Bool Unit Unit branching branching_finite false {true}).1.deterministic := by
  rw [(semantics Bool Unit Unit branching branching_finite false {true}).2.2.2]
  rintro ⟨h, -⟩
  have := h false (some none) (.write true []) (.write false [])
    ⟨rfl, rfl, Or.inl rfl⟩ ⟨rfl, rfl, Or.inr rfl⟩
  simp at this
