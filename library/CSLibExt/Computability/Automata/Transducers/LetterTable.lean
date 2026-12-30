/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.RationalRelation
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic

/-! # The finite letter-input table of a normalized transducer

Source: Berstel, *Transductions and Context-Free Languages*, electronic edition,
<http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>, IV.1.
-/

@[expose] public section

namespace Cslib.Automata.LetterTransducer

variable {Q A B : Type*}

/-- A finite-word transducer table in which each transition reads one input
letter and writes a finite word, including possibly the empty output word.
Multiple output labels on one triple are permitted before functionality is tested.
The designated initial state and final-state test describe acceptance.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
III.6 and IV.1, pp. 84–86. -/
structure Table (Q A B : Type*) where
  start : Q
  final : Q → Bool
  edge : Q → A → Q → Finset (List B)

/-- The table's labelled transition system. Labels contain one input
symbol and the entire output word of a transition.

Derived here to reuse CSLib multistep paths.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
III.6 and IV.1. -/
def Table.lts (T : Table Q A B) : LTS Q (A × List B) :=
  ⟨fun p l q => l.2 ∈ T.edge p l.1 q⟩

/-- The finite word-to-word path relation for an arbitrary pair of endpoints.
It records ordinary concatenation of the output words in path order.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
III.6, Eq. (6.2), and IV.1. -/
def Table.Produces (T : Table Q A B) (p q : Q) (w : List A) (v : List B) : Prop :=
  ∃ l, T.lts.MTr p l q ∧ l.map Prod.fst = w ∧ l.flatMap Prod.snd = v

/-- The zero-step path stays at its initial state and writes nothing.

Derived here from the pinned `MTr` empty-path rule.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, identity matrix. -/
theorem Table.produces_nil (T : Table Q A B) (p q : Q) (v : List B) :
    T.Produces p q [] v ↔ p = q ∧ v = [] := by
  constructor
  · rintro ⟨l, hp, hi, ho⟩
    have hl : l = [] := List.map_eq_nil_iff.mp hi
    subst l
    exact ⟨(LTS.MTr.nil_iff ..).1 hp, ho.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], .refl, rfl, rfl⟩

/-- On a nonempty input, a path takes one step labeled with the first
letter, then reads the rest from its intermediate state.

Derived here by decomposing a pinned multistep path.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
III.6 and IV.1. -/
theorem Table.produces_cons (T : Table Q A B) (p q : Q) (a : A) (w : List A) (v : List B) :
    T.Produces p q (a :: w) v ↔ ∃ r u z, u ∈ T.edge p a r ∧ T.Produces r q w z ∧ u ++ z = v := by
  constructor
  · rintro ⟨l, hp, hi, ho⟩
    cases l with
    | nil => cases hi
    | cons x l =>
      obtain ⟨ha, hw⟩ := List.cons.inj hi
      obtain ⟨r, hr, ht⟩ := LTS.MTr.cons_iff.mp hp
      exact ⟨r, x.2, l.flatMap Prod.snd, ha ▸ hr, ⟨l, ht, hw, rfl⟩, ho⟩
  · rintro ⟨r, u, z, hu, ⟨l, h, hw, hz⟩, rfl⟩
    exact ⟨(a, u) :: l, .stepL hu h, congrArg (a :: ·) hw, congrArg (u ++ ·) hz⟩

/-- Concatenating composable paths concatenates both their input and output.

Derived here from the CSLib multistep composition law.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
III.6, path labeling. -/
theorem Table.Produces.append {T : Table Q A B} {p r q : Q} {w w' : List A} {v v' : List B}
    (h : T.Produces p r w v) (h' : T.Produces r q w' v') :
    T.Produces p q (w ++ w') (v ++ v') := by
  obtain ⟨l, h, rfl, rfl⟩ := h
  obtain ⟨l', h', rfl, rfl⟩ := h'
  exact ⟨l ++ l', LTS.MTr.comp _ h h', List.map_append, List.flatMap_append ..⟩

/-- A state is useful in the trim table if it is reachable from the start
and can reach some final state. `Trim` requires this of every state.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, normalized representations and Proposition 1.1. -/
def Table.Trim (T : Table Q A B) : Prop := ∀ p,
  (∃ w v, T.Produces T.start p w v) ∧
  (∃ q w v, T.final q = true ∧ T.Produces p q w v)

/-- The recognized graph is single-valued: accepting paths with the same
input must have identical outputs. Missing inputs are allowed.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, definition of rational function. -/
def Table.Functional (T : Table Q A B) : Prop := ∀ w v v' q q',
  T.final q = true → T.final q' = true →
  T.Produces T.start q w v → T.Produces T.start q' w v' → v = v'

/-- All matrix entries are single-valued at every input, whether or not
the endpoints themselves are initial or final.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Proposition 1.1. -/
def Table.EntryFunctional (T : Table Q A B) : Prop := ∀ p q w v v',
  T.Produces p q w v → T.Produces p q w v' → v = v'

/-- In a trim table, functionality of the realized graph implies that
all matrix entries are single-valued. An entry conflict can be extended
on both sides by the same paths; free words cancel on both sides.

Derived here by padding the two conflicting paths with the same endpoints.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Proposition 1.1. -/
theorem Table.entryFunctional_of_functional {T : Table Q A B} (hT : T.Trim)
    (h : T.Functional) : T.EntryFunctional := by
  intro p q w v v' hv hv'
  obtain ⟨x, u, hpre⟩ := (hT p).1
  obtain ⟨r, y, z, hr, hpost⟩ := (hT q).2
  have he := h _ _ _ r r hr hr ((hpre.append hv).append hpost) ((hpre.append hv').append hpost)
  exact (List.append_right_inj u).1 ((List.append_left_inj z).1 he)

/-- The outputs for an input between specified endpoints, computed by
finite union over intermediate states and their possible step outputs.
Duplicate paths with the same output create only one entry.

Derived here as an executable evaluation of the matrix entries.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Theorem 1.2. -/
def Table.outputs [Fintype Q] [DecidableEq Q] [DecidableEq B] (T : Table Q A B)
    (p q : Q) : List A → Finset (List B)
  | [] => if p = q then {[]} else ∅
  | a :: w => Finset.univ.biUnion fun r =>
    (T.edge p a r).biUnion fun u => (T.outputs r q w).image (u ++ ·)

/-- Evaluation enumerates exactly the output words of paths with the
specified endpoints.

Derived here by induction on the input word.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Theorem 1.2. -/
theorem Table.mem_outputs_iff [Fintype Q] [DecidableEq Q] [DecidableEq B] (T : Table Q A B)
    (p q : Q) (w : List A) (v : List B) : v ∈ T.outputs p q w ↔ T.Produces p q w v := by
  induction w generalizing p v with
  | nil => simp only [outputs, produces_nil]; split <;> simp_all
  | cons a w ih =>
    simp only [outputs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      produces_cons, ih]
    constructor
    · rintro ⟨r, u, hu, z, hz, hv⟩
      exact ⟨r, u, z, hu, hz, hv⟩
    · rintro ⟨r, u, z, hu, hz, hv⟩
      exact ⟨r, u, hu, z, hz, hv⟩

end Cslib.Automata.LetterTransducer
