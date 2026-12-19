/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCTableau

open Cslib.Logic.Modal.ALC Cslib.Logic.Modal.ALC.TableauWanted
open scoped Cslib.Logic

-- An empty ABox is one open branch, not an empty collection of branches.
example : Run ([] : ABox Bool Unit ℕ) true := by
  refine ⟨by simp [NNFBox], {[]}, .refl, ?_, ?_⟩
  · simp only [Terminal, Finset.mem_singleton, forall_eq, Complete]
    rintro ⟨_, h⟩
    cases h <;> simp_all
  · simp [Accepts, Open, Closed]

-- An atomic clash at the same individual forces a negative answer without an expansion.
example : Run ([.concept (.atom true) 0, .concept (.not (.atom true)) 0] : ABox Bool Unit ℕ)
    false := by
  refine ⟨?_, _, .refl, ?_, ?_⟩
  · intro C x hx
    simp at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .atom true
    · exact .negAtom true
  · simp only [Terminal, Finset.mem_singleton, forall_eq, Complete]
    rintro ⟨_, h⟩
    cases h with
    | conj h _ | disj h _ _ | existsRole h _ _ | forallRole h _ _ =>
      rcases List.mem_cons.mp h with h | h
      · cases h
      · cases List.mem_singleton.mp h
  · simp [Accepts, Open, Closed]

-- A concept query for a disjunction branches, replacing rather than retaining the root.
open scoped Classical in
example :
    let C : Concept Bool Unit := .or (.atom true) (.atom false)
    Step (initialConcept C 0)
      { ([.concept (.atom true) 0, .concept C 0] : ABox Bool Unit ℕ),
        [.concept (.atom false) 0, .concept C 0] } := by
  dsimp only
  refine ⟨_, Finset.mem_singleton_self _, _, .disj (C := .atom true) (D := .atom false)
    (x := 0) (by simp) (by simp) (by simp), ?_⟩
  simp [initialConcept]

-- The conjunction rule still applies if just one conjunct is present.
example :
    let C : Concept Bool Unit := .atom true
    let D : Concept Bool Unit := .atom false
    let A : ABox Bool Unit ℕ := [.concept (C.and D) 0, .concept C 0]
    Expansion Bool Unit A [[.concept C 0, .concept D 0] ++ A] := by
  dsimp only
  apply Expansion.conj (by simp)
  rintro ⟨_, h⟩
  rcases List.mem_cons.mp h with h | h
  · cases h
  · cases List.mem_singleton.mp h

-- A role target that lacks the filler does not supply a witness for the existential.
example :
    let C : Concept Bool Unit := .atom false
    let A : ABox Bool Unit ℕ := [.concept (d⟨()⟩C) 0, .role () 0 1]
    Expansion Bool Unit A [[.concept C 2, .role () 0 2] ++ A] := by
  dsimp only
  apply Expansion.existsRole
  · simp
  · rintro ⟨z, hz, _⟩
    rcases List.mem_cons.mp hz with h | h
    · cases h
    · cases List.mem_singleton.mp h
  · simp [Fresh]

-- An edge makes the universal restriction applicable, even without an existential.
example :
    let C : Concept Bool Unit := .atom false
    let A : ABox Bool Unit ℕ := [.concept (d[()]C) 0, .role () 0 1]
    ¬ Complete A := by
  intro C A h
  apply h
  exact ⟨_, .forallRole (C := C) (r := ()) (x := 0) (y := 1) (by simp [A]) (by simp [A])
    (by simp [A])⟩

-- Pushing negation through an existential restriction flips the modality and the atom.
example : normalize false true (d⟨()⟩(.atom true : Concept Bool Unit)).not =
    (d[()](.not (.atom true) : Concept Bool Unit), 10) := rfl
