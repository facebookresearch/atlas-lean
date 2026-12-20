/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.NormalProgram.ClarkCompletion

/-!
# Tests for the Clark completion

The value of `clark_completion` unfolds to the image of the atom set under the completion map.
Lifschitz's example (49) checks the three formulas of its completion.
-/

@[expose] public section

namespace CSLibExtTest.Languages.LogicProgramming.NormalProgram.ClarkCompletion

open Cslib.LogicProgramming WantedExt.Logic.ClarkCompletionWanted

open Classical in
/-- The completion of `P` over `A` is the image of `A` under the map sending an atom `a` to the
predicate `I ↦ (a ∈ I ↔ ∃ r ∈ P, r.head = a ∧ r.BodyHolds I)`. -/
example {α : Type} (P : NormalProgram α) (A : Finset α) (h : P.atoms ⊆ A) :
    (clark_completion P A h).1 =
      A.image fun a I => (a ∈ I ↔ ∃ r ∈ P, r.head = a ∧ r.BodyHolds I) :=
  rfl

open Classical in
/-- Lifschitz's example (49): over the atoms `p`, `q` and `r`, the completion of the program
`p ← not q`, `q ← not r` is made of `p ↔ ¬q`, `q ↔ ¬r` and `r ↔ false` (V. Lifschitz,
*Foundations of logic programming* (1996), §3.8, p. 38). Each of these three formulas, read as a
predicate on sets of atoms, belongs to `clark_completion`. -/
example {α : Type} (p q r : α) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (P : NormalProgram α)
    (hP : P = {⟨p, ∅, {q}⟩, ⟨q, ∅, {r}⟩}) (A : Finset α) (hA : A = {p, q, r})
    (h : P.atoms ⊆ A) :
    (fun I : Set α => (p ∈ I ↔ q ∉ I)) ∈ (clark_completion P A h).1 ∧
      (fun I : Set α => (q ∈ I ↔ r ∉ I)) ∈ (clark_completion P A h).1 ∧
      (fun I : Set α => (r ∈ I ↔ False)) ∈ (clark_completion P A h).1 := by
  subst hP hA
  refine ⟨((clark_completion _ _ h).2 _).2 ⟨p, by simp, ?_⟩,
    ((clark_completion _ _ h).2 _).2 ⟨q, by simp, ?_⟩,
    ((clark_completion _ _ h).2 _).2 ⟨r, by simp, ?_⟩⟩
  · funext I
    simp [GroundRule.BodyHolds, or_and_right, exists_or, hpq.symm]
  · funext I
    simp [GroundRule.BodyHolds, or_and_right, exists_or, hpq]
  · funext I
    simp [GroundRule.BodyHolds, or_and_right, exists_or, hpr, hqr]

end CSLibExtTest.Languages.LogicProgramming.NormalProgram.ClarkCompletion
