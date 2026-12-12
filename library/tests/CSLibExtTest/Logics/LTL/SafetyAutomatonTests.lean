/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.SafetyAutomaton

namespace Cslib.LTL.SafetyAutomatonTests

open Cslib.LTL Cslib.Automata

/-- `G (p ∨ X q)`, a formula of the general safety fragment that the restricted fragment
`Cslib.LTL.Safety` cannot state. -/
def alwaysOrNext : SafetyExt (Fin 2) :=
  .always (.or (.prop (.atom 0)) (.next (.prop (.atom 1))))

/-- The theorem applies to `G (p ∨ X q)`. -/
example :
    ∃ (S : Type) (_ : Finite S) (a : NA.Buchi S (Set (Fin 2))),
      ωAcceptor.language a = Word.language (fun s a => a ∈ s) alwaysOrNext.toLTL ∧
        a.accept = Set.univ :=
  SafetyAutomatonWanted.safety_automaton_wanted _

/-- With every state accepting, the automaton for `G p` accepts a word exactly when it has an
infinite run on it: it has a run on the word `{p} {p} {p} …` and none on `∅ ∅ ∅ …`. -/
example :
    ∃ (S : Type) (_ : Finite S) (a : NA.Buchi S (Set (Fin 1))),
      (∃ ss, a.Run (ωSequence.const {0}) ss) ∧ ¬ ∃ ss, a.Run (ωSequence.const ∅) ss := by
  obtain ⟨S, hS, a, ha, hacc⟩ :=
    SafetyAutomatonWanted.safety_automaton_wanted (SafetyExt.always (.prop (.atom (0 : Fin 1))))
  have hrun : ∀ xs, (∃ ss, a.Run xs ss) ↔ ∀ k, 0 ∈ xs k := by
    intro xs
    have h := congrArg (xs ∈ ·) ha
    simp only [ωAcceptor.mem_language, Word.mem_language, SafetyExt.toLTL, PropFormula.toLTL,
      Word.Satisfies.always_iff, eq_iff_iff] at h
    simp only [Word.SatisfiesAt, Word.Satisfies, ωSequence.get_drop, add_zero] at h
    have h' : (∃ ss, a.Run xs ss ∧ ∃ᶠ k in Filter.atTop, ss k ∈ a.accept) ↔ ∀ k, 0 ∈ xs k := h
    simpa [hacc, Filter.atTop_neBot] using h'
  refine ⟨S, hS, a, (hrun _).mpr fun k => ?_, fun h => ?_⟩
  · simp [ωSequence.const]
  · simpa [ωSequence.const] using (hrun _).mp h 0

/-- The theorem also applies over a higher universe of atoms. -/
example :
    ∃ (S : Type) (_ : Finite S) (a : NA.Buchi S (Set Type)),
      ωAcceptor.language a =
          Word.language (fun s a => a ∈ s) (SafetyExt.next (.prop (.atom ℕ))).toLTL ∧
        a.accept = Set.univ :=
  SafetyAutomatonWanted.safety_automaton_wanted _

end Cslib.LTL.SafetyAutomatonTests
