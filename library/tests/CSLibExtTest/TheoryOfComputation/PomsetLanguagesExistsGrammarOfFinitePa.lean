/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.PomsetLanguagesExistsGrammarOfFinitePa

/-!
# Tests for grammars of finite pomset automata

A two-state two-letter pomset automaton over `Fin 2` whose every transition accepts:
letter, sequential and parallel traces from the non-accepting state, and the empty trace
from the accepting state, all land in the grammar language. A second automaton over
`Fin 2` whose every transition from `0` rejects shows the other direction: a letter
outside its language is outside the grammar language.
-/

namespace CSLibExtTest.TheoryOfComputation.PomsetLanguagesExistsGrammarOfFinitePa

open Cslib.Pomset

/-- A two-state two-letter automaton accepting every letter, sequential and fork step. -/
private def testPA : PA (Fin 2) (Fin 2) where
  final := {1}
  delta := fun _ _ => 1
  gamma := fun _ _ _ => 1

/-- The grammar for `testPA` at `0` accepts the letter `0`. -/
example : ∃ (n : ℕ) (G : Grammar (Fin n) (Fin 2)),
    G.language = testPA.language 0 ∧ atom 0 ∈ G.language := by
  obtain ⟨n, G, hG⟩ := exists_grammar_of_finite_pa testPA 0
  refine ⟨n, G, hG, ?_⟩
  rw [hG]
  exact ⟨1, rfl, PA.Trace.letter 0 0⟩

/-- The grammar for `testPA` at `0` accepts a sequential product of two letters. -/
example : ∃ (n : ℕ) (G : Grammar (Fin n) (Fin 2)),
    G.language = testPA.language 0 ∧ seq (atom 0) (atom 1) ∈ G.language := by
  obtain ⟨n, G, hG⟩ := exists_grammar_of_finite_pa testPA 0
  refine ⟨n, G, hG, ?_⟩
  rw [hG]
  exact ⟨1, rfl, PA.Trace.seq (PA.Trace.letter 0 0) (PA.Trace.letter 1 1)⟩

/-- The grammar for `testPA` at `0` accepts a parallel product of two letters. -/
example : ∃ (n : ℕ) (G : Grammar (Fin n) (Fin 2)),
    G.language = testPA.language 0 ∧ par (atom 0) (atom 1) ∈ G.language := by
  obtain ⟨n, G, hG⟩ := exists_grammar_of_finite_pa testPA 0
  refine ⟨n, G, hG, ?_⟩
  rw [hG]
  exact ⟨1, rfl, PA.Trace.fork 0 (PA.Trace.letter 0 0) rfl (PA.Trace.letter 1 1) rfl⟩

/-- The grammar for `testPA` at the accepting state `1` accepts the empty pomset. -/
example : ∃ (n : ℕ) (G : Grammar (Fin n) (Fin 2)),
    G.language = testPA.language 1 ∧ empty ∈ G.language := by
  obtain ⟨n, G, hG⟩ := exists_grammar_of_finite_pa testPA 1
  refine ⟨n, G, hG, ?_⟩
  rw [hG]
  exact ⟨1, rfl, PA.Trace.empty 1⟩

/-- A two-state automaton rejecting from `0`: every letter and fork step stays at `0`. -/
private def rejectPA : PA (Fin 2) (Fin 2) where
  final := {1}
  delta := fun _ _ => 0
  gamma := fun _ _ _ => 0

/-- Every trace of `rejectPA` from `0` ends at `0`, by induction on traces. -/
private theorem rejectPA_trace_from_zero {q : Fin 2} {u : Pom (Fin 2)} {r : Fin 2}
    (h : rejectPA.Trace q u r) : q = 0 → r = 0 := by
  induction h with
  | empty q => intro hq; exact hq
  | letter q a => intro _; rfl
  | seq h1 h2 ih1 ih2 => intro hp; exact ih2 (ih1 hp)
  | fork q h1 _ h2 _ _ _ => intro _; rfl

/-- The grammar for `rejectPA` at `0` rejects the letter `0`. -/
example : ∃ (n : ℕ) (G : Grammar (Fin n) (Fin 2)),
    G.language = rejectPA.language 0 ∧ atom 0 ∉ G.language := by
  obtain ⟨n, G, hG⟩ := exists_grammar_of_finite_pa rejectPA 0
  refine ⟨n, G, hG, ?_⟩
  rw [hG]
  rintro ⟨r, hr, htr⟩
  have h0 : r = 0 := rejectPA_trace_from_zero htr rfl
  subst h0
  exact Fin.zero_ne_one hr

end CSLibExtTest.TheoryOfComputation.PomsetLanguagesExistsGrammarOfFinitePa
