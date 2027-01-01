/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.AutomatedReasoning.StringConstraints.ConcatenationAndTransducers

/-!
# String constraints with concatenation and transducers: tests

The alphabet is `Bool` and the variables are natural numbers. The tests check

* the empty concatenation, a repeated variable and a constant word;
* a transducer with empty output words, which erases the letter `true`;
* a transducer with empty input words, which relates one word to several;
* a transducer with no final state, whose atom no assignment satisfies;
* the language of an automaton without ε-moves, the words that label a path between listed states;
* a constraint with a solution, and one without because its regular part contradicts itself;
* a word equation through a fresh variable.
-/

namespace CSLibExtTest.AutomatedReasoning.StringConstraints.ConcatenationAndTransducers

open Cslib.Automata Cslib.AutomatedReasoning.StringConstraints

/-! ### Concatenation and constant words -/

-- The empty concatenation asks for the empty word.
example (ι : ℕ → List Bool) : (RelationalAtom.concat 0 []).Holds ι ↔ ι 0 = [] := Iff.rfl

-- A variable may occur twice, on either side.
example (ι : ℕ → List Bool) : (RelationalAtom.concat 0 [1, 1]).Holds ι ↔ ι 0 = ι 1 ++ ι 1 := by
  simp [RelationalAtom.Holds]

example : (RelationalAtom.concat 0 [0, 1]).Holds fun v : ℕ => if v = 0 then [true] else [] := by
  simp [RelationalAtom.Holds]

example (ι : ℕ → List Bool) :
    (RelationalAtom.const 0 [true, false]).Holds ι ↔ ι 0 = [true, false] := Iff.rfl

/-! ### Transducers -/

/-- One state, which erases `true` and copies `false`. -/
private def erase : EncodedTransducer Bool Bool :=
  ⟨1, 0, [0], [(0, (.ofList [true], .ofList []), 0), (0, (.ofList [false], .ofList [false]), 0)]⟩

/-- One state, which reads nothing and writes any number of letters `true`. -/
private def pump : EncodedTransducer Bool Bool :=
  ⟨1, 0, [0], [(0, (.ofList [], .ofList [true]), 0)]⟩

/-- The transducer `erase` without its final state. -/
private def noFinal : EncodedTransducer Bool Bool := { erase with accept := [] }

-- Along the transitions for `true`, `false`, `true`.
private theorem erase_holds {ι : ℕ → List Bool} (hx : ι 0 = [true, false, true])
    (hy : ι 1 = [false]) : (RelationalAtom.transduce erase 0 1).Holds ι := by
  rw [RelationalAtom.Holds, hx, hy, WordTransducer.mem_realized_iff]
  refine ⟨(0 : Fin 1), rfl, (0 : Fin 1), List.mem_singleton_self _, [(.ofList [true], .ofList []),
    (.ofList [false], .ofList [false]), (.ofList [true], .ofList [])], ?_, rfl⟩
  exact .stepL List.mem_cons_self (.stepL (List.mem_cons_of_mem _ List.mem_cons_self)
    (.stepL List.mem_cons_self .refl))

-- The same variable may occur in both places: the empty path relates the empty word to itself.
example {ι : ℕ → List Bool} (h : ι 0 = []) : (RelationalAtom.transduce erase 0 0).Holds ι := by
  rw [RelationalAtom.Holds, h, WordTransducer.mem_realized_iff]
  exact ⟨(0 : Fin 1), rfl, (0 : Fin 1), List.mem_singleton_self _, [], .refl, rfl⟩

-- `pump` relates the empty word to more than one word: its atom is no functional assignment.
example : ∀ w ∈ [[], [true]], (RelationalAtom.transduce pump 0 1).Holds
    fun v : ℕ => if v = 0 then [] else w := by
  intro w hw
  rw [RelationalAtom.Holds, WordTransducer.mem_realized_iff]
  rcases List.mem_pair.1 hw with rfl | rfl
  · exact ⟨(0 : Fin 1), rfl, (0 : Fin 1), List.mem_singleton_self _, [], .refl, rfl⟩
  · exact ⟨(0 : Fin 1), rfl, (0 : Fin 1), List.mem_singleton_self _, [(.ofList [], .ofList [true])],
      .stepL List.mem_cons_self .refl, rfl⟩

-- Without a final state, nothing is related, not even two empty words.
example (ι : ℕ → List Bool) : ¬ (RelationalAtom.transduce noFinal 0 1).Holds ι := by
  rw [RelationalAtom.Holds, WordTransducer.mem_realized_iff]
  rintro ⟨_, _, _, h, _⟩
  exact List.not_mem_nil h

/-! ### Regular constraints and solutions -/

-- Without ε-moves, an encoded automaton accepts the words that label a path from one of its start
-- states to one of its accepting states along its transitions.
example {N : EncodedNFA Bool} (h : N.eps = []) (w : List Bool) :
    let M : NFA Bool ℕ := ⟨fun s a => {t | ((s, a), t) ∈ N.trans}, {s | s ∈ N.start},
      {s | s ∈ N.accept}⟩
    w ∈ N.language ↔ ∃ s ∈ N.start, ∃ t ∈ N.accept, Nonempty (M.Path s t w) := by
  intro M
  have hM : N.toεNFA = M.toεNFA := by
    simp only [EncodedNFA.toεNFA, NFA.toεNFA, h, M]
    congr 1
    funext s o
    cases o <;> simp
  rw [EncodedNFA.language, hM, NFA.toεNFA_correct]
  exact NFA.accepts_iff_exists_path

/-- The words over `false` alone. -/
private def onlyFalse : EncodedNFA Bool := ⟨[0], [0], [((0, false), 0)], []⟩

/-- `x₁ = erase(x₀) ∧ x₀ = tft ∧ x₁ ∈ f* ∧ ¬ x₀ ∈ f*`. -/
private def solvable : StringConstraint Bool ℕ where
  relational := [.transduce erase 0 1, .const 0 [true, false, true]]
  regular := .and (.mem 1 onlyFalse rfl) (.not (.mem 0 onlyFalse rfl))

example : solvable.Satisfiable := by
  refine ⟨fun v => if v = 0 then [true, false, true] else [false], ?_, ?_⟩
  · intro a ha
    rcases List.mem_pair.1 ha with rfl | rfl
    · exact erase_holds rfl rfl
    · rfl
  · exact ⟨by change [false] ∈ onlyFalse.language; decide,
      by change [true, false, true] ∉ onlyFalse.language; decide⟩

-- With no relational atom, a contradictory regular constraint still has no solution.
example (N : EncodedNFA Bool) (h : N.eps = []) :
    ¬ (⟨[], .and (.mem 0 N h) (.not (.mem 0 N h))⟩ : StringConstraint Bool ℕ).Satisfiable :=
  fun ⟨_, _, hP, hN⟩ => hN hP

-- A disjunction of an atom and its negation holds for every assignment.
example (N : EncodedNFA Bool) (h : N.eps = []) (ι : ℕ → List Bool) :
    (RegularConstraint.or (.mem 0 N h) (.not (.mem 0 N h))).Holds ι := Classical.em _

/-! ### Word equations -/

-- The equation `x₀ x₁ = x₁ x₀` through the fresh variable `x₂`.
example (ι : ℕ → List Bool) : (∃ κ : ℕ → List Bool, (∀ v, v ≠ 2 → κ v = ι v) ∧
    (RelationalAtom.concat 2 [0, 1]).Holds κ ∧ (RelationalAtom.concat 2 [1, 0]).Holds κ) ↔
      ι 0 ++ ι 1 = ι 1 ++ ι 0 := by
  rw [RelationalAtom.exists_holds_concat_iff ι (by decide) (by decide)]
  simp

end CSLibExtTest.AutomatedReasoning.StringConstraints.ConcatenationAndTransducers
