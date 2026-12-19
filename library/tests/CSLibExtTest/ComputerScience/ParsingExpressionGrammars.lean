/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.ParsingExpressionGrammars

/-!
# Parsing expression grammars tests

Checks of `Cslib.PEG.parsingExpressionGrammars` on a two-terminal grammar
whose start expression sequences two terminals: leastness applied to a star
derivation with a failing premise, prefix consumption for a nonterminal
derivation, matching of the start expression on an accepted input and failure
on a rejected input, handling and completeness, a not-predicate match,
language membership, the parsing-expression-language characterization of the
grammar's language, derived syntax on concrete expressions, and the
any-terminal choice.

## References

* Bryan Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic
  Foundation*, POPL 2004, §§3.1–3.4, <https://bford.info/pub/lang/peg.pdf>.
-/

public section

namespace CSLibExtTest.ComputerScience.ParsingExpressionGrammars

open Cslib.PEG
open scoped Cslib.PEG

private def testGrammar : Grammar Bool where
  NT := Unit
  rules := fun _ => .terminal true
  start := .seq (.terminal true) (.terminal false)

example (r : Expr Bool testGrammar.NT → List Bool → Nat → Option (List Bool) → Prop)
    (hr : Cslib.PEG.ClosedUnderRules testGrammar.rules r) :
    r (.star (.terminal false)) [true] 2 (some []) := by
  have hLeast := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).1
  have hEval : Cslib.PEG.Evaluates testGrammar.rules (.star (.terminal false)) [true] 2
      (some []) :=
    Cslib.PEG.Evaluates.starStop (Cslib.PEG.Evaluates.terminalFailure (by decide))
  exact hLeast.2 hr _ _ _ _ hEval

example : ∃ y : List Bool, [true] = [true] ++ y :=
  (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.1 (.nonterminal ()) [true] _ [true]
    (Cslib.PEG.Evaluates.nonterminal (Cslib.PEG.Evaluates.terminalSuccess true []))

example : Cslib.PEG.Matches testGrammar.rules testGrammar.start [true, false] := by
  have hMatches := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.1
  rw [hMatches]
  have h1 : Cslib.PEG.Evaluates testGrammar.rules (.terminal true)
      ([true] ++ [false] ++ []) 1 (some [true]) :=
    Cslib.PEG.Evaluates.terminalSuccess true [false]
  have h2 : Cslib.PEG.Evaluates testGrammar.rules (.terminal false)
      ([false] ++ []) 1 (some [false]) :=
    Cslib.PEG.Evaluates.terminalSuccess false []
  have h := Cslib.PEG.Evaluates.seqSuccess (p := [true]) (q := [false]) (y := []) h1 h2
  exact ⟨3, [true, false], by
    show Cslib.PEG.Evaluates testGrammar.rules
      (.seq (.terminal true) (.terminal false)) [true, false] 3 (some [true, false])
    exact h⟩

example : Cslib.PEG.Fails testGrammar.rules testGrammar.start [false] := by
  have hFails := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.1
  rw [hFails]
  refine ⟨2, ?_⟩
  show Cslib.PEG.Evaluates testGrammar.rules
    (.seq (.terminal true) (.terminal false)) [false] 2 none
  exact Cslib.PEG.Evaluates.seqLeftFailure
    (Cslib.PEG.Evaluates.terminalFailure (by decide))

example : Cslib.PEG.Handles testGrammar.rules (.nonterminal ()) [true] := by
  have hHandles := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.2.1
  rw [hHandles]
  refine Or.inl ?_
  have hMatches := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.1
  rw [hMatches]
  exact ⟨2, [true], Cslib.PEG.Evaluates.nonterminal
    (Cslib.PEG.Evaluates.terminalSuccess true [])⟩

example : testGrammar.Complete := by
  have hComplete := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.2.2.1
  have hHandles := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.2.1
  have hMatches := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.1
  have hFails := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.1
  rw [hComplete]
  intro x
  rw [hHandles]
  cases x with
  | nil =>
    refine Or.inr ?_
    rw [hFails]
    refine ⟨2, ?_⟩
    show Cslib.PEG.Evaluates testGrammar.rules
      (.seq (.terminal true) (.terminal false)) [] 2 none
    exact Cslib.PEG.Evaluates.seqLeftFailure
      (Cslib.PEG.Evaluates.terminalFailure (by decide))
  | cons b rest =>
    cases b with
    | false =>
      refine Or.inr ?_
      rw [hFails]
      refine ⟨2, ?_⟩
      show Cslib.PEG.Evaluates testGrammar.rules
        (.seq (.terminal true) (.terminal false)) (false :: rest) 2 none
      exact Cslib.PEG.Evaluates.seqLeftFailure
        (Cslib.PEG.Evaluates.terminalFailure
          (show (some false : Option Bool) ≠ some true from by decide))
    | true =>
      cases rest with
      | nil =>
        refine Or.inr ?_
        rw [hFails]
        refine ⟨3, ?_⟩
        show Cslib.PEG.Evaluates testGrammar.rules
          (.seq (.terminal true) (.terminal false)) [true] 3 none
        have h1 : Cslib.PEG.Evaluates testGrammar.rules (.terminal true)
            ([true] ++ []) 1 (some [true]) :=
          Cslib.PEG.Evaluates.terminalSuccess true []
        have h2 : Cslib.PEG.Evaluates testGrammar.rules (.terminal false) [] 1 none :=
          Cslib.PEG.Evaluates.terminalFailure (by decide)
        exact Cslib.PEG.Evaluates.seqRightFailure (p := [true]) (y := []) h1 h2
      | cons c rest' =>
        cases c with
        | false =>
          refine Or.inl ?_
          rw [hMatches]
          refine ⟨3, [true, false], ?_⟩
          show Cslib.PEG.Evaluates testGrammar.rules
            (.seq (.terminal true) (.terminal false)) (true :: false :: rest') 3
            (some [true, false])
          have h1 : Cslib.PEG.Evaluates testGrammar.rules (.terminal true)
              ([true] ++ [false] ++ rest') 1 (some [true]) :=
            Cslib.PEG.Evaluates.terminalSuccess true (false :: rest')
          have h2 : Cslib.PEG.Evaluates testGrammar.rules (.terminal false)
              ([false] ++ rest') 1 (some [false]) :=
            Cslib.PEG.Evaluates.terminalSuccess false rest'
          exact Cslib.PEG.Evaluates.seqSuccess (p := [true]) (q := [false]) (y := rest')
            h1 h2
        | true =>
          refine Or.inr ?_
          rw [hFails]
          refine ⟨3, ?_⟩
          show Cslib.PEG.Evaluates testGrammar.rules
            (.seq (.terminal true) (.terminal false)) (true :: true :: rest') 3 none
          have h1 : Cslib.PEG.Evaluates testGrammar.rules (.terminal true)
              ([true] ++ (true :: rest')) 1 (some [true]) :=
            Cslib.PEG.Evaluates.terminalSuccess true (true :: rest')
          have h2 : Cslib.PEG.Evaluates testGrammar.rules (.terminal false) (true :: rest')
              1 none :=
            Cslib.PEG.Evaluates.terminalFailure
              (show (some true : Option Bool) ≠ some false from by decide)
          exact Cslib.PEG.Evaluates.seqRightFailure (p := [true]) (y := true :: rest') h1 h2

example : Cslib.PEG.Matches testGrammar.rules (.not (.terminal true)) [] := by
  have hMatches := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.1
  rw [hMatches]
  exact ⟨2, [], Cslib.PEG.Evaluates.notSuccess
    (Cslib.PEG.Evaluates.terminalFailure (by decide))⟩

example : [true, false] ∈ testGrammar.language := by
  have hLang := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.2.2.2.1
  rw [hLang]
  have h1 : Cslib.PEG.Evaluates testGrammar.rules (.terminal true)
      ([true] ++ [false] ++ []) 1 (some [true]) :=
    Cslib.PEG.Evaluates.terminalSuccess true [false]
  have h2 : Cslib.PEG.Evaluates testGrammar.rules (.terminal false)
      ([false] ++ []) 1 (some [false]) :=
    Cslib.PEG.Evaluates.terminalSuccess false []
  have h := Cslib.PEG.Evaluates.seqSuccess (p := [true]) (q := [false]) (y := []) h1 h2
  exact ⟨3, [true, false], by
    show Cslib.PEG.Evaluates testGrammar.rules
      (.seq (.terminal true) (.terminal false)) [true, false] 3 (some [true, false])
    exact h⟩

example : Cslib.PEG.IsParsingExpressionLanguage testGrammar.language := by
  have hPEL := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.2.2.2.2.1
  have hLang := (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.2.2.2.1
  rw [hPEL]
  exact ⟨testGrammar, fun x => hLang x⟩

example : pegAnd((.nonterminal () : Expr Bool testGrammar.NT)) = .not (.not (.nonterminal ())) :=
  (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.2.2.2.2.2.1 _

example : pegOptional((.terminal true : Expr Bool testGrammar.NT)) = .choice (.terminal true)
    .epsilon :=
  (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.2.2.2.2.2.2.1 _

example : pegPlus((.terminal false : Expr Bool testGrammar.NT)) = .seq (.terminal false)
    (.star (.terminal false)) :=
  (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.2.2.2.2.2.2.2.1 _

example : ∃ n : Nat, Cslib.PEG.Evaluates testGrammar.rules
    (Cslib.PEG.Expr.terminalChoice [true, false]) [true] n (some [true]) := by
  have hChoice :=
    (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.2.2.2.2.2.2.2.2
  have h := hChoice [true, false] (by decide) (by intro a; cases a <;> decide)
  exact h.1 true []

example : ∃ n : Nat, Cslib.PEG.Evaluates testGrammar.rules
    (Cslib.PEG.Expr.terminalChoice [true, false]) [false] n (some [false]) := by
  have hChoice :=
    (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.2.2.2.2.2.2.2.2
  have h := hChoice [true, false] (by decide) (by intro a; cases a <;> decide)
  exact h.1 false []

example : ∃ n : Nat, Cslib.PEG.Evaluates testGrammar.rules
    (Cslib.PEG.Expr.terminalChoice [true, false]) [] n none := by
  have hChoice :=
    (Cslib.PEG.parsingExpressionGrammars Bool testGrammar).2.2.2.2.2.2.2.2.2.2.2
  have h := hChoice [true, false] (by decide) (by intro a; cases a <;> decide)
  exact h.2

end CSLibExtTest.ComputerScience.ParsingExpressionGrammars
