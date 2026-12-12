/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tests for functional weighted automata and realizability
-/
module

import CSLibExt.Computability.Automata.FunctionalWeighted

/-!
# Tests for functional weighted automata and realizability

Concrete Sum-, Avg- and Ratio-automata: a non-functional automaton whose value is the larger
of two run values, undefined values (the empty word, a word without the terminal symbol, a
terminal symbol before the end) next to a defined value `0`, averages over all transitions,
ratios with positive costs, and one-round realizability games for the strict threshold, the
first move of the environment, plays that never end, and a controller-owned initial state.
-/

namespace Cslib.Automata.FunctionalWeighted.Test

open WeightedAutomaton

/-! ### A non-functional Sum-automaton -/

/-- Letters `a`, `b` and the terminal symbol `e`. -/
inductive Letter
  | a
  | b
  | e
  deriving DecidableEq

open Letter

/-- Weight 1 for `a` on the branch through state 1, and for `b` on the branch through
state 2; every other transition weighs 0. -/
def countWeight : Fin 4 × Letter × Fin 4 → ℤ
  | (_, a, 1) => 1
  | (_, b, 2) => 1
  | _ => 0

/-- The Sum-automaton of Filiot, Gentilini and Raskin, Example 2.1 (left): state 0 guesses a
branch, which counts the `a`s (state 1) or the `b`s (state 2), and 3 is final. Its value is the
larger of the two counts; it is not functional. -/
def maxCount : MeasureAutomaton .sum Letter e (Fin 4) where
  init := 0
  final := {3}
  trans := {(0, e, 3), (0, a, 1), (0, b, 1), (1, a, 1), (1, b, 1), (1, e, 3),
            (0, a, 2), (0, b, 2), (2, a, 2), (2, b, 2), (2, e, 3)}
  weight t := countWeight t.1
  source_not_final := by decide
  target_final_iff := by decide

example : maxCount.runValues [a, a, b, e] = {2, 1} := by decide +kernel

example : maxCount.quantLang [a, a, b, e] = ((2 : ℚ) : WithBot ℚ) := by decide +kernel

example : maxCount.quantLang [b, e] = ((1 : ℚ) : WithBot ℚ) := by decide +kernel

example : ¬ maxCount.Functional := fun h => by
  have := h [a, a, e]
  revert this
  decide +kernel

/-- The empty word has no run, so its value is undefined. -/
example : maxCount.quantLang [] = ⊥ := maxCount.quantLang_nil

/-- A word that does not end with the terminal symbol is undefined. -/
example : maxCount.quantLang [a, b] = ⊥ := by decide +kernel

/-- A terminal symbol before the end makes a word undefined. -/
example : maxCount.quantLang [a, e, a, e] = ⊥ := by decide +kernel

/-- Figure 1 includes a zero-weight terminal edge directly from the initial to the final state.
The word with no payload is accepted, unlike the empty word with no terminal transition. -/
example : maxCount.runValues [e] = {0} := by decide +kernel
example : maxCount.quantLang [e] = ((0 : ℚ) : WithBot ℚ) := by decide +kernel

/-- Undefined lies below every rational. -/
example : maxCount.quantLang [a, b] < ((-5 : ℚ) : WithBot ℚ) := by decide +kernel

/-- A word with an accepting run ends with the terminal symbol and contains no other. -/
example (s : Fin ([a, b, e].length + 1) → Fin 4) (h : maxCount.IsAcceptingRun [a, b, e] s) :
    [a, b, e].get ⟨2, by decide⟩ = e :=
  ((maxCount.terminated_of_isAcceptingRun h).2 ⟨2, by decide⟩).2 rfl

/-! ### Averages and ratios -/

/-- Letter `a` and the terminal symbol `e`. -/
inductive Two
  | a
  | e
  deriving DecidableEq

/-- A deterministic Avg-automaton: `a` weighs 3 and the terminal transition 0. -/
def avg3 : MeasureAutomaton .avg Two .e (Fin 2) where
  init := 0
  final := {1}
  trans := {(0, .a, 0), (0, .e, 1)}
  weight t := if t.1.2.1 = .a then 3 else 0
  source_not_final := by decide
  target_final_iff := by decide

/-- The average runs over all transitions, the terminal one included: `(3 + 3 + 0) / 3`. -/
example : avg3.quantLang [.a, .a, .e] = ((2 : ℚ) : WithBot ℚ) := by decide +kernel

/-- A defined value `0` is not the undefined value. -/
example : avg3.quantLang [.e] = ((0 : ℚ) : WithBot ℚ) := by decide +kernel

example : avg3.quantLang [.e] ≠ ⊥ := by decide +kernel

example : avg3.quantLang [.a] = ⊥ := by decide +kernel

/-- The run reading `a e` and its value. -/
example : avg3.IsAcceptingRun [.a, .e] ![0, 0, 1] := by decide

example : avg3.runValue (show avg3.IsAcceptingRun [.a, .e] ![0, 0, 1] by decide) = 3 / 2 := by
  decide +kernel

/-- In every accepting run of `avg3`, the state after a letter is determined by that letter. -/
private theorem avg3_target {w : List Two} {s : Fin (w.length + 1) → Fin 2}
    (h : avg3.IsAcceptingRun w s) (i : Fin w.length) :
    s i.succ = if w.get i = .a then 0 else 1 := by
  rw [show s i.succ = (step w s i).2.2 from rfl, show w.get i = (step w s i).2.1 from rfl]
  have hs : step w s i ∈ ({(0, .a, 0), (0, .e, 1)} : Finset (Fin 2 × Two × Fin 2)) :=
    h.2.2.1 i
  generalize step w s i = t at hs ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> rfl

/-- `avg3` is deterministic, so it has at most one accepting run on each word. -/
private theorem avg3_run_unique {w : List Two} {s s' : Fin (w.length + 1) → Fin 2}
    (h : avg3.IsAcceptingRun w s) (h' : avg3.IsAcceptingRun w s') : s = s' := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [h.2.1, h'.2.1]
  · rw [avg3_target h i, avg3_target h' i]

/-- `avg3` is functional, through `functional_iff`. -/
theorem avg3_functional : avg3.Functional :=
  (avg3.functional_iff).2 fun _ _ _ h h' => by
    obtain rfl := avg3_run_unique h h'
    rfl

/-- The value of a word under the functional `avg3` is the value of its accepting run, through
`quantLang_eq_runValue`. -/
example : avg3.quantLang [.a, .e] = ((3 / 2 : ℚ) : WithBot ℚ) := by
  have h : avg3.IsAcceptingRun [.a, .e] ![0, 0, 1] := by decide
  have hv : avg3.runValue h = 3 / 2 := by revert h; decide +kernel
  rw [avg3.quantLang_eq_runValue avg3_functional h, hv]

/-- A Ratio-automaton: `a` has reward 1 and cost 1, the terminal transition reward 0 and
cost 2. -/
def ratio : MeasureAutomaton .ratio Two .e (Fin 2) where
  init := 0
  final := {1}
  trans := {(0, .a, 0), (0, .e, 1)}
  weight t := if t.1.2.1 = .a then (1, 1) else (0, 2)
  source_not_final := by decide
  target_final_iff := by decide

example : ratio.quantLang [.a, .e] = ((1 / 3 : ℚ) : WithBot ℚ) := by decide +kernel

example : ratio.quantLang [.a, .a, .a, .e] = ((3 / 5 : ℚ) : WithBot ℚ) := by decide +kernel

example : ratio.quantLang [.e] = ((0 : ℚ) : WithBot ℚ) := by decide +kernel

/-- Costs are strictly positive, so a nonempty sequence has positive total cost. -/
example : 0 < ∑ i, (((![(0, 1), (5, 3)] : Fin 2 → ℕ × ℕ+) i).2 : ℕ) := by
  exact_mod_cast ratio_cost_pos (by decide) ![(0, 1), (5, 3)]

/-! ### Realizability games -/

/-- One-round arena: the environment plays its only letter from state 0, the controller can
only stop from state 1, and 2 is final; the stopping transition weighs `k`. -/
def oneRound (k : ℤ) : GameAutomaton Unit Unit () (Fin 3) Measure.sum.Weight where
  init := 0
  final := {2}
  trans := {(0, .inl (), 1), (1, .inr (), 2)}
  weight t := if t.1.1 = 1 then k else 0
  source_not_final := by decide
  target_final_iff := by decide
  IsOutputState q := q = 1
  final_input := by decide
  trans_alternate := by decide

/-- The environment moves first in each round. -/
example (sI : InputStrategy Unit Bool) (sO : OutputStrategy Unit Bool) :
    roundsWord (rounds sI sO 1) = [.inl (sI []), .inr (sO [] (sI []))] := rfl

/-- The only play is `i₀ ⊣`. -/
theorem oneRound_word (sI : InputStrategy Unit Unit) (sO : OutputStrategy Unit Unit) :
    roundsWord (rounds sI sO 1) = [.inl (), .inr ()] := rfl

/-- The controller stops in round 0 in every play of a one-letter controller. -/
theorem oneRound_stopsAt {sI : InputStrategy Unit Unit} {sO : OutputStrategy Unit Unit}
    {j : ℕ} (h : StopsAt () sI sO j) : j = 0 := by
  rcases j with _ | j
  · rfl
  · exact absurd rfl (h.2 0 (Nat.succ_pos j))

theorem realizable_oneRound_iff (k : ℤ) (ν : ℚ≥0) :
    Realizable (oneRound k) ν ↔
      ((ν : ℚ) : WithBot ℚ) < (oneRound k).quantLang [.inl (), .inr ()] := by
  constructor
  · rintro ⟨sO, hsO⟩
    obtain ⟨j, hj, hval⟩ := hsO fun _ => ()
    obtain rfl := oneRound_stopsAt hj
    exact hval
  · intro h
    exact ⟨fun _ _ => (), fun sI => ⟨0, ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩,
      h⟩⟩

/-- A play of value 1 wins for the threshold 0. -/
example : Realizable (oneRound 1) 0 := by
  rw [realizable_oneRound_iff]
  decide +kernel

/-- The threshold is strict: a play of value 1 does not win for the threshold 1. -/
example : ¬ Realizable (oneRound 1) 1 := by
  rw [realizable_oneRound_iff]
  decide +kernel

/-- A defined value 0 does not exceed the threshold 0. -/
example : ¬ Realizable (oneRound 0) 0 := by
  rw [realizable_oneRound_iff]
  decide +kernel

/-- The same arena with the controller's state 1 as the initial state: no transition reads the
environment's first letter there, so every play is undefined and the controller loses. -/
def startAtOutput : GameAutomaton Unit Unit () (Fin 3) Measure.sum.Weight :=
  { oneRound 1 with init := 1 }

example (sI : InputStrategy Unit Unit) (sO : OutputStrategy Unit Unit) :
    startAtOutput.quantLang (roundsWord (rounds sI sO 1)) = ⊥ := by
  rw [oneRound_word]
  decide +kernel

example : ¬ Realizable startAtOutput 0 := by
  rintro ⟨sO, hsO⟩
  obtain ⟨j, hj, hval⟩ := hsO fun _ => ()
  obtain rfl := oneRound_stopsAt hj
  rw [oneRound_word] at hval
  revert hval
  decide +kernel

/-- An arena where the controller can continue (`false`) or stop (`true`). -/
def loop : GameAutomaton Unit Bool true (Fin 3) Measure.sum.Weight where
  init := 0
  final := {2}
  trans := {(0, .inl (), 1), (1, .inr false, 0), (1, .inr true, 2)}
  weight _ := 1
  source_not_final := by decide
  target_final_iff := by decide
  IsOutputState q := q = 1
  final_input := by decide
  trans_alternate := by decide

/-- A controller that never stops makes every play infinite and loses. -/
example : ¬ IsWinning loop 0 (fun _ _ => false) := by
  intro h
  obtain ⟨j, hj, -⟩ := h fun _ => ()
  exact Bool.false_ne_true hj.1

/-- Stopping at once gives the play `i₀ ⊣` of value 2. -/
example : IsWinning loop 1 (fun _ _ => true) := fun sI =>
  ⟨0, ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩, by
    show ((((1 : ℚ≥0) : ℚ)) : WithBot ℚ) < loop.quantLang [.inl (), .inr true]
    decide +kernel⟩

end Cslib.Automata.FunctionalWeighted.Test
