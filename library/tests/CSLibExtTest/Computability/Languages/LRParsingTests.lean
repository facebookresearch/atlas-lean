/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.LRParsing

@[expose] public section

/-!
# Tests for LR(1) automata with semantic actions

Three grammars over the terminals `x` (`true`, carrying a natural number) and `$` (`false`,
carrying nothing), each with one nonterminal `S` and one production:

* `S → x`, whose action returns the number carried by `x`; its automaton has the non-initial states
  `after x` (`false`) and `after S` (`true`);
* `S → x x`, whose action sends the numbers $v_1, v_2$ carried by the two tokens to
  $10 v_1 + v_2$, so that its reduction pops two cells;
* `S → ε`, whose action returns `7`, so that its reduction pops nothing at the initial state.

The tests check a derivation, the safety conditions of the three automata, and runs of the
interpreter that parse, reject and run out of fuel. Automata whose goto table is empty, or that
reduce by `S → x` at the initial state, fail the safety conditions and run into internal errors.
An automaton whose one non-initial state is annotated with the one-term sequence `{init, q}`,
which is not a literal suffix of `{init}`, passes the safety conditions, whose condition on sets of
states is read up to superset.
-/

namespace Cslib.Language.LRParsing.LRParsingTests

/-- Semantic values: `x` carries a natural number, `$` nothing, and `S` a natural number. -/
abbrev exampleSem : Symbol Bool Unit → Type
  | .terminal true => ℕ
  | .terminal false => Unit
  | .nonterminal _ => ℕ

/-- The value of a parse, if any. -/
abbrev parsedValue {T N P : Type} {g : Grammar T N P} :
    Option (ParseResult g) → Option (g.Sem (.nonterminal g.start))
  | some (.parsed v _) => some v
  | _ => none

/-- Whether a result is a rejection. -/
abbrev isReject {T N P : Type} {g : Grammar T N P} : Option (ParseResult g) → Bool
  | some .reject => true
  | _ => false

/-- Whether a result is running out of fuel. -/
abbrev isOutOfFuel {T N P : Type} {g : Grammar T N P} : Option (ParseResult g) → Bool
  | some .outOfFuel => true
  | _ => false

/-! ## The grammar `S → x` -/

/-- The grammar with the single production `S → x`, whose action returns the value of `x`. -/
abbrev exampleGrammar : Grammar Bool Unit Unit where
  start := ()
  lhs _ := ()
  rhs _ := [.terminal true]
  Sem := exampleSem
  action _ vs := vs.1

/-- The action table: shift on `x` and reject on `$` at `init`, reduce in `after x`, accept in
`after S`. -/
abbrev exampleAction : Option Bool → Bool → Action Bool Unit
  | none, true => .shift false
  | none, false => .reject
  | some false, _ => .reduce ()
  | some true, _ => .accept

/-- The automaton of `exampleGrammar`, with goto entry `after S` at `init` on `S`. -/
abbrev exampleAutomaton : Automaton exampleGrammar Bool where
  action := exampleAction
  goto
    | none, _ => some true
    | some _, _ => none
  incoming
    | false => .terminal true
    | true => .nonterminal ()
  incoming_shift {σ a q} h := by
    cases σ with
    | none => cases a <;> cases q <;> simp_all [exampleAction]
    | some b => cases b <;> simp_all [exampleAction]
  incoming_goto {σ A q} h := by
    cases σ <;> cases q <;> simp_all
  pastSymbols _ := []
  pastStates _ := [{none}]

/-- The same automaton with an empty goto table. -/
abbrev brokenAutomaton : Automaton exampleGrammar Bool where
  action := exampleAction
  goto _ _ := none
  incoming
    | false => .terminal true
    | true => .nonterminal ()
  incoming_shift {σ a q} h := by
    cases σ with
    | none => cases a <;> cases q <;> simp_all [exampleAction]
    | some b => cases b <;> simp_all [exampleAction]
  incoming_goto h := by simp at h
  pastSymbols _ := []
  pastStates _ := [{none}]

/-- An automaton of `exampleGrammar` that reduces by `S → x` at `init`, with an empty stack. -/
abbrev earlyReduceAutomaton : Automaton exampleGrammar Bool where
  action _ _ := .reduce ()
  goto
    | none, _ => some true
    | some _, _ => none
  incoming
    | false => .terminal true
    | true => .nonterminal ()
  incoming_shift h := by simp at h
  incoming_goto {σ A q} h := by
    cases σ <;> cases q <;> simp_all
  pastSymbols _ := []
  pastStates _ := [{none}]

/-- The stream `(x, 5) $ $ $ ⋯`. -/
abbrev fiveStream : Stream' exampleGrammar.Token := fun i =>
  if i = 0 then ⟨true, (5 : ℕ)⟩ else ⟨false, ()⟩

/-- The stream `$ $ $ ⋯`. -/
abbrev endStream : Stream' exampleGrammar.Token := fun _ => ⟨false, ()⟩

example : exampleGrammar.Derives (.nonterminal ()) [⟨true, (5 : ℕ)⟩] (5 : ℕ) := by
  have h := Grammar.Derives.production (g := exampleGrammar) ()
    (Grammar.DerivesWord.cons (Grammar.Derives.terminal (g := exampleGrammar) true (5 : ℕ)) .nil)
  exact h

example : exampleAutomaton.SafetyConditions := by decide +kernel

example : ¬ brokenAutomaton.SafetyConditions := by decide +kernel

example : ¬ earlyReduceAutomaton.SafetyConditions := by decide +kernel

-- Shift `x`, reduce by `S → x`, accept: the value is `5`.
example : parsedValue (exampleAutomaton.parse fiveStream 3) = some (5 : ℕ) := by decide +kernel

-- More fuel than needed changes nothing.
example : parsedValue (exampleAutomaton.parse fiveStream 10) = some (5 : ℕ) := by decide +kernel

-- The parse stops before the first `$`, which it leaves in the stream.
example : ∀ ω', exampleAutomaton.parse fiveStream 3 = some (.parsed (5 : ℕ) ω') →
    ω' = fiveStream.tail := by
  intro ω' h
  simp only [Automaton.parse, Automaton.run, Automaton.currentState] at h
  cases h
  rfl

-- Two steps are not enough.
example : isOutOfFuel (exampleAutomaton.parse fiveStream 2) = true := by decide +kernel

-- No fuel at all.
example : isOutOfFuel (exampleAutomaton.parse fiveStream 0) = true := by decide +kernel

-- A stream starting with `$` is rejected.
example : isReject (exampleAutomaton.parse endStream 1) = true := by decide +kernel

-- Without the goto entry, the reduction runs into an internal error.
example : brokenAutomaton.parse fiveStream 3 = none := by decide +kernel

-- Reducing by `S → x` with an empty stack is an internal error.
example : earlyReduceAutomaton.parse fiveStream 1 = none := by decide +kernel

/-! ## The grammar `S → x x` -/

/-- The non-initial states of the automaton for `S → x x`. -/
inductive PairState
  /-- After the first `x`. -/
  | first
  /-- After the second `x`. -/
  | second
  /-- After `S`. -/
  | done
  deriving DecidableEq

instance instFintypePairState : Fintype PairState :=
  ⟨{.first, .second, .done}, fun x => by cases x <;> simp⟩

/-- The grammar with the single production `S → x x`, whose action sends the values $v_1, v_2$
of the two tokens to $10 v_1 + v_2$. -/
abbrev pairGrammar : Grammar Bool Unit Unit where
  start := ()
  lhs _ := ()
  rhs _ := [.terminal true, .terminal true]
  Sem := exampleSem
  action _ vs := 10 * vs.1 + vs.2.1

/-- The action table for `S → x x`. -/
abbrev pairAction : Option PairState → Bool → Action PairState Unit
  | none, true => .shift .first
  | some .first, true => .shift .second
  | some .second, _ => .reduce ()
  | some .done, _ => .accept
  | _, false => .reject

/-- The automaton of `pairGrammar`: the second `x` is shifted on top of the first, and the
reduction pops both. -/
abbrev pairAutomaton : Automaton pairGrammar PairState where
  action := pairAction
  goto
    | none, _ => some .done
    | some _, _ => none
  incoming
    | .first => .terminal true
    | .second => .terminal true
    | .done => .nonterminal ()
  incoming_shift {σ a q} h := by
    rcases σ with _ | _ | _ | _ <;> cases a <;> cases q <;> simp_all [pairAction]
  incoming_goto {σ A q} h := by
    cases σ <;> cases q <;> simp_all
  pastSymbols
    | .second => [.terminal true]
    | _ => []
  pastStates
    | .second => [{none}, {some .first}]
    | _ => [{none}]

/-- The stream `(x, 3) (x, 4) $ $ ⋯`. -/
abbrev pairStream : Stream' pairGrammar.Token := fun i =>
  if i = 0 then ⟨true, (3 : ℕ)⟩ else if i = 1 then ⟨true, (4 : ℕ)⟩ else ⟨false, ()⟩

example : pairAutomaton.SafetyConditions := by decide +kernel

-- The reduction passes the deeper cell's value first: `10 * 3 + 4 = 34`.
example : parsedValue (pairAutomaton.parse pairStream 4) = some (34 : ℕ) := by decide +kernel

/-! ## The grammar `S → ε` -/

/-- The grammar with the single production `S → ε`, whose action returns `7`. -/
abbrev emptyGrammar : Grammar Bool Unit Unit where
  start := ()
  lhs _ := ()
  rhs _ := []
  Sem := exampleSem
  action _ _ := (7 : ℕ)

/-- The automaton of `emptyGrammar`: reduce at `init` without reading, then accept in the state
after `S`. -/
abbrev emptyAutomaton : Automaton emptyGrammar Unit where
  action
    | none, _ => .reduce ()
    | some _, _ => .accept
  goto
    | none, _ => some ()
    | some _, _ => none
  incoming _ := .nonterminal ()
  incoming_shift {σ a q} h := by
    cases σ <;> simp at h
  incoming_goto {σ A q} _ := by
    cases A
    rfl
  pastSymbols _ := []
  pastStates _ := [{none}]

/-- The stream `$ $ $ ⋯` of `emptyGrammar`. -/
abbrev emptyStream : Stream' emptyGrammar.Token := fun _ => ⟨false, ()⟩

example : emptyAutomaton.SafetyConditions := by decide +kernel

-- The empty word is parsed with value `7`, and no token is consumed.
example : emptyAutomaton.parse emptyStream 2 = some (.parsed (7 : ℕ) emptyStream) := by
  simp only [Automaton.parse, Automaton.run, Automaton.currentState]
  rfl

/-! ## Suffixes of sequences of sets of states, up to superset -/

/-- An automaton of `exampleGrammar` with one non-initial state `q` (`()`), entered by a shift on
`x` from the initial state and annotated with the one-term sequence of sets of states `{init, q}`;
every other action rejects and the goto table is empty. -/
abbrev supersetAutomaton : Automaton exampleGrammar Unit where
  action
    | none, true => .shift ()
    | _, _ => .reject
  goto _ _ := none
  incoming _ := .terminal true
  incoming_shift {σ a q} h := by
    cases σ <;> cases a <;> simp_all
  incoming_goto h := by simp at h
  pastSymbols _ := []
  pastStates _ := [{none, some ()}]

-- The safety conditions hold: the annotation `{init, q}` of `q` contains `{init}`.
example : supersetAutomaton.SafetyConditions := by decide +kernel

-- Yet `{init, q}` is not a literal suffix of the one-term sequence `{init}` at the initial state.
example : ¬ supersetAutomaton.pastStates () <:+ supersetAutomaton.topStates none := by
  decide +kernel

end Cslib.Language.LRParsing.LRParsingTests
