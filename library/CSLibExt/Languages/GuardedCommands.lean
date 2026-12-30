/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation

/-!
# Guarded-command syntax and operational semantics

The state, guards and basic statements are parameters. In particular, unlike the IMP variant,
this construction does not require a store of natural numbers or a particular expression syntax.
The credits retained on `guardedCommands` refer to Dijkstra's 1975 article, §2
(not read; unverified), and manuscript EWD472, §2 (not read; unverified).

## References

* [H. Conrad Cunningham, *Notes on Program Semantics and Derivation*
  (§2.1, pp. 6–8)][cunningham2006notes] for sequencing, alternatives and repetition.
* [R. Nagasamudram, A. Banerjee and D. A. Naumann, *Alignment complete relational Hoare logics
  for some and all* (§3, pp. 21:9–10)][nagasamudram2025alignment] for nonempty guarded command
  lists and the disjunction of guards. We do not impose their total-if restriction.
-/

@[expose] public section

namespace Cslib.Languages.GuardedCommands

/-- An arm `B → SL`, with a guard and a nonempty ordered body. -/
structure Arm (Guard : Type*) (Statement : Type*) where
  guard : Guard
  head : Statement
  tail : List Statement

/-- Statements: basic statements, alternatives `if … fi` and repetitions `do … od`, each construct
with a nonempty list of arms given as a first arm and the rest. -/
inductive Stmt (Basic : Type*) (Guard : Type*) where
  | basic (stmt : Basic)
  | alternative (first : Arm Guard (Stmt Basic Guard))
      (rest : List (Arm Guard (Stmt Basic Guard)))
  | repetition (first : Arm Guard (Stmt Basic Guard))
      (rest : List (Arm Guard (Stmt Basic Guard)))

/-- Configurations: `run pending state` (the statements still to execute, in list order, from
`state`), `done state` (normal termination in `state`), or `abort`. -/
inductive Config (Basic : Type*) (Guard : Type*) (State : Type*) where
  | run (pending : List (Stmt Basic Guard)) (state : State)
  | done (state : State)
  | abort

/-- Operational semantics of guarded commands: a selection relation `select arms state arm` that
holds exactly when `arm` is one of `arms` with a true guard in `state` (so it depends only on which
arms occur), and a step relation on configurations in which a finished run moves to `done`, a basic
statement steps by `execBasic`, an alternative aborts when every guard is false and otherwise runs
a selected body, a repetition exits when every guard is false and otherwise runs a selected body
and then repeats, `done` and `abort` have no steps, and a repetition that terminates properly ends
in a state where every guard is false. -/
structure Semantics (Basic : Type*) (Guard : Type*) (State : Type*)
    (eval : Guard → State → Bool) (execBasic : Basic → State → State → Prop) where
  select : List (Arm Guard (Stmt Basic Guard)) → State → Arm Guard (Stmt Basic Guard) → Prop
  select_iff : ∀ (arms : List (Arm Guard (Stmt Basic Guard))) (state : State)
      (arm : Arm Guard (Stmt Basic Guard)),
    select arms state arm ↔ arm ∈ arms ∧ eval arm.guard state = true
  select_order : ∀ (arms arms' : List (Arm Guard (Stmt Basic Guard))) (state : State)
      (arm : Arm Guard (Stmt Basic Guard)),
    (∀ a : Arm Guard (Stmt Basic Guard), a ∈ arms ↔ a ∈ arms') →
      (select arms state arm ↔ select arms' state arm)
  step : Config Basic Guard State → Config Basic Guard State → Prop
  finish_iff : ∀ (state : State) (target : Config Basic Guard State),
    step (.run [] state) target ↔ target = .done state
  basic_iff : ∀ (stmt : Basic) (pending : List (Stmt Basic Guard)) (state : State)
      (target : Config Basic Guard State),
    step (.run (.basic stmt :: pending) state) target ↔
      ∃ next : State, execBasic stmt state next ∧ target = .run pending next
  alternative_iff : ∀ (first : Arm Guard (Stmt Basic Guard))
      (rest : List (Arm Guard (Stmt Basic Guard))) (pending : List (Stmt Basic Guard))
      (state : State) (target : Config Basic Guard State),
    step (.run (.alternative first rest :: pending) state) target ↔
      (target = .abort ∧
        ∀ arm : Arm Guard (Stmt Basic Guard), arm ∈ first :: rest →
          eval arm.guard state = false) ∨
      ∃ arm : Arm Guard (Stmt Basic Guard), select (first :: rest) state arm ∧
        target = .run (arm.head :: (arm.tail ++ pending)) state
  repetition_iff : ∀ (first : Arm Guard (Stmt Basic Guard))
      (rest : List (Arm Guard (Stmt Basic Guard))) (pending : List (Stmt Basic Guard))
      (state : State) (target : Config Basic Guard State),
    step (.run (.repetition first rest :: pending) state) target ↔
      (target = .run pending state ∧
        ∀ arm : Arm Guard (Stmt Basic Guard), arm ∈ first :: rest →
          eval arm.guard state = false) ∨
      ∃ arm : Arm Guard (Stmt Basic Guard), select (first :: rest) state arm ∧
        target = .run (arm.head :: (arm.tail ++ (.repetition first rest :: pending))) state
  done_terminal : ∀ (state : State) (target : Config Basic Guard State),
    ¬ step (.done state) target
  abort_terminal : ∀ target : Config Basic Guard State, ¬ step .abort target
  proper_repetition_termination : ∀ (first : Arm Guard (Stmt Basic Guard))
      (rest : List (Arm Guard (Stmt Basic Guard))) (initial final : State),
    Relation.ReflTransGen step (.run [.repetition first rest] initial) (.done final) →
      ∀ arm : Arm Guard (Stmt Basic Guard), arm ∈ first :: rest → eval arm.guard final = false

variable {Basic Guard State : Type*}

/-- **One step of a guarded command.** Given a Boolean guard evaluator `eval` and a relation
`execBasic` for basic statements on states, `Step` relates a configuration to each possible
successor. An empty pending list finishes in the current state. A basic statement takes any
transition allowed by `execBasic` and continues with the remaining list in the resulting state;
if none is allowed, the run is stuck. An alternative or repetition can choose any member of its
nonempty arm list whose guard evaluates to true in the current state, regardless of position.
Its nonempty body goes in front of the remaining statements in execution order. A repetition
also puts itself just after that body. If every guard is false, an alternative aborts and a
repetition resumes the remaining statements without changing the state. Neither abort nor
normal termination has a successor.

Source: [H. Conrad Cunningham, *Notes on Program Semantics and Derivation*
(§2.1, pp. 6–8)][cunningham2006notes] for sequencing, choice, abort and loop exit;
[R. Nagasamudram, A. Banerjee and D. A. Naumann, *Alignment complete relational Hoare logics
for some and all* (§3, pp. 21:9–10)][nagasamudram2025alignment] for the nonempty arm lists.
The pending list and distinct terminal configurations are the conventions used here. -/
def Step (eval : Guard → State → Bool) (execBasic : Basic → State → State → Prop) :
    Config Basic Guard State → Config Basic Guard State → Prop
  | .run [] s, t => t = .done s
  | .run (.basic b :: pending) s, t => ∃ s', execBasic b s s' ∧ t = .run pending s'
  | .run (.alternative first rest :: pending) s, t =>
    (t = .abort ∧ ∀ a ∈ first :: rest, eval a.guard s = false) ∨
      ∃ a ∈ first :: rest, eval a.guard s = true ∧ t = .run (a.head :: (a.tail ++ pending)) s
  | .run (.repetition first rest :: pending) s, t =>
    (t = .run pending s ∧ ∀ a ∈ first :: rest, eval a.guard s = false) ∨
      ∃ a ∈ first :: rest, eval a.guard s = true ∧
        t = .run (a.head :: (a.tail ++ (.repetition first rest :: pending))) s
  | .done _, _ | .abort, _ => False

private theorem guards_false_of_done (eval : Guard → State → Bool)
    (execBasic : Basic → State → State → Prop) (first : Arm Guard (Stmt Basic Guard))
    (rest : List (Arm Guard (Stmt Basic Guard))) (initial final : State)
    (run : Relation.ReflTransGen (Step eval execBasic)
      (.run [.repetition first rest] initial) (.done final)) :
    ∀ a ∈ first :: rest, eval a.guard final = false := by
  -- Until the outer repetition exits, it is last in the pending list, even inside nested loops.
  let disabled := fun s => ∀ a ∈ first :: rest, eval a.guard s = false
  let inv : Config Basic Guard State → Prop
    | .run todo s => (∃ pre, todo = pre ++ [.repetition first rest]) ∨ (todo = [] ∧ disabled s)
    | .done s => disabled s
    | .abort => True
  have preserve : ∀ {c d}, inv c → Step eval execBasic c d → inv d := by
    intro c d hc h
    cases c with
    | done | abort => contradiction
    | run todo s =>
      rcases hc with (⟨pre, rfl⟩ | ⟨rfl, hs⟩)
      · cases pre with
        | nil =>
          rcases h with (⟨rfl, off⟩ | ⟨a, _, _, rfl⟩)
          · exact Or.inr ⟨rfl, off⟩
          · exact Or.inl ⟨a.head :: a.tail, rfl⟩
        | cons stmt pre =>
          cases stmt with
          | basic =>
            obtain ⟨_, _, rfl⟩ := h
            exact Or.inl ⟨pre, rfl⟩
          | alternative =>
            rcases h with (⟨rfl, _⟩ | ⟨a, _, _, rfl⟩)
            · trivial
            · exact Or.inl ⟨a.head :: (a.tail ++ pre), by simp⟩
          | repetition f r =>
            rcases h with (⟨rfl, _⟩ | ⟨a, _, _, rfl⟩)
            · exact Or.inl ⟨pre, rfl⟩
            · exact Or.inl ⟨a.head :: (a.tail ++ (.repetition f r :: pre)), by simp⟩
      · obtain rfl := h
        exact hs
  suffices ∀ c, Relation.ReflTransGen (Step eval execBasic)
      (.run [.repetition first rest] initial) c → inv c from this _ run
  intro c h
  induction h with
  | refl => exact Or.inl ⟨[], rfl⟩
  | tail _ h ih => exact preserve ih h

/-- **Guarded commands.** For supplied basic statements, states, Boolean expressions and their
state-dependent evaluation, construct the operational semantics of Dijkstra's guarded-command
language. `execBasic` supplies the successful state transitions of basic statements.

Each guarded command has a nonempty ordered body, and each alternative or repetition has a
nonempty finite collection of commands. Selection permits every member whose guard is true,
independently of the order or multiplicity of the commands. The disjunction `BB` of their guards
holds exactly when some command is selectable. Selected bodies execute from left to right.
An alternative aborts when all guards are false, and otherwise executes any selected body.
A repetition exits normally when all guards are false, and otherwise executes any selected body
before repeating and reevaluating the guards. Every properly terminating repetition has all
its guards false in its final state; termination is not required for every execution.

Source: E. W. Dijkstra, “Guarded commands, nondeterminacy and formal derivation of programs”,
*Communications of the ACM* 18(8), 453–457 (1975), Section 2; author's manuscript
[EWD472, Section 2](https://www.cs.utexas.edu/~EWD/ewd04xx/EWD472.PDF). -/
def guardedCommands (Basic : Type*) (Guard : Type*) (State : Type*)
    (eval : Guard → State → Bool) (execBasic : Basic → State → State → Prop) :
    Semantics Basic Guard State eval execBasic where
  select arms s a := a ∈ arms ∧ eval a.guard s = true
  select_iff _ _ _ := Iff.rfl
  select_order _ _ _ a h := and_congr_left' (h a)
  step := Step eval execBasic
  finish_iff _ _ := Iff.rfl
  basic_iff _ _ _ _ := Iff.rfl
  alternative_iff _ _ _ _ _ := by simp only [Step, and_assoc]
  repetition_iff _ _ _ _ _ := by simp only [Step, and_assoc]
  done_terminal _ _ := id
  abort_terminal _ := id
  proper_repetition_termination := by exact guards_false_of_done eval execBasic

end Cslib.Languages.GuardedCommands
