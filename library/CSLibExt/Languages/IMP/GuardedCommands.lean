/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.Syntax

/-!
# Guarded commands

Dijkstra's alternative and repetitive constructs over a given type of basic statements. Guards
use IMP Boolean expressions and states (natural-number variables with natural-number values).
A guarded command is an arm of a construct, not a statement by itself. A head and a tail enforce
nonemptiness for both the collection of arms and each arm's ordered body. The step relation uses
membership to select an arm, with no priority and no effect from repeated copies of an arm.
The basic statements' state transitions are supplied separately; for IMP skip and assignment,
use their existing big-step semantics.

## References

* Edsger W. Dijkstra, “Guarded commands, nondeterminacy and formal derivation of programs”,
  *Communications of the ACM* 18(8), 453–457 (1975), §2. See also the author's manuscript
  [EWD472, §2, manuscript pp. 1–2](https://www.cs.utexas.edu/~EWD/ewd04xx/EWD472.PDF).
-/

@[expose] public section

namespace Cslib.IMP.Guarded

variable {Basic : Type*}

/-- **Guarded command.** An arm `B → SL` consists of an IMP Boolean expression `B` and a
nonempty sequence `SL` of statements. Its body executes `head` first, followed by the statements
of `tail` in list order. -/
structure Arm (Statement : Type*) where
  guard : BExp
  head : Statement
  tail : List Statement

/-- **Statements of the guarded-command language.** A statement is a basic statement from the
chosen type `Basic`, an alternative (`if … fi`), or a repetition (`do … od`). Each construct
has a nonempty finite collection of arms over `Stmt Basic`, represented by a first arm and the
remaining arms. -/
inductive Stmt (Basic : Type*) where
  | basic (stmt : Basic)
  | alternative (first : Arm (Stmt Basic)) (rest : List (Arm (Stmt Basic)))
  | repetition (first : Arm (Stmt Basic)) (rest : List (Arm (Stmt Basic)))

/-- **Guarded-command configurations.** A running configuration holds its pending statements
in execution order and the current IMP state. Proper termination returns a final IMP state;
abort discards the pending statements and does not return a final state. -/
inductive Config (Basic : Type*) where
  | run (pending : List (Stmt Basic)) (state : State)
  | done (state : State)
  | abort

/-- **Guarded commands.** Given a type `Basic` and a relation `execBasic` specifying the
successful state transitions of each basic statement, `Step execBasic` is the least relation
with the following rules. An empty pending list steps to proper termination in the current
IMP state; otherwise execution begins with its head. A basic statement uses `execBasic` and
continues with the rest of the list in the resulting state. If it has no transition, it cannot
step; this is not an abort or a normal result.

For either construct, `BB` is the disjunction of the guards, true exactly when some arm in
its nonempty finite collection has a guard that evaluates to `true` in the current state.
When `BB` holds, an alternative may choose any such arm and put its nonempty body in front of
the pending continuation. A repetition makes the same choice but also schedules itself to run
again after that body and before the continuation, so the guards are tested again in the new
state. Choice depends on membership, not on the order or multiplicity of the arms, while the
statements of a selected body execute from left to right.

When all guards evaluate to `false`, an alternative aborts the whole program, but a repetition
exits normally, leaving the state unchanged and continuing with the pending statements. Neither
`done` nor `abort` can step. See Edsger W. Dijkstra, “Guarded commands, nondeterminacy and formal
derivation of programs”, §2 (1975). -/
inductive Step (execBasic : Basic → State → State → Prop) : Config Basic → Config Basic → Prop
  | finish (state) : Step execBasic (.run [] state) (.done state)
  | basic {stmt pending state next} (exec : execBasic stmt state next) :
      Step execBasic (.run (.basic stmt :: pending) state) (.run pending next)
  | alternativeChoose {first rest pending state} {arm : Arm (Stmt Basic)}
      (member : arm ∈ first :: rest) (enabled : arm.guard.eval state = true) :
      Step execBasic (.run (.alternative first rest :: pending) state)
        (.run (arm.head :: (arm.tail ++ pending)) state)
  | alternativeAbort {first rest pending state}
      (disabled : ∀ arm : Arm (Stmt Basic), arm ∈ first :: rest → arm.guard.eval state = false) :
      Step execBasic (.run (.alternative first rest :: pending) state) .abort
  | repetitionChoose {first rest pending state} {arm : Arm (Stmt Basic)}
      (member : arm ∈ first :: rest) (enabled : arm.guard.eval state = true) :
      Step execBasic (.run (.repetition first rest :: pending) state)
        (.run (arm.head :: (arm.tail ++ (.repetition first rest :: pending))) state)
  | repetitionExit {first rest pending state}
      (disabled : ∀ arm : Arm (Stmt Basic), arm ∈ first :: rest → arm.guard.eval state = false) :
      Step execBasic (.run (.repetition first rest :: pending) state) (.run pending state)

end Cslib.IMP.Guarded
