/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Machines.Turing.SingleTape.Defs
public import CSLibExt.Computability.Machines.Turing.SingleTape.TapeView
public import Mathlib.Data.Fin.Embedding

/-!
# Deterministic machine models for exact time-bound verification

Both machines reuse CSLib's two-way infinite `BiTape`. They differ from the existing
verification adapters: the single-tape machine must move on each step, and the multi-tape
machine has a two-way infinite read-only input tape and no output tape. A terminal Boolean
records acceptance or rejection. Numbering the finite alphabets and control states is a
representation convention, not a restriction on their sizes.
-/

@[expose] public section

open _root_.Turing

namespace Cslib.Turing.TimeVerification

/-- Sizes of the nonempty input alphabet, nonblank tape alphabet, and nonhalting control.
The alphabets are numbered with the input symbols first. Blank is represented separately.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2.

The numbering convention is chosen here. -/
structure Signature where
  /- The input alphabet has `inputExtra + 1` symbols. -/
  inputExtra : ℕ
  /- The number of nonblank tape symbols outside the input alphabet. -/
  tapeExtra : ℕ
  /- The nonhalting control has `stateExtra + 1` states. -/
  stateExtra : ℕ

namespace Signature

-- The source's finite sets, with the two terminal states kept apart from the running states.
abbrev Input (S : Signature) := Fin (S.inputExtra + 1)
abbrev Symbol (S : Signature) := Fin (S.inputExtra + S.tapeExtra + 1)
abbrev State (S : Signature) := Fin (S.stateExtra + 1)
abbrev Control (S : Signature) := Sum S.State Bool

/-- Include each input letter in the nonblank tape alphabet, preserving its number.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2.

The inclusion of numbered alphabets is defined here. -/
def letter (S : Signature) : S.Input ↪ S.Symbol :=
  Fin.castLEEmb (by omega)

end Signature

/-- A deterministic one-tape machine acts on one two-way infinite writable tape. In each
nonhalting state its table reads a symbol (or blank), writes a symbol (or blank), moves
left or right, and selects a running, accepting, or rejecting state. Running state zero
is initial, and the distinct terminal states are `Sum.inr true` and `Sum.inr false`.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2. -/
structure OneTape where
  signature : Signature
  transition : signature.State → Option signature.Symbol →
    Option signature.Symbol × Dir × signature.Control

/-- A deterministic multi-tape machine has one two-way infinite read-only input tape
and `workCount` two-way infinite read-write work tapes. There is no output tape. Its
table reads the symbols at all heads, returns the input-head movement, simultaneously
writes and moves on the work tapes, and selects the next state. `none` in a movement
means stay. The initial state is zero, and the two terminal states carry a Boolean verdict.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2. -/
structure MultiTape where
  signature : Signature
  workCount : ℕ
  transition : signature.State → Option signature.Symbol →
    (Fin workCount → Option signature.Symbol) → Option Dir ×
      (Fin workCount → Option signature.Symbol × Option Dir) × signature.Control

/-- Read the Boolean outcome of a terminal control state, and no outcome while running.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2. -/
def verdict {Q : Type*} : Sum Q Bool → Option Bool
  | .inl _ => none
  | .inr b => some b

namespace OneTape

-- Pair the existing CSLib single-tape configuration with its signed head position.
abbrev Config (M : OneTape) :=
  Cslib.Computability.Turing.SingleTape.Cfg M.signature.Control M.signature.Symbol × ℤ

/-- The machine starts at the leftmost input cell (blank for empty input), with the word
on its writable tape and no other nonblank cells. The initial state is not terminal.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2. -/
def init (M : OneTape) (w : List M.signature.Input) : M.Config :=
  (Cslib.Computability.Turing.SingleTape.Cfg.mk₁ (.inl 0) (w.map M.signature.letter), 0)

/-- Apply one table entry to the tape, moving the head even on the transition into a
terminal state. A terminal configuration is fixed so a computation can be read at any
integer clock after its actual halting time.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2.

The absorbing terminal convention is used here to implement bounded evaluation. -/
def step (M : OneTape) (c : M.Config) : M.Config :=
  match c.1.state with
  | .inr _ => c
  | .inl q =>
    let a := M.transition q c.1.tape.head
    (⟨a.2.2, (c.1.tape.write a.1).optionMove (some a.2.1)⟩,
      c.2 + BiTape.optionMoveOffset (some a.2.1))

/-- The configuration after `n` clock ticks, with terminal configurations kept fixed.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2. -/
def run (M : OneTape) (w : List M.signature.Input) (n : ℕ) : M.Config :=
  (M.step^[n]) (M.init w)

/-- At the given clock, the result is `some true` if accepted, `some false` if rejected,
and `none` if there has been no halting transition yet.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2. -/
def evalSteps (M : OneTape) (w : List M.signature.Input) (n : ℕ) : Option Bool :=
  verdict (M.run w n).1.state

end OneTape

namespace MultiTape

/-- A configuration stores the control state, input tape and its signed head coordinate,
and a two-way infinite tape for each work head. No output tape is present.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2.

The head coordinate is a bookkeeping choice here. -/
structure Config (M : MultiTape) where
  state : M.signature.Control
  input : BiTape M.signature.Symbol
  inputPos : ℤ
  work : Fin M.workCount → BiTape M.signature.Symbol

/-- Initially the head is at the start of the input word and all work tapes are blank.
The initial control state is not terminal.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2. -/
def init (M : MultiTape) (w : List M.signature.Input) : M.Config :=
  ⟨.inl 0, BiTape.mk₁ (w.map M.signature.letter), 0, fun _ => BiTape.mk₁ []⟩

/-- A tick uses one table entry to update all work tapes and the control, and to move the
input head without writing or clamping it at either end of the word. Terminal states
leave the whole configuration fixed.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2.

The absorbing terminal convention is used here to implement bounded evaluation. -/
def step (M : MultiTape) (c : M.Config) : M.Config :=
  match c.state with
  | .inr _ => c
  | .inl q =>
    let a := M.transition q c.input.head (fun i => (c.work i).head)
    ⟨a.2.2, c.input.optionMove a.1, c.inputPos + BiTape.optionMoveOffset a.1,
      fun i => ((c.work i).write (a.2.1 i).1).optionMove (a.2.1 i).2⟩

/-- The configuration after `n` clock ticks, with terminal configurations kept fixed.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2. -/
def run (M : MultiTape) (w : List M.signature.Input) (n : ℕ) : M.Config :=
  (M.step^[n]) (M.init w)

/-- At the given clock, the result is `some true` if accepted, `some false` if rejected,
and `none` if there has been no halting transition yet.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2. -/
def evalSteps (M : MultiTape) (w : List M.signature.Input) (n : ℕ) : Option Bool :=
  verdict (M.run w n).state

end MultiTape
end Cslib.Turing.TimeVerification
