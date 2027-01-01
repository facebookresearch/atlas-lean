/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.SingleTape.FoldedTape
public import Cslib.Computability.Languages.OmegaLanguage

/-!
# Nondeterministic Turing machines accepting infinite words

A nondeterministic Turing machine has finitely many states and tape symbols, its input letters
among its tape symbols, an initial state, and a transition map sending a state and a scanned
symbol to a set of triples of a next state, a symbol to write and a head move: one cell to the
left, one cell to the right, or none. Its tape is infinite to the right. A run on an infinite
input word starts in the initial state with the word on the tape and the head on the first cell,
and takes one step at a time. A run is complete if its head positions are unbounded, and
oscillating if some cell is the head position at infinitely many steps. With a set `F` of states,
the machine accepts the infinite words that have a complete, non-oscillating run all of whose
states lie in `F`, and Büchi-accepts those that have a complete, non-oscillating run with a state
in `F` at infinitely many steps.

## Main definitions

* `Cslib.OmegaTuringMachine`: nondeterministic Turing machines with an input alphabet, a tape
  alphabet and states.
* `Cslib.OmegaTuringMachine.Step`, `Cslib.OmegaTuringMachine.IsRun`,
  `Cslib.OmegaTuringMachine.IsComplete` and `Cslib.OmegaTuringMachine.IsOscillating`: steps, runs,
  complete runs and oscillating runs.
* `Cslib.OmegaTuringMachine.acceptedLanguage` and `Cslib.OmegaTuringMachine.buchiLanguage`: the
  ω-languages a machine accepts and Büchi-accepts with a set of states.

## Implementation notes

Configurations are main's `Cslib.Turing.SingleTapeTM.FoldedTape.HalfCfg`: a state, a head
position on a natural-numbered cell and a tape with one symbol per cell. Head moves are
`Option Dir`, with `none` for no move, and act on head positions by
`Cslib.Turing.SingleTapeTM.FoldedTape.advance`. The source takes the step relation as usual; at
the left end, a left move leaves the head on the first cell, the convention of the ATLAS roadmap
page, which `advance` follows. Cells and the configurations of a run are numbered from `0`, where
the source numbers them from `1`; completeness and oscillation do not depend on this shift.

## References

* [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
  (Section 5, Definitions 5.1–5.3, pp. 8–9)][finkel2008recognizability]
* The ATLAS roadmap page *Nondeterministic Turing machines accepting infinite words*, for the rule
  at the left end of the tape.
-/

public section

namespace Cslib

open _root_.Turing (Dir)
open Cslib.Turing.SingleTapeTM.FoldedTape (HalfCfg advance)

/-- **Nondeterministic Turing machine.** A nondeterministic Turing machine with input alphabet
`α`, tape alphabet `Γ` and states `Q` has finitely many states and finitely many tape symbols, an
injection of the input letters into the tape symbols, an initial state, and a transition map that
sends a state and a scanned tape symbol to a set of triples of a next state, a symbol to write and
a head move: `some .left`, `some .right`, or `none` for no move.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Definition 5.1, p. 8)][finkel2008recognizability]. -/
structure OmegaTuringMachine (α Γ Q : Type) where
  /-- The states are finitely many. -/
  finite_state : Finite Q
  /-- The tape symbols are finitely many. -/
  finite_tape : Finite Γ
  /-- The input letters, as tape symbols. -/
  input : α ↪ Γ
  /-- The initial state. -/
  init : Q
  /-- The transitions: for a state and a scanned symbol, the possible triples of a next state, a
  symbol to write and a head move. -/
  transitions : Q → Γ → Set (Q × Γ × Option Dir)

namespace OmegaTuringMachine

variable {α Γ Q : Type}

/-- **The input alphabet is finite.** For every machine `M` with input alphabet `α`, the type `α`
is finite.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Definition 5.1, p. 8)][finkel2008recognizability]. -/
theorem finite_input (M : OmegaTuringMachine α Γ Q) : Finite α :=
  haveI := M.finite_tape
  Finite.of_injective M.input M.input.injective

/-- **Step.** One step of the machine `M` leads from the configuration `c` to `c'` when, for some
transition `(c'.state, γ, d)` of `M` from the state of `c` and the symbol on its scanned cell, `c'`
has `γ` on that cell and the other cells of `c`, and its head moved by `d`; a left move on the first
cell leaves the head there.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Definition 5.1, pp. 8–9)][finkel2008recognizability], which takes the step relation as usual; the
ATLAS roadmap page *Nondeterministic Turing machines accepting infinite words*, for the rule at the
left end. -/
def Step (M : OmegaTuringMachine α Γ Q) (c c' : HalfCfg Q Γ) : Prop :=
  ∃ γ d, (c'.state, γ, d) ∈ M.transitions c.state (c.tape c.pos) ∧
    c'.pos = advance c.pos d ∧ c'.tape = Function.update c.tape c.pos γ

/-- **A step, unfolded.** One step of `M` leads from `c` to `c'` exactly when, for some transition
`(c'.state, γ, d)` of `M` from the state of `c` and its scanned symbol, the head position of `c'` is
`advance c.pos d` and its tape is that of `c` with `γ` written on the scanned cell. -/
theorem step_iff {M : OmegaTuringMachine α Γ Q} {c c' : HalfCfg Q Γ} :
    M.Step c c' ↔ ∃ γ d, (c'.state, γ, d) ∈ M.transitions c.state (c.tape c.pos) ∧
      c'.pos = advance c.pos d ∧ c'.tape = Function.update c.tape c.pos γ :=
  Iff.rfl

/-- **Run.** A run of the machine `M` on the infinite input word `w` is a sequence of
configurations that starts in the initial state, with the letters of `w` on the cells of the tape
and the head on the first cell, and in which each configuration follows from the previous one by a
step.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Definition 5.1, pp. 8–9)][finkel2008recognizability]. -/
def IsRun (M : OmegaTuringMachine α Γ Q) (w : ωSequence α) (r : ℕ → HalfCfg Q Γ) : Prop :=
  r 0 = ⟨M.init, 0, fun n => M.input (w n)⟩ ∧ ∀ k, M.Step (r k) (r (k + 1))

/-- **A run, unfolded.** `M.IsRun w r` holds exactly when `r 0` is in the initial state with head
position `0` and the letters of `w` on the tape, and each `r (k + 1)` follows from `r k` by a
step. -/
theorem isRun_iff {M : OmegaTuringMachine α Γ Q} {w : ωSequence α} {r : ℕ → HalfCfg Q Γ} :
    M.IsRun w r ↔ r 0 = ⟨M.init, 0, fun n => M.input (w n)⟩ ∧ ∀ k, M.Step (r k) (r (k + 1)) :=
  Iff.rfl

/-- **Complete run.** A sequence of configurations is complete if its head positions are
unbounded.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Definition 5.1, p. 9)][finkel2008recognizability]. -/
def IsComplete (r : ℕ → HalfCfg Q Γ) : Prop :=
  ∀ n, ∃ k, n ≤ (r k).pos

/-- **Completeness, unfolded.** A sequence of configurations is complete exactly when every natural
number is at most one of its head positions. -/
theorem isComplete_iff {r : ℕ → HalfCfg Q Γ} : IsComplete r ↔ ∀ n, ∃ k, n ≤ (r k).pos :=
  Iff.rfl

/-- **Oscillating run.** A sequence of configurations is oscillating if some cell is the head
position at infinitely many of its steps.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Definition 5.1, p. 9)][finkel2008recognizability]. -/
def IsOscillating (r : ℕ → HalfCfg Q Γ) : Prop :=
  ∃ i, ∀ n, ∃ m, n ≤ m ∧ (r m).pos = i

/-- **Oscillation, unfolded.** A sequence of configurations is oscillating exactly when some cell is
its head position at steps beyond every bound. -/
theorem isOscillating_iff {r : ℕ → HalfCfg Q Γ} :
    IsOscillating r ↔ ∃ i, ∀ n, ∃ m, n ≤ m ∧ (r m).pos = i :=
  Iff.rfl

/-- **Accepted ω-language.** The ω-language accepted by the machine `M` and the set `F` of states
is the set of infinite words with a complete, non-oscillating run of `M` all of whose states lie in
`F`.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Definition 5.2, p. 9)][finkel2008recognizability], where the condition is called 1′-acceptance
after Cohen and Gold. -/
def acceptedLanguage (M : OmegaTuringMachine α Γ Q) (F : Set Q) : ωLanguage α :=
  ωLanguage.ofSet
    {w | ∃ r, M.IsRun w r ∧ IsComplete r ∧ ¬IsOscillating r ∧ ∀ k, (r k).state ∈ F}

/-- **Membership in the accepted ω-language.** An infinite word `w` lies in `M.acceptedLanguage F`
exactly when `M` has a complete, non-oscillating run on `w` all of whose states lie in `F`. -/
theorem mem_acceptedLanguage_iff {M : OmegaTuringMachine α Γ Q} {F : Set Q} {w : ωSequence α} :
    w ∈ M.acceptedLanguage F ↔
      ∃ r, M.IsRun w r ∧ IsComplete r ∧ ¬IsOscillating r ∧ ∀ k, (r k).state ∈ F :=
  Iff.rfl

/-- **Büchi-accepted ω-language.** The ω-language Büchi-accepted by the machine `M` and the set `F`
of states is the set of infinite words with a complete, non-oscillating run of `M` whose state lies
in `F` at infinitely many steps.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Definition 5.3, p. 9)][finkel2008recognizability]. -/
def buchiLanguage (M : OmegaTuringMachine α Γ Q) (F : Set Q) : ωLanguage α :=
  ωLanguage.ofSet
    {w | ∃ r, M.IsRun w r ∧ IsComplete r ∧ ¬IsOscillating r ∧ {k | (r k).state ∈ F}.Infinite}

/-- **Membership in the Büchi-accepted ω-language.** An infinite word `w` lies in
`M.buchiLanguage F` exactly when `M` has a complete, non-oscillating run on `w` whose state lies in
`F` at infinitely many steps. -/
theorem mem_buchiLanguage_iff {M : OmegaTuringMachine α Γ Q} {F : Set Q} {w : ωSequence α} :
    w ∈ M.buchiLanguage F ↔
      ∃ r, M.IsRun w r ∧ IsComplete r ∧ ¬IsOscillating r ∧ {k | (r k).state ∈ F}.Infinite :=
  Iff.rfl

end OmegaTuringMachine

end Cslib
