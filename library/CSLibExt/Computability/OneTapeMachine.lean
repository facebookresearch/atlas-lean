/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/WLIdentification.lean`, lines 76–138
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
The source file and the repository's license file name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
Adapted portions: `Move`, `Move.displacement`, `Machine`, `Configuration`, `inputSymbol`,
`initial`, `Halted`, `step`, `run`, `Output`, `DecidesWithin`, `InEXPTIME`, `ComputesWithin`,
`PolytimeManyOne` and `EXPTIMEComplete`. This version states them for `Language Bool`.
-/

module

public import Mathlib.Computability.Language
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Deterministic local one-tape machines and exponential time

A deterministic one-tape machine model over a two-sided integer-indexed tape: each step reads
the scanned symbol, writes one symbol at the old head position, moves the head left, stays or
moves right, and enters the next state. State `0` is initial, `1` accepts and `2` rejects, and
both halting states are absorbing. On this model the module defines deciding a language within
a time bound, membership in exponential time, computing a word function within a time bound,
polynomial-time many-one reducibility, and EXPTIME-completeness, for languages of bit words
(`Language Bool`).
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.Computability.OneTapeMachine

/-- **Head moves.** A move of the tape head is one of three: `left`, `stay` or `right`. -/
inductive Move where
  /-- Move the head one cell to the left. -/
  | left
  /-- Keep the head on the same cell. -/
  | stay
  /-- Move the head one cell to the right. -/
  | right
  deriving DecidableEq

/-- **Head displacement.** The integer displacement of a head move: `left` is `-1`, `stay` is
`0` and `right` is `+1`. -/
def Move.displacement : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- **Deterministic local one-tape machines.** A finite alphabet `Fin (extraSymbols + 3)` and
finitely many states `Fin (extraStates + 3)`; the transition reads the state and the scanned
symbol and returns the next state, the symbol to write and a head move (left, stay or right).
State `0` is initial, `1` accepts and `2` rejects; symbol `0` is the blank and symbols `1` and
`2` encode the input bits `false` and `true`. -/
structure Machine where
  /-- The number of tape symbols besides the blank and the two input symbols. -/
  extraSymbols : ℕ
  /-- The number of states besides the initial, accepting and rejecting states. -/
  extraStates : ℕ
  /-- The transition: from a state and a scanned symbol, the next state, the symbol written and
  the head move. -/
  transition : Fin (extraStates + 3) → Fin (extraSymbols + 3) →
    Fin (extraStates + 3) × Fin (extraSymbols + 3) × Move

/-- **Configurations.** A state of the machine, a head position on the two-sided tape, and the
tape contents, one symbol at each integer position. -/
structure Configuration (M : Machine) where
  /-- The current state. -/
  state : Fin (M.extraStates + 3)
  /-- The head position. -/
  head : ℤ
  /-- The tape contents. -/
  tape : ℤ → Fin (M.extraSymbols + 3)

/-- **Input symbols.** The tape symbol of an input bit: `false` is `1` and `true` is `2`
(the blank is `0`). -/
def inputSymbol (M : Machine) (b : Bool) : Fin (M.extraSymbols + 3) :=
  if b then 2 else 1

/-- **Initial configurations.** On the word `w`, the machine starts in state `0` with the head
at position `0`, the input symbols of `w` in positions `0` to `|w| - 1`, and blanks elsewhere. -/
def initial (M : Machine) (w : List Bool) : Configuration M where
  state := 0
  head := 0
  tape z := if 0 ≤ z then (w[z.toNat]?).elim 0 (inputSymbol M) else 0

/-- **Halted configurations.** A configuration is halted when its state is `1` (accept) or `2`
(reject). -/
def Halted {M : Machine} (c : Configuration M) : Prop :=
  c.state = 1 ∨ c.state = 2

/-- **Single steps.** A halted configuration is returned unchanged. Otherwise the transition
applied to the state and the scanned symbol gives the next state, a symbol, written at the old
head position, and a move, which shifts the head by its displacement. -/
def step (M : Machine) (c : Configuration M) : Configuration M :=
  if c.state = 1 ∨ c.state = 2 then c else
    let t := M.transition c.state (c.tape c.head)
    { state := t.1, head := c.head + t.2.2.displacement,
      tape := Function.update c.tape c.head t.2.1 }

/-- **Bounded runs.** The configuration after exactly `t` steps from the initial configuration
on `w`; at `t = 0` it is the initial configuration. -/
def run (M : Machine) (w : List Bool) (t : ℕ) : Configuration M :=
  (step M)^[t] (initial M w)

/-- **Machine output.** The configuration `c` represents the word `w` when positions `0` to
`|w| - 1` hold the input symbols of `w` and position `|w|` holds a blank. -/
def Output {M : Machine} (c : Configuration M) (w : List Bool) : Prop :=
  (∀ i : Fin w.length, c.tape (i.val : ℤ) = inputSymbol M w[i]) ∧
    c.tape (w.length : ℤ) = 0

/-- **Deciding within a bound.** On every word `w`, some `t ≤ bound |w|` has the run on `w`
halted after `t` steps, in the accepting state exactly when `w ∈ L`. -/
def DecidesWithin (M : Machine) (L : Language Bool) (bound : ℕ → ℕ) : Prop :=
  ∀ w, ∃ t ≤ bound w.length, Halted (run M w t) ∧ ((run M w t).state = 1 ↔ w ∈ L)

/-- **Exponential-time membership.** Some machine decides `L` within `2 ^ (C * (n + 1) ^ d)`
steps on words of length `n`, for some natural constants `C` and `d`. -/
def InEXPTIME (L : Language Bool) : Prop :=
  ∃ (M : Machine) (C d : ℕ), DecidesWithin M L (fun n => 2 ^ (C * (n + 1) ^ d))

/-- **Computing within a bound.** On every word `w`, some `t ≤ bound |w|` has the run on `w`
in the accepting state after `t` steps and representing `f w` (`Output`); cells beyond the
blank after the result are unconstrained. -/
def ComputesWithin (M : Machine) (f : List Bool → List Bool) (bound : ℕ → ℕ) : Prop :=
  ∀ w, ∃ t ≤ bound w.length, (run M w t).state = 1 ∧ Output (run M w t) (f w)

/-- **Polynomial-time many-one reducibility.** `L` reduces to `S` when there exist a word
function `f`, a machine `M` and natural constants `C` and `d` such that `M` computes `f` on
every word `w` within `C * (|w| + 1) ^ d` steps (`ComputesWithin`) and `w ∈ L` if and only if
`f w ∈ S`. -/
def PolytimeManyOne (L S : Language Bool) : Prop :=
  ∃ (f : List Bool → List Bool) (M : Machine) (C d : ℕ),
    ComputesWithin M f (fun n => C * (n + 1) ^ d) ∧ ∀ w, w ∈ L ↔ f w ∈ S

/-- **EXPTIME-completeness.** `S` is in EXPTIME and every language in EXPTIME has a
polynomial-time many-one reduction to `S`. -/
def EXPTIMEComplete (S : Language Bool) : Prop :=
  InEXPTIME S ∧ ∀ L : Language Bool, InEXPTIME L → PolytimeManyOne L S

/-- **Halted configurations are fixed by a step.** -/
theorem step_of_halted (M : Machine) {c : Configuration M} (h : Halted c) : step M c = c := by
  unfold Halted at h
  simp [step, h]

end CSLibExt.Computability.OneTapeMachine
