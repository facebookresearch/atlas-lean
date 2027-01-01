/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Computability.TuringMachine.Tape

/-!
# Turing machines with final states

A Turing machine with final states, $M = (Q, q_0, F, \Gamma, \beta, \delta)$, has a finite set
$Q$ of states with a start state $q_0$ and a set $F$ of final states, a finite tape alphabet
$\Gamma$ with a blank letter $\beta$, and a transition function
$\delta : (Q \setminus F) \times \Gamma \to Q \times \Gamma \times \{L, R\}$ defined on the states
that are not final. This module defines these six components; the tapes, configurations,
successor, run and halting of the machine are defined in
`CSLibExt.Computability.Machines.FinalStateTMRun`.

## Main definitions

* `Cslib.Computability.FinalStateTM`: Turing machines with final states.

## Implementation notes

* The moves $L$ and $R$ are Mathlib's `Turing.Dir.left` and `Turing.Dir.right`.
* The finiteness of the set of states and of the tape alphabet are instance fields of the
  structure, as in Mathlib's `Turing.FinTM2`, so the definitions on such a machine need no
  finiteness hypotheses.
* Nearby machine models do not fit. In Mathlib's `Turing.TM0` the transition is partial, each
  step either writes or moves, and the blank is the default letter of a head-relative tape;
  `Turing.TM1` is a language of statements. In `Cslib.Turing.SingleTapeTM` the letters gain a
  blank `none`, the head move is optional and the machine halts when its transition gives no
  next state. `Cslib.Computability.EndStateTuringMachine` has one end state, at which its
  transition, defined at every pair, keeps the machine running, and the machines of
  `CSLibExt.Computability.OneTapeMachine` take their states and letters in `Fin`, with fixed
  accepting and rejecting states. None of them has a set of final states with the transition
  defined exactly at the states that are not final.

## References

* [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three*
  (§3.1, p. 14; §3.2.1, p. 15)][cairns2018sandpiles] (not read; unverified); read in
  arXiv:1508.00161v2, whose numbering is used
-/

public section

namespace Cslib.Computability

/-- **Turing machines with final states.** A Turing machine with final states over a type `Q`
of states and a type `Γ` of tape letters is a six-tuple $M = (Q, q_0, F, \Gamma, \beta, \delta)$:
the set $Q$ of states is finite, $q_0 \in Q$ is the start state, $F \subseteq Q$ is the set of
final states, the tape alphabet $\Gamma$ is finite, $\beta \in \Gamma$ is the blank letter, and
the transition function
$\delta : (Q \setminus F) \times \Gamma \to Q \times \Gamma \times \{L, R\}$ sends a state that
is not final and a letter to a new state, a letter to write and a direction in which the head
moves, the left or the right (`Turing.Dir`). The tapes, configurations, successor, run and
halting of such a machine are defined in `CSLibExt.Computability.Machines.FinalStateTMRun`.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three*
(§3.1, p. 14, the six-tuple; §3.2.1, p. 15, the finiteness of the states and of the tape
alphabet)][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2, whose numbering
is used. -/
structure FinalStateTM (Q Γ : Type*) where
  /-- The set of states is finite. -/
  [finite_state : Finite Q]
  /-- The tape alphabet is finite. -/
  [finite_alphabet : Finite Γ]
  /-- The start state $q_0$. -/
  start : Q
  /-- The set $F$ of final states. -/
  final : Set Q
  /-- The blank letter $\beta$. -/
  blank : Γ
  /-- The transition function $\delta$: for a state $q \notin F$ and a letter $\gamma$, the new
  state, the letter written on the square under the head and the direction of the move. -/
  trans : {q : Q // q ∉ final} → Γ → Q × Γ × Turing.Dir

end Cslib.Computability
