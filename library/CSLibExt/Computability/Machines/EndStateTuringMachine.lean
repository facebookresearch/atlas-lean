/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine

/-!
# Turing machines with a start state and an end state

Kuijer's notation for the deterministic one-tape Turing machines whose runs his proof that
arbitrary arrow update logic with common knowledge is neither recursively enumerable nor
co-recursively enumerable encodes: a finite alphabet with a distinguished symbol, a finite set of
states with a start state and an end state, and a transition function defined at every pair of a
symbol and a state, so that the machine keeps running after it reaches the end state.

## Main definitions

* `Cslib.Computability.EndStateTuringMachine`: such a machine.

## Implementation notes

* The head moves are `CSLibExt.Computability.OneTapeMachine.Move`, whose `left`, `stay` and
  `right` are the source's $\mathit{left}$, $\mathit{remain}$ and $\mathit{right}$.
* As for `Cslib.Computability.CellularAutomaton` and `Cslib.TagSystem`, the finiteness of the
  alphabet and of the set of states is a hypothesis on the type parameters.
* Nearby machine models do not fit. In Mathlib's `Turing.TM0` the transition is partial and each
  step either writes or moves. In `Cslib.Turing.SingleTapeTM` the head move is optional, the
  alphabet gains a blank, and the machine halts when its transition gives no next state. The
  machines of `CSLibExt.Computability.OneTapeMachine` take their symbols and states in `Fin` and
  stop in an accepting or a rejecting state. None of them has a transition defined at every pair
  together with an end state at which the machine keeps running.

## References

* [L. B. Kuijer, *Arbitrary arrow update logic with common knowledge is neither RE nor co-RE*
  (§3, Definition 5, p. 376)][kuijer2017arbitrary]
-/

@[expose] public section

namespace Cslib.Computability

open CSLibExt.Computability.OneTapeMachine (Move)

/-- **Turing machines with a start state and an end state.** For a finite alphabet $\Lambda$ and
a finite set of states $S$, such a machine consists of a distinguished symbol
$\alpha_0 \in \Lambda$, two distinguished states $s_0, s_{\mathit{end}} \in S$, the start state
and the end state, and a transition function

$$\Delta : \Lambda \times S \to \Lambda \times S \times \{\mathit{left}, \mathit{remain},
\mathit{right}\}$$

defined at every pair. Its components are $\Delta_1$, $\Delta_2$ and $\Delta_3$: in state
$s$, reading $\alpha$ at the head, the machine replaces $\alpha$ by $\Delta_1(\alpha, s)$, enters
the state $\Delta_2(\alpha, s)$ and moves the head as $\Delta_3(\alpha, s)$ says. As $\Delta$ is
defined at every pair, the machine does not stop at $s_{\mathit{end}}$.

Source: [L. B. Kuijer, *Arbitrary arrow update logic with common knowledge is neither RE nor
co-RE* (§3, Definition 5 and the text after it, p. 376)][kuijer2017arbitrary], leaving out its
assumption that the machine never returns to $s_0$, which it makes without loss of generality. -/
structure EndStateTuringMachine (Λ S : Type*) [Finite Λ] [Finite S] where
  /-- The distinguished symbol $\alpha_0$. -/
  blank : Λ
  /-- The start state $s_0$. -/
  start : S
  /-- The end state $s_{\mathit{end}}$. -/
  final : S
  /-- The transition function $\Delta$: from the scanned symbol and the current state, the symbol
  written, the next state and the head move. -/
  transition : Λ × S → Λ × S × Move

end Cslib.Computability
