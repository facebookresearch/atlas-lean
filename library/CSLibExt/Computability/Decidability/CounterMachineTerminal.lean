/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Defs

/-!
# Counter machines with terminal states

A counter machine has finitely many states, an initial state, a set of terminal states and
$N$ counters (the page takes $N > 1$). Each nonterminal state has a finite nonempty set of
instructions, each pairing an operation (increment, decrement, or zero test of one counter) with a
next state; terminal states have no instructions. A configuration is a state together with the
contents of the counters.

## Main definitions

* `Cslib.CounterMachine.Op`: the operations $c_i^{++}$, $c_i^{--}$ and $c_i^{??}$.
* `Cslib.CounterMachine`: counter machines with terminal states.
* `Cslib.CounterMachine.Configuration`: configurations.

## Implementation notes

The states are a type `Q` with `Finite Q`, the counters $c_0, \dots, c_{N-1}$ are the elements of
`Fin N`, and the set $H$ of terminal states is a `Set Q`. The instructions of a state are a
`Finset` of pairs of an operation and a next state, so a state may have several instructions. A
configuration is a pair of a state and a function `Fin N → ℕ` giving the content of each counter.
This page fixes only the syntax; the runs of a machine (reliable, lossy, with insertion errors)
are defined on other pages of the folder.

Main's counter machines in `CSLibExt/Computability/Decidability/CounterMachines.lean`
(`Cslib.Decidability.CounterInstr`, `Cslib.Decidability.CounterState` and
`Cslib.Decidability.counterStep`) are a different model and are not reused: a program there is a
list of instructions run deterministically from a numeric program counter, with registers indexed
by all natural numbers, a decrement that leaves $0$ at $0$, and a conditional jump instead of a
zero test, and it has no set of terminal states and no sets of alternative instructions per state.
The closest relative on main is `Cslib.DenseChoice.Machine` of
`CSLibExt/Computability/Machines/DenseChoice.lean`: finitely many control states `Fin q`, an
initial and a final state, a `Finset` table of transitions and configurations
`Fin q × (Fin n → ℝ≥0)`. It is not reused because its counters hold nonnegative reals and change
by guarded updates scaled by a chosen real, it has a single final state instead of a set of
terminal states, and it requires `0 < n`.
Two configuration types on main have the same content as `Configuration Q N`: the structure
`Cslib.Games.VASSMarkov.Config Q N` (a control state and counters `Fin N → ℕ`) and the structure
`Cslib.Games.AdditiveCostRegister.Config Q (Fin N) ℕ` (a control state and register values
`Fin N → ℕ`). Each is in bijection with the pairs here by sending a record to its two fields. They
are not reused because they are configuration records of game developments, the first in a module
that builds on Markov chains and probability mass functions, while the page's configuration is
the plain pair of a state and a tuple of counter contents, which `Configuration` keeps as a
product so that its elements are exactly those pairs.
The two-register machines of `WantedExt/TheoryOfComputation/TwoRegisterMinskyWanted.lean` and the
probabilistic counter machines of
`WantedExt/TheoryOfComputation/ProbabilisticCounterMachinesWanted.lean` are target statements
that a `CSLibExt` module may not import.

## References

* [C. Hampson, S. Kikot and A. Kurucz, *The decision problem of modal product logics with a
  diagonal, and faulty counter machines* (Section 4, pp. 465–466)][hampson2016decision]
  (not read; unverified)
-/

@[expose] public section

namespace Cslib

namespace CounterMachine

/-- **Operations of a counter machine.** For counters $c_0, \dots, c_{N-1}$, an operation has one
of the forms $c_i^{++}$ (increment counter $c_i$ by one), $c_i^{--}$ (decrement counter $c_i$ by
one) and $c_i^{??}$ (test whether counter $c_i$ is empty), for some $i < N$.

Source: [C. Hampson, S. Kikot and A. Kurucz, *The decision problem of modal product logics with a
diagonal, and faulty counter machines* (Section 4, pp. 465–466)][hampson2016decision]
(not read; unverified) -/
inductive Op (N : ℕ) : Type where
  /-- The operation $c_i^{++}$: increment counter $c_i$ by one. -/
  | inc : Fin N → Op N
  /-- The operation $c_i^{--}$: decrement counter $c_i$ by one. -/
  | dec : Fin N → Op N
  /-- The operation $c_i^{??}$: test whether counter $c_i$ is empty. -/
  | test : Fin N → Op N
  deriving DecidableEq

end CounterMachine

/-- **Counter machine with terminal states.** A counter machine $M$ is given by a finite set $Q$ of
states, an initial state $q_{\mathsf{ini}} \in Q$ and a set $H \subseteq Q$ of terminal states; a
finite set $C = \{c_0, \dots, c_{N-1}\}$ of counters; and, for each state $q \in Q - H$, a
finite nonempty set $I_q$ of instructions, each a pair of an operation on the counters and a next
state in $Q$. A state may have several instructions. Terminal states have no instructions:
$I_q = \varnothing$ for $q \in H$, as the page assumes. The page takes $N > 1$; the definition
makes sense for every $N$.

Source: [C. Hampson, S. Kikot and A. Kurucz, *The decision problem of modal product logics with a
diagonal, and faulty counter machines* (Section 4, p. 465)][hampson2016decision]
(not read; unverified) -/
structure CounterMachine (Q : Type*) [Finite Q] (N : ℕ) where
  /-- The initial state $q_{\mathsf{ini}}$. -/
  init : Q
  /-- The set $H$ of terminal states. -/
  terminal : Set Q
  /-- The set $I_q$ of instructions of a state $q$, pairs of an operation and a next state. -/
  instr : Q → Finset (CounterMachine.Op N × Q)
  /-- Every nonterminal state has at least one instruction. -/
  instr_nonempty : ∀ q, q ∉ terminal → (instr q).Nonempty
  /-- Terminal states have no instructions. -/
  instr_terminal : ∀ q ∈ terminal, instr q = ∅

namespace CounterMachine

/-- **Configurations of a counter machine.** A configuration of a counter machine with states $Q$
and counters $c_0, \dots, c_{N-1}$ is a pair $\langle q, \vec c\,\rangle$ of a state $q \in Q$ and
an $N$-tuple $\vec c = \langle c_0, \dots, c_{N-1}\rangle$ of natural numbers, the current
contents of the counters.

Source: [C. Hampson, S. Kikot and A. Kurucz, *The decision problem of modal product logics with a
diagonal, and faulty counter machines* (Section 4, pp. 465–466)][hampson2016decision]
(not read; unverified) -/
abbrev Configuration (Q : Type*) (N : ℕ) : Type _ := Q × (Fin N → ℕ)

end CounterMachine

end Cslib
