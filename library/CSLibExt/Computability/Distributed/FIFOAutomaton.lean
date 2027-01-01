/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.CommunicatingMachines
public import Mathlib.Basic.Finite.Defs

/-!
# FIFO automata and their traces

A FIFO automaton is a finite automaton over the sends $!a$ and receives $?a$ of the messages $a$ of
a finite alphabet, all of whose states are accepting. Its sends append a message to a single
unbounded first-in first-out queue, and its receives remove one from the front.

## Main definitions

- `FIFOAutomaton`: a FIFO automaton, with its states, initial state and transitions.
- `FIFOAutomaton.lts`: its steps between configurations, pairs of a state and a queue content.
- `FIFOAutomaton.traces`: the sequences of actions that label a sequence of steps from the
  initial configuration.
- `FIFOAutomaton.stableTraces`: the traces that end with an empty queue.

## Main results

- `FIFOAutomaton.lts_tr_send`, `FIFOAutomaton.lts_tr_recv`, `FIFOAutomaton.mem_traces`,
  `FIFOAutomaton.mem_stableTraces`: the definitions unfolded.

## Implementation notes

- The actions are those of communicating machines (`Action`): `Action.send a` for $!a$ and
  `Action.recv a` for $?a$.
- Every state is accepting, so the structure records no accepting states.
- A configuration is a pair `(q, w) : A.State × List Msg` of a state and the content of the queue,
  oldest message first; the initial configuration is `(A.init, [])`.

## References

* [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
  Decidable*][finkel2023synchronizability], §3.1, the paragraph before Definition 3.1, p. 33:7,
  which extends to FIFO automata the configurations, traces and stability of §2.2 and §2.3,
  pp. 33:4–33:5.
-/

public section

set_option autoImplicit false

namespace Cslib.Distributed.CommunicatingMachines

open Cslib

universe u v

/-- **FIFO automaton.** Let $\Sigma$ be a finite type of messages. A FIFO automaton over $\Sigma$
is a finite-state automaton $(Q, \mathrm{Act}(\Sigma), \delta, q_0)$ all of whose states are
accepting: a finite type $Q$ of states, an initial state $q_0 \in Q$, and a transition relation
$\delta$ on $Q$ labelled by the actions over $\Sigma$, the sends $!a$ and the receives $?a$ of
messages $a \in \Sigma$ (`Action`). Its actions operate on a single unbounded first-in first-out
queue of messages (`FIFOAutomaton.lts`). As every state is accepting, no set of accepting states
is recorded.

Source: the ATLAS roadmap page *FIFO automata and their traces*, after [A. Finkel and E. Lozes,
*Synchronizability of Communicating Finite State Machines is not Decidable* (§3.1,
p. 33:7)][finkel2023synchronizability]. -/
structure FIFOAutomaton (Msg : Type u) [Finite Msg] : Type (max u (v + 1)) where
  /-- The type $Q$ of states. -/
  State : Type v
  /-- There are finitely many states. -/
  finite_state : Finite State
  /-- The initial state $q_0$. -/
  init : State
  /-- The transition relation $\delta$, labelled by the sends $!a$ and the receives $?a$. -/
  machine : LTS State (Action Msg)

namespace FIFOAutomaton

variable {Msg : Type u} [Finite Msg] (A : FIFOAutomaton.{u, v} Msg)

/-- **Steps of a FIFO automaton.** For a FIFO automaton $A$ over a finite type $\Sigma$ of
messages, with states $Q$ and transition relation $\delta$, the labelled transition system whose
states are the configurations $(q, w) \in Q \times \Sigma^*$ of $A$, a state and the content of the
queue, oldest message first, and whose labels are the actions over $\Sigma$. A transition
$(q, !a, q') \in \delta$ leads from $(q, w)$ to $(q', w a)$ for every $w \in \Sigma^*$, adding $a$
at the end of the queue, and a transition $(q, ?a, q') \in \delta$ leads from $(q, a w)$ to
$(q', w)$, removing $a$ from its front.

Source: the ATLAS roadmap page *FIFO automata and their traces*, after [A. Finkel and E. Lozes,
*Synchronizability of Communicating Finite State Machines is not Decidable* (§3.1, p. 33:7, with
§2.3, p. 33:4)][finkel2023synchronizability]. -/
def lts : LTS (A.State × List Msg) (Action Msg) where
  Tr γ x γ' := match x with
    | .send a => A.machine.Tr γ.1 (.send a) γ'.1 ∧ γ'.2 = γ.2 ++ [a]
    | .recv a => A.machine.Tr γ.1 (.recv a) γ'.1 ∧ γ.2 = a :: γ'.2

/-- **Traces of a FIFO automaton.** For a FIFO automaton $A$ over a finite type $\Sigma$ of
messages, the set $\mathrm{Tr}(A)$ of its traces: the finite sequences $\tau$ of actions over
$\Sigma$ that label a sequence of steps of $A$ (`FIFOAutomaton.lts`) starting at the initial
configuration $(q_0, \varepsilon)$, the initial state with the empty queue.

Source: the ATLAS roadmap page *FIFO automata and their traces*, after [A. Finkel and E. Lozes,
*Synchronizability of Communicating Finite State Machines is not Decidable* (§3.1, p. 33:7, with
§2.3, pp. 33:4–33:5)][finkel2023synchronizability]. -/
def traces : Set (List (Action Msg)) :=
  A.lts.traces (A.init, [])

/-- **Stable traces of a FIFO automaton.** For a FIFO automaton $A$ over a finite type $\Sigma$ of
messages, a configuration $(q, w)$ is stable when its queue $w$ is empty, and a trace $\tau$ of
$A$ is stable when it leads from the initial configuration $(q_0, \varepsilon)$ to a stable
configuration: some sequence of steps of $A$ (`FIFOAutomaton.lts`) labelled by $\tau$ goes from
$(q_0, \varepsilon)$ to $(q, \varepsilon)$ for some state $q$.

Source: the ATLAS roadmap page *FIFO automata and their traces*, after [A. Finkel and E. Lozes,
*Synchronizability of Communicating Finite State Machines is not Decidable* (§3.1, p. 33:7, with
§2.3, pp. 33:4–33:5)][finkel2023synchronizability]. -/
def stableTraces : Set (List (Action Msg)) :=
  {τ | ∃ q : A.State, A.lts.MTr (A.init, []) τ (q, [])}

variable {A}

/-- **Send steps of a FIFO automaton.** For a FIFO automaton $A$ with transition relation
$\delta$, a step labelled by the send $!a$ leads from a configuration $(q, w)$ to a configuration
$(q', w')$ exactly when $(q, !a, q') \in \delta$ and $w' = w a$. -/
theorem lts_tr_send {γ γ' : A.State × List Msg} {a : Msg} :
    A.lts.Tr γ (.send a) γ' ↔ A.machine.Tr γ.1 (.send a) γ'.1 ∧ γ'.2 = γ.2 ++ [a] :=
  Iff.rfl

/-- **Receive steps of a FIFO automaton.** For a FIFO automaton $A$ with transition relation
$\delta$, a step labelled by the receive $?a$ leads from a configuration $(q, w)$ to a
configuration $(q', w')$ exactly when $(q, ?a, q') \in \delta$ and $w = a w'$. -/
theorem lts_tr_recv {γ γ' : A.State × List Msg} {a : Msg} :
    A.lts.Tr γ (.recv a) γ' ↔ A.machine.Tr γ.1 (.recv a) γ'.1 ∧ γ.2 = a :: γ'.2 :=
  Iff.rfl

/-- **Membership in the traces of a FIFO automaton.** A finite sequence $\tau$ of actions is a
trace of a FIFO automaton $A$ exactly when some sequence of steps of $A$ labelled by $\tau$ starts
at the initial configuration $(q_0, \varepsilon)$. -/
theorem mem_traces {τ : List (Action Msg)} :
    τ ∈ A.traces ↔ ∃ γ : A.State × List Msg, A.lts.MTr (A.init, []) τ γ :=
  Iff.rfl

/-- **Membership in the stable traces of a FIFO automaton.** A finite sequence $\tau$ of actions
is a stable trace of a FIFO automaton $A$ exactly when some sequence of steps of $A$ labelled by
$\tau$ goes from the initial configuration $(q_0, \varepsilon)$ to a configuration
$(q, \varepsilon)$ with empty queue. -/
theorem mem_stableTraces {τ : List (Action Msg)} :
    τ ∈ A.stableTraces ↔ ∃ q : A.State, A.lts.MTr (A.init, []) τ (q, []) :=
  Iff.rfl

end FIFOAutomaton

end Cslib.Distributed.CommunicatingMachines
