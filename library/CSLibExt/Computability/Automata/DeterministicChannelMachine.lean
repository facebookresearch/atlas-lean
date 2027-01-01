/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.CommunicatingMachines
public import Cslib.Foundations.Semantics.LTS.OmegaExecution

/-!
# Deterministic channel machines

A deterministic channel machine is a finite-state automaton with one unbounded, reliable,
first-in, first-out channel of messages. A transition writes a message at the tail of the channel
or reads one from its head. Two conditions make the machine deterministic: a state and an action
have at most one next state, and a writing transition is the only transition from its state.

The transition relation on the control states and the transition graph on configurations are
labelled transition systems, `Cslib.LTS`. Computations are its executions, `Cslib.LTS.Execution`
and `Cslib.LTS.OmegaExecution`, from the initial state with an empty channel.

## Main definitions

* `DeterministicChannelMachine`: the machines, with `transitionGraph` the graph on configurations,
  the pairs of a control state and a channel content.
* `DeterministicChannelMachine.IsFiniteComputation`,
  `DeterministicChannelMachine.IsInfiniteComputation`: finite and infinite computations.
* `DeterministicChannelMachine.IsHaltingComputation`,
  `DeterministicChannelMachine.HasHaltingComputation`: halting computations and the halting problem.
* `DeterministicChannelMachine.IsBlockingConfiguration`, `DeterministicChannelMachine.IsBlocking`:
  blocking configurations and machines.

## Implementation notes

The actions `m!` and `m?` are `Action.send m` and `Action.recv m`, from
`Cslib.Distributed.CommunicatingMachines`. The machines of that module exchange messages between
several peers, with a channel for each ordered pair of them; here one machine writes to and reads
from a single channel.

## References

* [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time
  Synthesis is Hard!* (Section 3 and Appendices C and D)][brihaye2016realtimearxiv]
* [H.-M. Ho, R. Zhou and T. M. Jones, *On Verifying Timed Hyperproperties*
  (Section 4)][ho2019hyperproperties]
-/

@[expose] public section

namespace Cslib.Automata

open Cslib.Distributed.CommunicatingMachines (Action)

/-- **Deterministic channel machine.** A tuple
$\langle S, s_0, s_{\mathrm{halt}}, M, \Delta \rangle$ of a finite set $S$ of control states, an
initial state $s_0$, a halting state $s_{\mathrm{halt}} \neq s_0$, a finite set $M$ of messages and
a transition relation $\Delta \subseteq S \times \{m!, m? \mid m \in M\} \times S$, where $m!$
writes the message $m$ and $m?$ reads it, such that

1. if $(s, a, s') \in \Delta$ and $(s, a, s'') \in \Delta$, then $s' = s''$;
2. if $(s, m!, s') \in \Delta$, then this is the only transition from $s$ in $\Delta$.

The halting state may have outgoing transitions.

Source: [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time
Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D,
pp. 17 and 19)][brihaye2016realtimearxiv]. Section 3 leaves $s_{\mathrm{halt}} \neq s_0$ unstated
in the initial tuple; Appendices C and D and the next source have it.

Source: [H.-M. Ho, R. Zhou and T. M. Jones, *On Verifying Timed Hyperproperties* (Section 4,
p. 20:11)][ho2019hyperproperties]. -/
structure DeterministicChannelMachine (S M : Type*) [Finite S] [Finite M] where
  /-- The initial state `s₀`. -/
  initial : S
  /-- The halting state. -/
  halt : S
  /-- The halting state is not the initial state. -/
  halt_ne_initial : halt ≠ initial
  /-- The transition relation `Δ` on the control states. -/
  control : LTS S (Action M)
  /-- A state and an action have at most one next state. -/
  eq_of_tr {s : S} {a : Action M} {s' s'' : S} :
    control.Tr s a s' → control.Tr s a s'' → s' = s''
  /-- A writing transition is the only transition from its state. -/
  eq_of_tr_send {s : S} {m : M} {s' : S} {a : Action M} {s'' : S} :
    control.Tr s (.send m) s' → control.Tr s a s'' → a = .send m ∧ s'' = s'

namespace DeterministicChannelMachine

variable {S M : Type*} [Finite S] [Finite M] (D : DeterministicChannelMachine S M)

/-- **Transition graph of a deterministic channel machine.** Let $D$ be a deterministic channel
machine with finite sets $S$ of control states and $M$ of messages and with transition relation
$\Delta$. The vertices of its transition graph are the configurations $(s, x)$, pairs of a control
state $s \in S$ and a finite word $x$ over $M$, the content of the channel from head to tail. Its
labelled edges are

- $(s, x) \xrightarrow{m!} (s', xm)$ for each $(s, m!, s') \in \Delta$ and each word $x$, which
  writes $m$ at the tail of the channel;
- $(s, mx) \xrightarrow{m?} (s', x)$ for each $(s, m?, s') \in \Delta$ and each word $x$, which
  reads $m$ from the head of the channel.

Sources:
- [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time
  Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D,
  pp. 17 and 19)][brihaye2016realtimearxiv]
- [H.-M. Ho, R. Zhou and T. M. Jones, *On Verifying Timed Hyperproperties* (Section 4,
  p. 20:11)][ho2019hyperproperties] -/
def transitionGraph : LTS (S × List M) (Action M) where
  Tr c a c' := D.control.Tr c.1 a c'.1 ∧
    match a with
    | .send m => c'.2 = c.2 ++ [m]
    | .recv m => c.2 = m :: c'.2

/-- **Finite computation of a deterministic channel machine.** Let $D$ be a deterministic channel
machine with initial state $s_0$. A finite computation of $D$ is a finite path in its transition
graph that starts at $(s_0, \varepsilon)$, the initial state with an empty channel. It is given by
the list of its configurations and the list of the actions between them. The path may have length
$0$ and need not be maximal.

Source: [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time
Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D,
pp. 17 and 19)][brihaye2016realtimearxiv]. -/
def IsFiniteComputation (cs : List (S × List M)) (as : List (Action M)) : Prop :=
  ∃ c, D.transitionGraph.Execution (D.initial, []) as c cs

/-- **Infinite computation of a deterministic channel machine.** Let $D$ be a deterministic channel
machine with initial state $s_0$. An infinite computation of $D$ is an infinite path in its
transition graph that starts at $(s_0, \varepsilon)$, the initial state with an empty channel. It is
given by the sequence of its configurations and the sequence of the actions between them.

Source: [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time
Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D,
pp. 17 and 19)][brihaye2016realtimearxiv]. -/
def IsInfiniteComputation (cs : ωSequence (S × List M)) (as : ωSequence (Action M)) : Prop :=
  cs 0 = (D.initial, []) ∧ D.transitionGraph.OmegaExecution cs as

/-- **Halting computation of a deterministic channel machine.** Let $D$ be a deterministic channel
machine with initial state $s_0$ and halting state $s_{\mathrm{halt}}$. A halting computation of $D$
is a finite path in its transition graph from $(s_0, \varepsilon)$, the initial state with an empty
channel, to $(s_{\mathrm{halt}}, x)$ for some channel content $x$. It is given by the list of its
configurations and the list of the actions between them.

Sources:
- [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time
  Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D,
  pp. 17 and 19)][brihaye2016realtimearxiv]
- [H.-M. Ho, R. Zhou and T. M. Jones, *On Verifying Timed Hyperproperties* (Section 4,
  p. 20:11)][ho2019hyperproperties] -/
def IsHaltingComputation (cs : List (S × List M)) (as : List (Action M)) : Prop :=
  ∃ x, D.transitionGraph.Execution (D.initial, []) as (D.halt, x) cs

/-- **Halting problem for deterministic channel machines.** The halting problem asks, for a
deterministic channel machine $D$ with initial state $s_0$ and halting state $s_{\mathrm{halt}}$,
whether $D$ has a halting computation: a finite path in its transition graph from
$(s_0, \varepsilon)$, the initial state with an empty channel, to $(s_{\mathrm{halt}}, x)$ for some
channel content $x$.

Sources:
- [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time
  Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D,
  pp. 17 and 19)][brihaye2016realtimearxiv]
- [H.-M. Ho, R. Zhou and T. M. Jones, *On Verifying Timed Hyperproperties* (Section 4,
  p. 20:11)][ho2019hyperproperties] -/
def HasHaltingComputation : Prop :=
  ∃ cs as, D.IsHaltingComputation cs as

/-- **Blocking configuration of a deterministic channel machine.** Let $D$ be a deterministic
channel machine with initial state $s_0$, halting state $s_{\mathrm{halt}}$ and transition relation
$\Delta$. A blocking configuration of $D$ is a pair $(s, x)$ of a control state $s$ and a channel
content $x$ such that

- $(s, x)$ is reachable in the transition graph of $D$ from $(s_0, \varepsilon)$, the initial state
  with an empty channel;
- $s \neq s_{\mathrm{halt}}$, and every transition from $s$ in $\Delta$, if there is any, is a read;
- $x$ is empty, or $\Delta$ has no transition from $s$ that reads the first letter of $x$.

Source: [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time
Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D,
pp. 17 and 19)][brihaye2016realtimearxiv]. -/
def IsBlockingConfiguration (c : S × List M) : Prop :=
  D.transitionGraph.CanReach (D.initial, []) c ∧ c.1 ≠ D.halt ∧
    (∀ a s', D.control.Tr c.1 a s' → ∃ m, a = .recv m) ∧
    (c.2 = [] ∨ ∃ m x, c.2 = m :: x ∧ ∀ s', ¬ D.control.Tr c.1 (.recv m) s')

/-- **Blocking deterministic channel machine.** A deterministic channel machine is blocking if one
of its computations reaches a blocking configuration: a pair $(s, x)$ of a control state $s$ other
than the halting state and a channel content $x$ such that every transition from $s$, if there is
any, is a read, and either $x$ is empty or no transition from $s$ reads the first letter of $x$.

Source: [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time
Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D,
pp. 17 and 19)][brihaye2016realtimearxiv]. -/
def IsBlocking : Prop :=
  ∃ c, D.IsBlockingConfiguration c

end DeterministicChannelMachine

end Cslib.Automata
