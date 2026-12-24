/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Execution

/-!
# Distributed systems with FIFO channels

The model of distributed systems of Chandy and Lamport. Processes `P`, with states in `Q`,
exchange messages in `M` along reliable FIFO channels `C`, each leading from its source process to
its target process; several channels may lead from one process to another, and a channel may lead
from a process to itself.

* `Event`: an event of a process changes the state of the process and at most one channel: it
  sends a message along a channel, or receives one along a channel.
* `GlobalState`: the state of every process and the messages in transit along every channel.
* `GlobalState.CanOccur`, `GlobalState.next`: when an event can occur in a global state, and the
  global state after it.
* `System`, `System.lts`, `System.IsComputation`: a system, its labelled transition system, and
  its computations, the executions of that transition system from the initial global state.

## Implementation notes

The type `Action` of what an event does to the channels is a helper without a page of its own.
A system's events send messages only along channels from their process and receive them only
along channels to it. The global state after an event is defined for every event and global
state, also when the event cannot occur.

## References

* [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of distributed
  systems* (§2)][chandy1985snapshots]
-/

@[expose] public section

namespace Cslib.Distributed.ChandyLamport

variable {P C Q M : Type*}

-- What an event does to the channels: nothing, sending the message `m` along the channel `c`, or
-- receiving the message `m` along the channel `c`.
@[nolint docBlame]
inductive Action (C M : Type*) where
  /-- The event changes no channel. -/
  | internal : Action C M
  /-- The event sends the message `m` along the channel `c`. -/
  | send (c : C) (m : M) : Action C M
  /-- The event receives the message `m` along the channel `c`. -/
  | recv (c : C) (m : M) : Action C M

/-- **Events of a FIFO system.** An event consists of a process $p$, the state of $p$ when the
event starts and its state when it ends, and its effect on the channels: none, the sending of a
message $m$ along a channel $c$, or the receipt of a message $m$ along a channel $c$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
structure Event (P C Q M : Type*) where
  /-- The process in which the event occurs. -/
  proc : P
  /-- The state of the process when the event starts. -/
  pre : Q
  /-- The state of the process when the event ends. -/
  post : Q
  /-- What the event does to the channels. -/
  act : Action C M

/-- **Global states of a FIFO system.** A global state gives the state of every process and, for
every channel $c$, the state of $c$: the sequence of messages sent along $c$ and not yet received,
oldest first.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
@[ext]
structure GlobalState (P C Q M : Type*) where
  /-- The state of each process. -/
  state : P → Q
  /-- `chan c` lists the messages in transit along the channel `c`, oldest first. -/
  chan : C → List M

namespace GlobalState

/-- **Events that can occur in a global state of a FIFO system.** An event $e$ of a process $p$,
starting from the state $s$ of $p$, can occur in a global state $S$ if the state of $p$ in $S$ is
$s$ and, when $e$ receives a message $m$ along a channel $c$, the channel $c$ has $m$ at its head
in $S$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
def CanOccur (S : GlobalState P C Q M) (e : Event P C Q M) : Prop :=
  S.state e.proc = e.pre ∧ ∀ c m, e.act = .recv c m → (S.chan c).head? = some m

variable [DecidableEq P] [DecidableEq C]

/-- **The global state after an event of a FIFO system.** The global state
$\mathrm{next}(S, e)$ after an event $e$ of a process $p$ in a global state $S$ agrees with $S$,
except that the state of $p$ is its state when $e$ ends; that, when $e$ sends a message $m$ along
a channel $c$, the message $m$ is added at the tail of $c$; and that, when $e$ receives a message
along a channel $c$, the message at the head of $c$ is deleted. It is defined for every $S$ and
$e$; a receipt along an empty channel leaves it empty.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots], where $\mathrm{next}(S, e)$ is defined only when
$e$ can occur in $S$. -/
def next (S : GlobalState P C Q M) (e : Event P C Q M) : GlobalState P C Q M where
  state := Function.update S.state e.proc e.post
  chan c :=
    match e.act with
    | .internal => S.chan c
    | .send d m => if c = d then S.chan c ++ [m] else S.chan c
    | .recv d _ => if c = d then (S.chan c).tail else S.chan c

end GlobalState

/-- **FIFO systems.** A distributed system with reliable FIFO channels is given by its processes,
its channels, each leading from a source process to a target process (several channels may lead
from one process to another, and a channel may lead from a process to itself), an initial state
for each process, and a set of events, in which every event that sends a message along a channel
occurs in the channel's source, and every event that receives a message along a channel occurs in
the channel's target.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots], which is stated there for finitely many
processes and channels. -/
structure System (P C Q M : Type*) where
  /-- The process from which each channel leads. -/
  src : C → P
  /-- The process to which each channel leads. -/
  tgt : C → P
  /-- The initial state of each process. -/
  init : P → Q
  /-- The events of the processes. -/
  events : Set (Event P C Q M)
  /-- An event sends messages only along channels from its process. -/
  src_eq_of_send : ∀ e ∈ events, ∀ c m, e.act = .send c m → src c = e.proc
  /-- An event receives messages only along channels to its process. -/
  tgt_eq_of_recv : ∀ e ∈ events, ∀ c m, e.act = .recv c m → tgt c = e.proc

namespace System

/-- **The initial global state of a FIFO system.** Every process is in its initial state and
every channel is empty.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
def initial (sys : System P C Q M) : GlobalState P C Q M :=
  ⟨sys.init, fun _ => []⟩

variable [DecidableEq P] [DecidableEq C]

/-- **The transition system of a FIFO system.** An event $e$ takes a global state $S$ to a global
state $S'$ when $e$ is an event of the system that can occur in $S$ and $S' = \mathrm{next}(S, e)$
is the global state after $e$ in $S$: the state of the process of $e$ becomes its state when $e$
ends, a message that $e$ sends along a channel is added at the tail of the channel, and a message
that $e$ receives along a channel is deleted from its head.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
def lts (sys : System P C Q M) : LTS (GlobalState P C Q M) (Event P C Q M) where
  Tr S e S' := e ∈ sys.events ∧ S.CanOccur e ∧ S' = S.next e

/-- **Computations of a FIFO system.** The events $\mathit{seq} = (e_0, \dots, e_{n-1})$ form a
computation with global states $S_0, \dots, S_n$, ending in $S_n = S$, when $S_0$ is the initial
global state and each $e_k$ is an event of the system that can occur in $S_k$, with
$S_{k+1} = \mathrm{next}(S_k, e_k)$ the global state after $e_k$ in $S_k$: the state of the process
of $e_k$ becomes its state when $e_k$ ends, a message that $e_k$ sends along a channel is added at
the tail of the channel, and a message that $e_k$ receives along a channel is deleted from its
head.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
def IsComputation (sys : System P C Q M) (seq : List (Event P C Q M)) (S : GlobalState P C Q M)
    (Ss : List (GlobalState P C Q M)) : Prop :=
  sys.lts.Execution sys.initial seq S Ss

end System

end Cslib.Distributed.ChandyLamport
