/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Synchronizability of communicating machines

Communicating machines exchange messages through unbounded FIFO channels, one channel for each
ordered pair of distinct peers (the peer-to-peer semantics). A system of such machines is
*synchronizable* when the sequences of messages it sends, together with the configurations they
lead to when every channel is empty, are the same under this asynchronous semantics as under
rendezvous communication, where each message is received at the moment it is sent. It is
*language synchronizable* when the sequences of sent messages alone are the same. These
definitions follow Section 2 of [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite
State Machines is not Decidable*][finkel2023synchronizability], as far as synchronizability needs
them.

## Main definitions

- `MessageSet`: messages, each with a sender and a different receiver among `n` peers.
- `Action`, `MessageSet.peer`, `MessageSet.Act`: sends and receives, and the peer that performs
  each of them.
- `MessageSet.IsFIFO`, `MessageSet.IsBoundedFIFO`, `IsSynchronous`, `MessageSet.IsStable`: FIFO,
  `k`-bounded FIFO, synchronous and stable sequences of actions.
- `System`, `System.Config`, `System.Step`: systems of communicating machines, their
  configurations and their steps.
- `System.IsTrace`, `System.boundedTraces`, `System.traces`: the traces of a system.
- `System.observations`, `System.Synchronizable`, `System.LanguageSynchronizable`.

## Main results

- `System.isTrace_iff`: a sequence of actions is a trace of a system exactly when it is FIFO and
  its projection on each peer labels a path of that peer's machine from its initial state.

## Implementation notes

- Peers are `0, …, n - 1` (`Fin n`); the source numbers them `1, …, p`.
- The source asks for finitely many messages, at least one peer, and finitely many states for each
  peer. None of the definitions needs these assumptions, so they are left out.
- A step changes only the state of the peer that acts and the channel of its message.
- The source's sets of observations (`I_k(S)`, Section 2.4) join a set of message sequences and a
  set of pairs. Here such a set is a set of elements of a sum type, message sequences on the left
  and pairs on the right.

## References

* [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
  Decidable* (Sections 1 and 2)][finkel2023synchronizability]
-/

@[expose] public section

namespace Cslib.Distributed.CommunicatingMachines

open Cslib

universe u v

/-- **Message set of communicating machines.** A message set over a type $\Sigma$ of messages and
$n \ge 0$ peers, numbered $0, \dots, n - 1$, gives each message $a \in \Sigma$ a sender
$\mathrm{src}(a)$ and a receiver $\mathrm{dst}(a)$, with $\mathrm{src}(a) \ne \mathrm{dst}(a)$.
For $n = 0$ there are no messages.

Source: introduced here, for the message sets of [A. Finkel and E. Lozes, *Synchronizability of
Communicating Finite State Machines is not Decidable* (§2.1)][finkel2023synchronizability], which
are defined there for finitely many messages and $p \ge 1$ peers numbered $1, \dots, p$. -/
structure MessageSet (Msg : Type u) (n : ℕ) where
  /-- The sender of each message. -/
  src : Msg → Fin n
  /-- The receiver of each message. -/
  dst : Msg → Fin n
  /-- No message goes from a peer to itself. -/
  src_ne_dst : ∀ a, src a ≠ dst a

/-- **Action of communicating machines.** An action over a type $\Sigma$ of messages is the send
$!a$ or the receive $?a$ of a message $a \in \Sigma$.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.2)][finkel2023synchronizability]. -/
inductive Action (Msg : Type u) where
  /-- The send $!a$ of the message $a$. -/
  | send (a : Msg)
  /-- The receive $?a$ of the message $a$. -/
  | recv (a : Msg)

/-- **Sent messages of a sequence of actions of communicating machines.** For a finite sequence
$\tau$ of actions over a type $\Sigma$ of messages, $\tau{\upharpoonright}!$ is the sequence of the
messages $a$ of the sends $!a$ in $\tau$, in order.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.2)][finkel2023synchronizability]. -/
def sends {Msg : Type u} (τ : List (Action Msg)) : List Msg :=
  τ.filterMap fun
    | .send a => some a
    | .recv _ => none

/-- **Synchronous sequence of actions of communicating machines.** A finite sequence of actions
over a type $\Sigma$ of messages is synchronous when it is
$!a_1\, ?a_1\, !a_2\, ?a_2 \cdots !a_\ell\, ?a_\ell$ for some $\ell \ge 0$ and messages
$a_1, \dots, a_\ell \in \Sigma$.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.2)][finkel2023synchronizability]. -/
def IsSynchronous {Msg : Type u} (τ : List (Action Msg)) : Prop :=
  ∃ w : List Msg, τ = w.flatMap fun a => [.send a, .recv a]

theorem sends_append {Msg : Type u} (τ₁ τ₂ : List (Action Msg)) :
    sends (τ₁ ++ τ₂) = sends τ₁ ++ sends τ₂ :=
  List.filterMap_append

-- The messages sent in the synchronous sequence `!a₁ ?a₁ ⋯ !aₗ ?aₗ` are `a₁ ⋯ aₗ`.
theorem sends_flatMap {Msg : Type u} (w : List Msg) :
    sends (w.flatMap fun a => [.send a, .recv a]) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons, sends_append, ih]
    rfl

namespace MessageSet

variable {Msg : Type u} {n : ℕ} (M : MessageSet Msg n)

/-- **Peer of an action of communicating machines.** For a message set $M$ with sender and
receiver maps $\mathrm{src}$ and $\mathrm{dst}$, the peer that performs an action: the sender
$\mathrm{src}(a)$ for the send $!a$ and the receiver $\mathrm{dst}(a)$ for the receive $?a$.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.2)][finkel2023synchronizability]. -/
def peer : Action Msg → Fin n
  | .send a => M.src a
  | .recv a => M.dst a

/-- **Actions of a peer of communicating machines.** For a message set $M$ with sender and
receiver maps $\mathrm{src}$ and $\mathrm{dst}$, the actions of peer $i$: the sends $!a$ with
$\mathrm{src}(a) = i$ and the receives $?a$ with $\mathrm{dst}(a) = i$.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.2)][finkel2023synchronizability]. -/
abbrev Act (i : Fin n) : Type u := {x : Action Msg // M.peer x = i}

/-- **Projection on a peer of communicating machines.** For a message set $M$, a peer $i$ and a
finite sequence $\tau$ of actions over $M$, the subsequence of $\tau$ made of the actions of peer
$i$ (the sends $!a$ with sender $i$ and the receives $?a$ with receiver $i$).

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.2)][finkel2023synchronizability]. -/
def onPeer (i : Fin n) (τ : List (Action Msg)) : List (M.Act i) :=
  τ.filterMap fun x => if h : M.peer x = i then some ⟨x, h⟩ else none

/-- **Messages sent on a channel of communicating machines.** For a message set $M$ with sender
and receiver maps $\mathrm{src}$ and $\mathrm{dst}$, peers $i$ and $j$ and a finite sequence
$\tau$ of actions over $M$, the sequence of the messages $a$ with $\mathrm{src}(a) = i$ and
$\mathrm{dst}(a) = j$ whose sends $!a$ occur in $\tau$, in order.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.2)][finkel2023synchronizability]. -/
def sentOn (i j : Fin n) (τ : List (Action Msg)) : List Msg :=
  τ.filterMap fun
    | .send a => if M.src a = i ∧ M.dst a = j then some a else none
    | .recv _ => none

/-- **Messages received on a channel of communicating machines.** For a message set $M$ with
sender and receiver maps $\mathrm{src}$ and $\mathrm{dst}$, peers $i$ and $j$ and a finite
sequence $\tau$ of actions over $M$, the sequence of the messages $a$ with $\mathrm{src}(a) = i$
and $\mathrm{dst}(a) = j$ whose receives $?a$ occur in $\tau$, in order.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.2)][finkel2023synchronizability]. -/
def recvOn (i j : Fin n) (τ : List (Action Msg)) : List Msg :=
  τ.filterMap fun
    | .send _ => none
    | .recv a => if M.src a = i ∧ M.dst a = j then some a else none

/-- **FIFO sequence of actions of communicating machines.** For a message set $M$, a finite
sequence $\tau$ of actions over $M$ is FIFO when, for every prefix $\tau'$ of $\tau$ and all peers
$i \ne j$, the sequence of the messages from $i$ that $j$ receives in $\tau'$ is a prefix of the
sequence of the messages that $i$ sends to $j$ in $\tau'$.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.2)][finkel2023synchronizability]. -/
def IsFIFO (τ : List (Action Msg)) : Prop :=
  ∀ τ', τ' <+: τ → ∀ i j, i ≠ j → M.recvOn i j τ' <+: M.sentOn i j τ'

/-- **Bounded FIFO sequence of actions of communicating machines.** For a message set $M$ and
$k \in \mathbb{N}$, a finite sequence $\tau$ of actions over $M$ is $k$-bounded FIFO when, for
every prefix $\tau'$ of $\tau$ and all peers $i \ne j$, the sequence of the messages that $i$
sends to $j$ in $\tau'$ is the sequence of the messages from $i$ that $j$ receives in $\tau'$
followed by a sequence $w$ of at most $k$ messages, those pending from $i$ to $j$.

Source: introduced here, for the $k$-bounded FIFO traces of [A. Finkel and E. Lozes,
*Synchronizability of Communicating Finite State Machines is not Decidable*
(§2.2)][finkel2023synchronizability], which are defined there for $k \ge 1$. -/
def IsBoundedFIFO (k : ℕ) (τ : List (Action Msg)) : Prop :=
  ∀ τ', τ' <+: τ → ∀ i j, i ≠ j →
    ∃ w : List Msg, M.sentOn i j τ' = M.recvOn i j τ' ++ w ∧ w.length ≤ k

/-- **Stable sequence of actions of communicating machines.** For a message set $M$, a finite
sequence $\tau$ of actions over $M$ is stable when, for all peers $i \ne j$, the sequence of the
messages that $i$ sends to $j$ in $\tau$ equals the sequence of the messages from $i$ that $j$
receives in $\tau$: no message is pending at the end of $\tau$.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.2)][finkel2023synchronizability]. -/
def IsStable (τ : List (Action Msg)) : Prop :=
  ∀ i j, i ≠ j → M.sentOn i j τ = M.recvOn i j τ

/-! ### Basic properties -/

@[simp] theorem peer_send (a : Msg) : M.peer (.send a) = M.src a := rfl

@[simp] theorem peer_recv (a : Msg) : M.peer (.recv a) = M.dst a := rfl

@[simp] theorem onPeer_nil (i : Fin n) : M.onPeer i [] = [] := rfl

@[simp] theorem sentOn_nil (i j : Fin n) : M.sentOn i j [] = [] := rfl

@[simp] theorem recvOn_nil (i j : Fin n) : M.recvOn i j [] = [] := rfl

theorem onPeer_append (i : Fin n) (τ₁ τ₂ : List (Action Msg)) :
    M.onPeer i (τ₁ ++ τ₂) = M.onPeer i τ₁ ++ M.onPeer i τ₂ :=
  List.filterMap_append

theorem onPeer_singleton (i : Fin n) (x : Action Msg) :
    M.onPeer i [x] = if h : M.peer x = i then [⟨x, h⟩] else [] := by
  by_cases h : M.peer x = i <;> simp [onPeer, h]

theorem sentOn_append (i j : Fin n) (τ₁ τ₂ : List (Action Msg)) :
    M.sentOn i j (τ₁ ++ τ₂) = M.sentOn i j τ₁ ++ M.sentOn i j τ₂ :=
  List.filterMap_append

theorem recvOn_append (i j : Fin n) (τ₁ τ₂ : List (Action Msg)) :
    M.recvOn i j (τ₁ ++ τ₂) = M.recvOn i j τ₁ ++ M.recvOn i j τ₂ :=
  List.filterMap_append

@[simp] theorem sentOn_singleton_send (i j : Fin n) (a : Msg) :
    M.sentOn i j [.send a] = if M.src a = i ∧ M.dst a = j then [a] else [] := by
  by_cases h : M.src a = i ∧ M.dst a = j <;> simp [sentOn, h]

@[simp] theorem sentOn_singleton_recv (i j : Fin n) (a : Msg) : M.sentOn i j [.recv a] = [] :=
  rfl

@[simp] theorem recvOn_singleton_send (i j : Fin n) (a : Msg) : M.recvOn i j [.send a] = [] :=
  rfl

@[simp] theorem recvOn_singleton_recv (i j : Fin n) (a : Msg) :
    M.recvOn i j [.recv a] = if M.src a = i ∧ M.dst a = j then [a] else [] := by
  by_cases h : M.src a = i ∧ M.dst a = j <;> simp [recvOn, h]

end MessageSet

/-- **System of communicating machines.** For a message set $M$ with $n$ peers, a system over $M$
gives each peer $i$ a machine: a type $Q_i$ of states, an initial state $q_{0,i} \in Q_i$ and a
transition relation on $Q_i$ labelled by the actions of peer $i$ (the sends $!a$ with sender $i$
and the receives $?a$ with receiver $i$).

Source: introduced here, for the systems of communicating machines of [A. Finkel and E. Lozes,
*Synchronizability of Communicating Finite State Machines is not Decidable*
(§2.3)][finkel2023synchronizability], which are defined there with a finite automaton for each
peer, all its states accepting. -/
structure System {Msg : Type u} {n : ℕ} (M : MessageSet Msg n) : Type (max u (v + 1)) where
  /-- The type $Q_i$ of states of each peer $i$. -/
  State : Fin n → Type v
  /-- The initial state $q_{0,i} \in Q_i$ of each peer $i$. -/
  init : (i : Fin n) → State i
  /-- The transition relation of each peer $i$ on $Q_i$, labelled by the actions of $i$. -/
  machine : (i : Fin n) → LTS (State i) (M.Act i)

namespace System

variable {Msg : Type u} {n : ℕ} {M : MessageSet Msg n} (S : System.{u, v} M)

/-- **Configuration of communicating machines.** For a system $S$ of communicating machines with
$n$ peers over a message set, a configuration gives each peer $i$ a state $q_i$ of its machine
and each ordered pair of peers $i \ne j$ the content $w_{i,j}$ of the channel from $i$ to $j$, a
finite sequence of messages, oldest first.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.3)][finkel2023synchronizability]. -/
@[ext]
structure Config where
  /-- The state $q_i$ of each peer $i$. -/
  state : (i : Fin n) → S.State i
  /-- The content $w_{i,j}$ of the channel from each peer $i$ to each peer $j \ne i$, oldest
  message first. -/
  chan : (i j : Fin n) → i ≠ j → List Msg

/-- **Initial configuration of communicating machines.** For a system $S$ of communicating
machines, the configuration in which every peer is in its initial state and every channel is
empty.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.3)][finkel2023synchronizability]. -/
def initConfig : S.Config := ⟨S.init, fun _ _ _ => []⟩

/-- **Stable configuration of communicating machines.** For a system $S$ of communicating
machines, a configuration is stable when every channel from a peer $i$ to a peer $j \ne i$ is
empty.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.3)][finkel2023synchronizability]. -/
def Config.IsStable {S : System.{u, v} M} (γ : S.Config) : Prop :=
  ∀ i j (h : i ≠ j), γ.chan i j h = []

/-- **Step of communicating machines.** For a system $S$ of communicating machines over a message
set with sender and receiver maps $\mathrm{src}$ and $\mathrm{dst}$, a step from a configuration
$\gamma$ to a configuration $\gamma'$ labelled by an action. Let $a$ be a message, with sender
$i = \mathrm{src}(a)$ and receiver $j = \mathrm{dst}(a)$. A step labelled by the send $!a$ is
one where the machine of $i$ has a transition labelled $!a$ from its state in $\gamma$ to its
state in $\gamma'$, and the channel from $i$ to $j$ in $\gamma'$ is the one in $\gamma$ followed
by $a$. A step labelled by the receive $?a$ is one where the channel from $i$ to $j$ in $\gamma$
is $a$ followed by the one in $\gamma'$, and the machine of $j$ has a transition labelled $?a$
from its state in $\gamma$ to its state in $\gamma'$. In both cases every other peer has the same
state, and every other channel the same content, in $\gamma$ and in $\gamma'$.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.3)][finkel2023synchronizability]. -/
inductive Step : S.Config → Action Msg → S.Config → Prop
  /-- The send $!a$ of a message $a$ by its sender. -/
  | send (γ : S.Config) (a : Msg) (q : S.State (M.src a))
      (h : (S.machine (M.src a)).Tr (γ.state (M.src a)) ⟨.send a, rfl⟩ q) :
      Step γ (.send a)
        ⟨Function.update γ.state (M.src a) q, fun i j hij =>
          if M.src a = i ∧ M.dst a = j then γ.chan i j hij ++ [a] else γ.chan i j hij⟩
  /-- The receive $?a$ of a message $a$ by its receiver. -/
  | recv (γ : S.Config) (a : Msg) (q : S.State (M.dst a)) (w : List Msg)
      (h : (S.machine (M.dst a)).Tr (γ.state (M.dst a)) ⟨.recv a, rfl⟩ q)
      (hw : γ.chan (M.src a) (M.dst a) (M.src_ne_dst a) = a :: w) :
      Step γ (.recv a)
        ⟨Function.update γ.state (M.dst a) q, fun i j hij =>
          if M.src a = i ∧ M.dst a = j then w else γ.chan i j hij⟩

/-- **Transition system of communicating machines.** For a system $S$ of communicating machines
over a message set $M$, the labelled transition system whose states are the configurations of
$S$, whose labels are the actions over $M$ and whose transitions are the steps of $S$.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.3)][finkel2023synchronizability]. -/
def lts : LTS S.Config (Action Msg) := ⟨S.Step⟩

/-- **Trace of communicating machines.** For a system $S$ of communicating machines over a
message set $M$, a finite sequence $\tau$ of actions over $M$ is a trace of $S$ when it is
executable from the initial configuration (every peer in its initial state, every channel
empty): some sequence of steps of $S$ labelled by $\tau$ starts there.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.3)][finkel2023synchronizability]. -/
def IsTrace (τ : List (Action Msg)) : Prop :=
  τ ∈ S.lts.traces S.initConfig

/-- **Bounded traces of communicating machines.** For a system $S$ of communicating machines and
$k \in \mathbb{N}$, the set $\mathit{Tr}_k(S)$ of traces of $S$ (sequences of actions executable
from the initial configuration, in which every peer is in its initial state and every channel is
empty): for $k = 0$ the traces of $S$ that are synchronous (of the form
$!a_1\, ?a_1 \cdots !a_\ell\, ?a_\ell$), and for $k \ge 1$ the traces of $S$ that are $k$-bounded
FIFO (at most $k$ messages pending in each channel after each prefix).

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.3)][finkel2023synchronizability]. -/
def boundedTraces : ℕ → Set (List (Action Msg))
  | 0 => {τ | S.IsTrace τ ∧ IsSynchronous τ}
  | k + 1 => {τ | S.IsTrace τ ∧ M.IsBoundedFIFO (k + 1) τ}

/-- **Traces of communicating machines as a union.** For a system $S$ of communicating machines,
the set $\mathit{Tr}(S) = \bigcup_{k \ge 0} \mathit{Tr}_k(S)$, where $\mathit{Tr}_0(S)$ is the
set of traces of $S$ (sequences of actions executable from the initial configuration, in which
every peer is in its initial state and every channel is empty) that are synchronous (of the form
$!a_1\, ?a_1 \cdots !a_\ell\, ?a_\ell$)
and, for $k \ge 1$, $\mathit{Tr}_k(S)$ is the set of traces of $S$ that are $k$-bounded FIFO (at
most $k$ messages pending in each channel after each prefix).

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.3)][finkel2023synchronizability]. -/
def traces : Set (List (Action Msg)) := ⋃ k, S.boundedTraces k

/-- **Observations of communicating machines.** For a system $S$ of communicating machines over a
message set and a set $T$ of finite sequences of actions, the observations of $T$: the sequence
$\tau{\upharpoonright}!$ of messages sent in $\tau$, for each $\tau \in T$, and the pair
$(\tau{\upharpoonright}!, \gamma)$, for each $\tau \in T$ and each stable configuration $\gamma$
(every channel empty) that a sequence of steps of $S$ labelled by $\tau$ leads to from the initial
configuration. The sequences and the pairs are kept apart as the left and the right elements of
a sum type.

Source: introduced here, for the sets $\mathcal{I}_k(S)$ of [A. Finkel and E. Lozes,
*Synchronizability of Communicating Finite State Machines is not Decidable*
(§2.4)][finkel2023synchronizability], which are defined there for the set of synchronous traces of
$S$ ($k = 0$) and for the set of its $k$-bounded traces ($k \ge 1$). -/
def observations (T : Set (List (Action Msg))) : Set (List Msg ⊕ List Msg × S.Config) :=
  Sum.inl '' (sends '' T) ∪
    {o | ∃ τ ∈ T, ∃ γ : S.Config, S.lts.MTr S.initConfig τ γ ∧ γ.IsStable ∧
      o = Sum.inr (sends τ, γ)}

/-- **Synchronizable system of communicating machines.** A system $S$ of communicating machines is
synchronizable when $\mathit{sTr}_0(S) = \mathit{sTr}(S)$. The traces of $S$ are the sequences of
actions executable from the initial configuration, in which every peer is in its initial state and
every channel is empty. For a set $T$ of traces of $S$, the observations of $T$ are the sequence
$\tau{\upharpoonright}!$ of messages sent in each $\tau \in T$ and the pair
$(\tau{\upharpoonright}!, \gamma)$ for each $\tau \in T$ and each stable configuration $\gamma$
(every channel empty) that a sequence of steps of $S$ labelled by $\tau$ leads to from the initial
configuration. $\mathit{sTr}_0(S)$ is the set of observations of the traces of $S$ that are
synchronous (of the form $!a_1\, ?a_1 \cdots !a_\ell\, ?a_\ell$), and $\mathit{sTr}(S)$ is the set
of observations of $\mathit{Tr}(S) = \bigcup_{k \ge 0} \mathit{Tr}_k(S)$, where $\mathit{Tr}_0(S)$
is the set of synchronous traces of $S$ and, for $k \ge 1$, $\mathit{Tr}_k(S)$ is the set of traces
of $S$ that are $k$-bounded FIFO (at most $k$ messages pending in each channel after each prefix).

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (Definition 2.3)][finkel2023synchronizability]. -/
def Synchronizable : Prop :=
  S.observations (S.boundedTraces 0) = S.observations S.traces

/-- **Language-synchronizable system of communicating machines.** A system $S$ of communicating
machines is language synchronizable when $\mathit{sTr}^{w}_0(S) = \mathit{sTr}^{w}(S)$. The traces
of $S$ are the sequences of actions executable from the initial configuration, in which every peer
is in its initial state and every channel is empty. $\mathit{sTr}^{w}_0(S)$ is the set of the
sequences $\tau{\upharpoonright}!$ of messages sent in $\tau$, for $\tau$ a trace of $S$ that is
synchronous (of the form $!a_1\, ?a_1 \cdots !a_\ell\, ?a_\ell$), and $\mathit{sTr}^{w}(S)$ is the
set of the sequences $\tau{\upharpoonright}!$ for
$\tau \in \mathit{Tr}(S) = \bigcup_{k \ge 0} \mathit{Tr}_k(S)$, where $\mathit{Tr}_0(S)$ is the
set of synchronous traces of $S$ and, for $k \ge 1$, $\mathit{Tr}_k(S)$ is the set of traces of $S$
that are $k$-bounded FIFO (at most $k$ messages pending in each channel after each prefix).

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (Definition 2.3)][finkel2023synchronizability]. -/
def LanguageSynchronizable : Prop :=
  sends '' S.boundedTraces 0 = sends '' S.traces

/-! ### Steps, channels and peers -/

theorem Step.chan_append {γ γ' : S.Config} {x : Action Msg} (h : S.Step γ x γ') (i j : Fin n)
    (hij : i ≠ j) : γ.chan i j hij ++ M.sentOn i j [x] = M.recvOn i j [x] ++ γ'.chan i j hij := by
  cases h with
  | send a q h =>
    by_cases hc : M.src a = i ∧ M.dst a = j <;>
      simp [MessageSet.sentOn, MessageSet.recvOn, hc]
  | recv a q w h hw =>
    by_cases hc : M.src a = i ∧ M.dst a = j
    · obtain ⟨rfl, rfl⟩ := hc
      simp [MessageSet.sentOn, MessageSet.recvOn, hw]
    · simp [MessageSet.sentOn, MessageSet.recvOn, hc]

theorem Step.machine_mTr {γ γ' : S.Config} {x : Action Msg} (h : S.Step γ x γ') (i : Fin n) :
    (S.machine i).MTr (γ.state i) (M.onPeer i [x]) (γ'.state i) := by
  cases h with
  | send a q h =>
    by_cases hi : M.src a = i
    · subst hi
      simpa [MessageSet.onPeer_singleton] using h
    · simp [MessageSet.onPeer_singleton, hi, Function.update_of_ne (Ne.symm hi)]
  | recv a q w h hw =>
    by_cases hi : M.dst a = i
    · subst hi
      simpa [MessageSet.onPeer_singleton] using h
    · simp [MessageSet.onPeer_singleton, hi, Function.update_of_ne (Ne.symm hi)]

theorem chan_append_of_mTr {γ γ' : S.Config} {τ : List (Action Msg)} (h : S.lts.MTr γ τ γ')
    (i j : Fin n) (hij : i ≠ j) :
    γ.chan i j hij ++ M.sentOn i j τ = M.recvOn i j τ ++ γ'.chan i j hij := by
  induction h with
  | refl => simp
  | @stepL γ₁ x γ₂ τ γ₃ hstep _ ih =>
    have h₁ := Step.chan_append S hstep i j hij
    rw [← List.singleton_append, MessageSet.sentOn_append, MessageSet.recvOn_append,
      ← List.append_assoc, h₁, List.append_assoc, ih, List.append_assoc]

theorem machine_mTr_of_mTr {γ γ' : S.Config} {τ : List (Action Msg)} (h : S.lts.MTr γ τ γ')
    (i : Fin n) : (S.machine i).MTr (γ.state i) (M.onPeer i τ) (γ'.state i) := by
  induction h with
  | refl => exact LTS.MTr.refl
  | @stepL γ₁ x γ₂ τ γ₃ hstep _ ih =>
    rw [← List.singleton_append, MessageSet.onPeer_append]
    exact (Step.machine_mTr S hstep i).comp _ ih

theorem isFIFO_of_isTrace {τ : List (Action Msg)} (h : S.IsTrace τ) : M.IsFIFO τ := by
  obtain ⟨γ, hγ⟩ := h
  rintro τ' ⟨t, rfl⟩ i j hij
  obtain ⟨γ₁, h₁, -⟩ := LTS.MTr.split hγ
  have h₂ := S.chan_append_of_mTr h₁ i j hij
  simp only [initConfig, List.nil_append] at h₂
  exact ⟨_, h₂.symm⟩

-- The configuration reached by a FIFO sequence of actions `τ` when the peers end in the states
-- `q`: the channel from `i` to `j` holds the messages sent on it and not yet received.
private def endConfig (τ : List (Action Msg)) (q : (i : Fin n) → S.State i) : S.Config :=
  ⟨q, fun i j _ => (M.sentOn i j τ).drop (M.recvOn i j τ).length⟩

private theorem mTr_endConfig_of_isFIFO {τ : List (Action Msg)} (hτ : M.IsFIFO τ)
    (q : (i : Fin n) → S.State i)
    (hq : ∀ i, (S.machine i).MTr (S.init i) (M.onPeer i τ) (q i)) :
    S.lts.MTr S.initConfig τ (S.endConfig τ q) := by
  induction τ using List.reverseRecOn generalizing q with
  | nil =>
    have hq' : q = S.init := funext fun i => ((hq i).nil_eq).symm
    subst hq'
    have : S.endConfig [] S.init = S.initConfig := by
      ext <;> simp [endConfig, initConfig, MessageSet.sentOn, MessageSet.recvOn]
    rw [this]
    exact LTS.MTr.refl
  | append_singleton τ x ih =>
    have hτ' : M.IsFIFO τ := fun τ' h => hτ τ' (h.trans (List.prefix_append τ [x]))
    have hfull := hτ (τ ++ [x]) (List.prefix_refl _)
    have hlen : ∀ i j, i ≠ j → (M.recvOn i j τ).length ≤ (M.sentOn i j τ).length :=
      fun i j hij => (hτ' τ (List.prefix_refl _) i j hij).length_le
    -- The peers other than `p` end the shorter sequence in the same states as before.
    have hother : ∀ i, i ≠ M.peer x →
        (S.machine i).MTr (S.init i) (M.onPeer i τ) (q i) := by
      intro i hi
      have h := hq i
      rw [MessageSet.onPeer_append, MessageSet.onPeer_singleton] at h
      simpa [Ne.symm hi] using h
    cases x with
    | send a =>
      obtain ⟨s, hs, hs'⟩ : ∃ s, (S.machine (M.src a)).MTr (S.init (M.src a))
          (M.onPeer (M.src a) τ) s ∧ (S.machine (M.src a)).Tr s ⟨.send a, rfl⟩ (q (M.src a)) := by
        have h := hq (M.src a)
        rw [MessageSet.onPeer_append] at h
        obtain ⟨s, hs, hs'⟩ := LTS.MTr.split h
        exact ⟨s, hs, by simpa [MessageSet.onPeer_singleton] using hs'⟩
      have hq' : ∀ i, (S.machine i).MTr (S.init i) (M.onPeer i τ)
          (Function.update q (M.src a) s i) := by
        intro i
        by_cases hi : i = M.src a
        · subst hi
          simpa using hs
        · simpa [Function.update_of_ne hi] using hother i hi
      have h := Step.send (S := S) (S.endConfig τ (Function.update q (M.src a) s)) a
        (q (M.src a)) (by simpa [endConfig] using hs')
      have hγ : S.endConfig (τ ++ [.send a]) q = ⟨Function.update
          (S.endConfig τ (Function.update q (M.src a) s)).state (M.src a) (q (M.src a)),
          fun i j hij => if M.src a = i ∧ M.dst a = j then
            (S.endConfig τ (Function.update q (M.src a) s)).chan i j hij ++ [a]
          else (S.endConfig τ (Function.update q (M.src a) s)).chan i j hij⟩ := by
        refine System.Config.ext ?_ ?_
        · simp [endConfig]
        · funext i j hij
          by_cases hc : M.src a = i ∧ M.dst a = j
          · simp [endConfig, hc, MessageSet.sentOn_append, MessageSet.recvOn_append,
              List.drop_append_of_le_length (hlen i j hij)]
          · simp [endConfig, hc, MessageSet.sentOn_append, MessageSet.recvOn_append]
      rw [hγ]
      exact LTS.MTr.stepR _ (ih hτ' _ hq') h
    | recv a =>
      obtain ⟨s, hs, hs'⟩ : ∃ s, (S.machine (M.dst a)).MTr (S.init (M.dst a))
          (M.onPeer (M.dst a) τ) s ∧ (S.machine (M.dst a)).Tr s ⟨.recv a, rfl⟩ (q (M.dst a)) := by
        have h := hq (M.dst a)
        rw [MessageSet.onPeer_append] at h
        obtain ⟨s, hs, hs'⟩ := LTS.MTr.split h
        exact ⟨s, hs, by simpa [MessageSet.onPeer_singleton] using hs'⟩
      have hq' : ∀ i, (S.machine i).MTr (S.init i) (M.onPeer i τ)
          (Function.update q (M.dst a) s i) := by
        intro i
        by_cases hi : i = M.dst a
        · subst hi
          simpa using hs
        · simpa [Function.update_of_ne hi] using hother i hi
      -- The received message is the oldest pending one on its channel.
      obtain ⟨t, ht⟩ := hfull (M.src a) (M.dst a) (M.src_ne_dst a)
      have hsent : M.sentOn (M.src a) (M.dst a) τ = M.recvOn (M.src a) (M.dst a) τ ++ a :: t := by
        simpa [MessageSet.sentOn_append, MessageSet.recvOn_append, MessageSet.sentOn,
          MessageSet.recvOn] using ht.symm
      have h := Step.recv (S := S) (S.endConfig τ (Function.update q (M.dst a) s)) a
        (q (M.dst a)) t (by simpa [endConfig] using hs') (by simp [endConfig, hsent])
      have hγ : S.endConfig (τ ++ [.recv a]) q = ⟨Function.update
          (S.endConfig τ (Function.update q (M.dst a) s)).state (M.dst a) (q (M.dst a)),
          fun i j hij => if M.src a = i ∧ M.dst a = j then t
          else (S.endConfig τ (Function.update q (M.dst a) s)).chan i j hij⟩ := by
        refine System.Config.ext ?_ ?_
        · simp [endConfig]
        · funext i j hij
          by_cases hc : M.src a = i ∧ M.dst a = j
          · obtain ⟨rfl, rfl⟩ := hc
            simp [endConfig, MessageSet.sentOn_append, MessageSet.recvOn_append, hsent]
          · simp [endConfig, hc, MessageSet.sentOn_append, MessageSet.recvOn_append]
      rw [hγ]
      exact LTS.MTr.stepR _ (ih hτ' _ hq') h

/-- **Traces of communicating machines are the FIFO sequences with accepted projections.** For a
system $S$ of communicating machines over a message set $M$, a finite sequence $\tau$ of actions
over $M$ is a trace of $S$ (executable from the initial configuration, in which every peer is in
its initial state and every channel is empty) if and only if $\tau$ is FIFO (for every prefix
$\tau'$ of $\tau$ and all peers $i \ne j$, the sequence of the messages from $i$ that $j$ receives
in $\tau'$ is a prefix of the sequence of the messages that $i$ sends to $j$ in $\tau'$) and, for
each peer $i$, the subsequence of $\tau$ made of the actions of peer $i$ labels a path of the
machine of peer $i$ that starts at its initial state.

Source: [A. Finkel and E. Lozes, *Synchronizability of Communicating Finite State Machines is not
Decidable* (§2.3)][finkel2023synchronizability], stated there for finitely many messages, at least
one peer and a finite automaton for each peer. -/
theorem isTrace_iff (τ : List (Action Msg)) :
    S.IsTrace τ ↔ M.IsFIFO τ ∧ ∀ i, M.onPeer i τ ∈ (S.machine i).traces (S.init i) := by
  constructor
  · intro h
    refine ⟨S.isFIFO_of_isTrace h, fun i => ?_⟩
    obtain ⟨γ, hγ⟩ := h
    exact ⟨_, S.machine_mTr_of_mTr hγ i⟩
  · rintro ⟨hfifo, hpeer⟩
    choose q hq using hpeer
    exact ⟨_, S.mTr_endConfig_of_isFIFO hfifo q hq⟩

/-! ### The traces of a system -/

theorem isTrace_of_mem_boundedTraces {k : ℕ} {τ : List (Action Msg)}
    (h : τ ∈ S.boundedTraces k) : S.IsTrace τ := by
  cases k with
  | zero => exact h.1
  | succ k => exact h.1

-- `Tr(S)` is the set of all traces of `S`: a trace `τ` is `(τ.length + 1)`-bounded FIFO.
theorem mem_traces_iff {τ : List (Action Msg)} : τ ∈ S.traces ↔ S.IsTrace τ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
    exact S.isTrace_of_mem_boundedTraces hk
  · refine Set.mem_iUnion.2 ⟨τ.length + 1, h, fun τ' hτ' i j hij => ?_⟩
    obtain ⟨w, hw⟩ := S.isFIFO_of_isTrace h τ' hτ' i j hij
    refine ⟨w, hw.symm, ?_⟩
    have h₁ : w.length ≤ (M.sentOn i j τ').length := by
      rw [← hw, List.length_append]
      omega
    have h₂ : (M.sentOn i j τ').length ≤ τ'.length := List.length_filterMap_le _ _
    have h₃ := hτ'.length_le
    omega

theorem observations_mono {T₁ T₂ : Set (List (Action Msg))} (h : T₁ ⊆ T₂) :
    S.observations T₁ ⊆ S.observations T₂ := by
  rintro o (⟨w, ⟨τ, hτ, rfl⟩, rfl⟩ | ⟨τ, hτ, γ, hγ, hst, rfl⟩)
  · exact Or.inl ⟨_, ⟨τ, h hτ, rfl⟩, rfl⟩
  · exact Or.inr ⟨τ, h hτ, γ, hγ, hst, rfl⟩

theorem boundedTraces_subset_traces (k : ℕ) : S.boundedTraces k ⊆ S.traces :=
  fun _ hτ => Set.mem_iUnion.2 ⟨k, hτ⟩

variable {S} in
theorem Synchronizable.languageSynchronizable (h : S.Synchronizable) :
    S.LanguageSynchronizable := by
  have key : ∀ T : Set (List (Action Msg)), ∀ w : List Msg,
      Sum.inl w ∈ S.observations T ↔ w ∈ sends '' T := by
    intro T w
    constructor
    · rintro (⟨w', hw', h'⟩ | ⟨τ, -, γ, -, -, h'⟩)
      · exact Sum.inl_injective h' ▸ hw'
      · exact absurd h' Sum.inl_ne_inr
    · exact fun hw => Or.inl ⟨w, hw, rfl⟩
  ext w
  rw [← key, ← key, h]

end System

end Cslib.Distributed.CommunicatingMachines
