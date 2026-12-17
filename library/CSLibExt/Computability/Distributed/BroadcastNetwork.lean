/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Logic.Relation

/-!
# Broadcast protocols and their networks

A broadcast protocol is a machine whose transitions broadcast or receive messages. Its network on
`n` processes runs `n` copies of it. In one step a process takes a broadcast transition, every other
process that can receive the message takes a reception transition on it, and the remaining
processes keep their states.

## Main definitions

- `Cslib.Distributed.BroadcastNetwork.Op`: the broadcast `!!a` and the reception `?a` of a
  message `a`.
- `Cslib.Distributed.BroadcastNetwork.Protocol`: a protocol, given by an initial state and
  transitions labelled by operations.
- `Protocol.receivable`: the messages a state can receive.
- `Protocol.IsWaitOnly`: no state has both an outgoing broadcast and an outgoing reception.
- `Protocol.IsInitial`: the configurations with every process in the initial state.
- `Protocol.lts`: the network on `n` processes, as a labelled transition system on the
  configurations `Fin n → Q`, with a process and a broadcast transition as each label.
- `Protocol.Step`, `Protocol.Reaches`: a step of the network, and finitely many steps.
- `Protocol.IsExecution`, `Protocol.IsInfiniteExecution`: finite and infinite executions.

## Implementation notes

Processes are numbered from `0` to `n - 1`. The definitions allow any sets of states and messages,
not necessarily finite, and any number of processes, `0` included, while the source takes finitely
many states and messages and at least one process. With no process, the empty configuration is
initial and the network has no transitions.

## References

- [L. Guillou, A. Sangnier and N. Sznajder, *Wait-Only Broadcast Protocols Are Easier to Verify*
  (Section 2, pp. 53:3–53:4)][guillou2025waitonly]
-/

@[expose] public section

namespace Cslib.Distributed.BroadcastNetwork

/-- **Operations of broadcast protocols.** For a set $M$ of messages, an operation is either a
broadcast $!!a$ or a reception $?a$ of a message $a \in M$; the operations form the set
$\mathrm{Op}_M$.

Source: introduced here for any set of messages, not necessarily finite, after the operations of
[L. Guillou, A. Sangnier and N. Sznajder, *Wait-Only Broadcast Protocols Are Easier to Verify*
(Section 2, p. 53:3)][guillou2025waitonly], which are defined there for a finite set $\Sigma$ of
messages, as the set $\mathrm{Op}_\Sigma$. -/
inductive Op (M : Type*) where
  /-- The broadcast $!!a$ of the message $a$. -/
  | broadcast (a : M)
  /-- The reception $?a$ of the message $a$. -/
  | receive (a : M)

/-- **Broadcast protocol.** A broadcast protocol with states in a set $Q$ and messages in a set $M$
is a pair of an initial state $q_{in} \in Q$ and a set $T \subseteq Q \times \mathrm{Op}_M \times Q$
of transitions, where $\mathrm{Op}_M$ is the set of broadcasts $!!a$ and receptions $?a$ of messages
$a \in M$, so that each transition is labelled by a broadcast or a reception of a message.

Source: introduced here for any sets of states and messages, not necessarily finite, after the
protocols $(Q, \Sigma, q_{in}, T)$ of [L. Guillou, A. Sangnier and N. Sznajder, *Wait-Only
Broadcast Protocols Are Easier to Verify* (Definition 2.1, p. 53:3)][guillou2025waitonly], which are
defined there with finite sets $Q$ of states and $\Sigma$ of messages. -/
structure Protocol (Q M : Type*) where
  /-- The initial state $q_{in}$. -/
  init : Q
  /-- The set $T$ of transitions $(q, \alpha, q')$. -/
  trans : Set (Q × Op M × Q)

namespace Protocol

variable {Q M : Type*} (P : Protocol Q M)

/-- **Messages receivable in a state.** For a broadcast protocol with transitions $T$ and a state
$q$, the set $R(q)$ of messages receivable in $q$ consists of the messages $a$ such that $T$ has a
reception $(q, ?a, q')$ of $a$ for some state $q'$.

Source: introduced here for protocols with any sets of states and messages, after the receivable
messages $R(q)$ of [L. Guillou, A. Sangnier and N. Sznajder, *Wait-Only Broadcast Protocols Are
Easier to Verify* (Section 2, p. 53:3)][guillou2025waitonly], which are defined there for protocols
with finite sets of states and messages. -/
def receivable (q : Q) : Set M :=
  {a | ∃ q', (q, Op.receive a, q') ∈ P.trans}

/-- **Wait-Only protocols.** A broadcast protocol with transitions $T$ is Wait-Only if every state
$q$ has no outgoing reception, that is, no reception $(q, ?a, q') \in T$ of a message $a$, or no
outgoing broadcast, that is, no broadcast $(q, !!a, q') \in T$ of a message $a$.

Source: introduced here for protocols with any sets of states and messages, after the Wait-Only
protocols of [L. Guillou, A. Sangnier and N. Sznajder, *Wait-Only Broadcast Protocols Are Easier to
Verify* (Section 2, p. 53:3)][guillou2025waitonly], which are defined there with finite sets of
states and messages. -/
def IsWaitOnly : Prop :=
  ∀ q, (∀ a q', (q, Op.receive a, q') ∉ P.trans) ∨ (∀ a q', (q, Op.broadcast a, q') ∉ P.trans)

/-- **Initial configurations of a broadcast network.** For a broadcast protocol with states in $Q$
and initial state $q_{in}$, and any number $n$ of processes, $0$ included, a configuration $C$ of
$n$ processes, which gives the state $C(e) \in Q$ of each process $e$, is initial if every process
is in the initial state $q_{in}$.

Source: introduced here for protocols with any sets of states and messages and for any number of
processes, after the initial configurations of [L. Guillou, A. Sangnier and N. Sznajder,
*Wait-Only Broadcast Protocols Are Easier to Verify* (Section 2, p. 53:3)][guillou2025waitonly],
which are defined there for protocols with finite sets of states and messages and for $n \ge 1$
processes. -/
def IsInitial {n : ℕ} (C : Fin n → Q) : Prop :=
  ∀ e, C e = P.init

/-- **The broadcast network of a protocol.** For a broadcast protocol with states in $Q$, initial
state $q_{in}$ and transitions $T$, and any number $n$ of processes, $0$ included, the network on
$n$ processes is the labelled transition system on the configurations $C$, which give the state
$C(e) \in Q$ of each process $e$. It has a transition from $C$ to $C'$ labelled by a process $e$
and a transition $t \in T$ exactly when $t = (q, !!a, q')$ is a broadcast of a message $a$,
$C(e) = q$, $C'(e) = q'$, and every other process $e'$ either takes a reception,
$(C(e'), ?a, C'(e')) \in T$, or has no reception of $a$, that is, no $(C(e'), ?a, q'') \in T$ for
any state $q''$, and keeps its state, $C'(e') = C(e')$.

Source: introduced here for protocols with any sets of states and messages and for any number of
processes, after the broadcast networks of [L. Guillou, A. Sangnier and N. Sznajder, *Wait-Only
Broadcast Protocols Are Easier to Verify* (Section 2, p. 53:3)][guillou2025waitonly], which writes
such a transition as $C \xrightarrow{e, t} C'$ and defines it for protocols with finite sets of
states and messages and for $n \ge 1$ processes. -/
def lts (n : ℕ) : LTS (Fin n → Q) (Fin n × (Q × Op M × Q)) where
  Tr C l C' :=
    l.2 ∈ P.trans ∧ ∃ a, l.2.2.1 = Op.broadcast a ∧ C l.1 = l.2.1 ∧ C' l.1 = l.2.2.2 ∧
      ∀ e', e' ≠ l.1 →
        (C e', Op.receive a, C' e') ∈ P.trans ∨ (a ∉ P.receivable (C e') ∧ C' e' = C e')

/-- **Steps of a broadcast network.** For a broadcast protocol and any number $n$ of processes, $0$
included, a configuration $C$ of $n$ processes steps to $C'$, written $C \to C'$, if some process
$e$ and some transition $t$ of the protocol label a transition from $C$ to $C'$ in the broadcast
network of the protocol on $n$ processes.

Source: introduced here for protocols with any sets of states and messages and for any number of
processes, after the steps of [L. Guillou, A. Sangnier and N. Sznajder, *Wait-Only Broadcast
Protocols Are Easier to Verify* (Section 2, p. 53:3)][guillou2025waitonly], which are defined there
for protocols with finite sets of states and messages and for $n \ge 1$ processes. -/
def Step {n : ℕ} (C C' : Fin n → Q) : Prop :=
  (P.lts n).UnlabelledTr C C'

/-- **Reachability in a broadcast network.** For a broadcast protocol and any number $n$ of
processes, $0$ included, a configuration $C$ of $n$ processes reaches $C'$, written
$C \to^\ast C'$, if $C'$ follows from $C$ by finitely many steps $C \to C'$ of the broadcast
network on $n$ processes, possibly none: the relation is the reflexive transitive closure of the
step relation.

Source: introduced here for protocols with any sets of states and messages and for any number of
processes, after the reachability relation of [L. Guillou, A. Sangnier and N. Sznajder, *Wait-Only
Broadcast Protocols Are Easier to Verify* (Section 2, p. 53:3)][guillou2025waitonly], which is
defined there for protocols with finite sets of states and messages and for $n \ge 1$
processes. -/
def Reaches {n : ℕ} : (Fin n → Q) → (Fin n → Q) → Prop :=
  Relation.ReflTransGen P.Step

/-- **Finite executions of a broadcast network.** For a broadcast protocol and any number $n$ of
processes, $0$ included, a finite execution is a sequence $C_0 C_1 \cdots C_\ell$ of configurations
of $n$ processes such that $C_0$ is initial, with every process in the initial state of the
protocol, and each configuration steps to the next in the broadcast network on $n$ processes,
$C_{i-1} \to C_i$, for every $i$ with $0 < i \le \ell$.

Source: introduced here for protocols with any sets of states and messages and for any number of
processes, after the finite executions of [L. Guillou, A. Sangnier and N. Sznajder, *Wait-Only
Broadcast Protocols Are Easier to Verify* (Section 2, pp. 53:3–53:4)][guillou2025waitonly], which
are defined there for protocols with finite sets of states and messages and for $n \ge 1$
processes. -/
def IsExecution {n ℓ : ℕ} (ρ : Fin (ℓ + 1) → Fin n → Q) : Prop :=
  P.IsInitial (ρ 0) ∧ ∀ i : Fin ℓ, P.Step (ρ i.castSucc) (ρ i.succ)

/-- **Infinite executions of a broadcast network.** For a broadcast protocol and any number $n$ of
processes, $0$ included, an infinite execution is a sequence $C_0 C_1 \cdots$ of configurations of
$n$ processes such that $C_0$ is initial, with every process in the initial state of the protocol,
and each configuration steps to the next in the broadcast network on $n$ processes,
$C_{i-1} \to C_i$, for every $i > 0$.

Source: introduced here for protocols with any sets of states and messages and for any number of
processes, after the infinite executions of [L. Guillou, A. Sangnier and N. Sznajder, *Wait-Only
Broadcast Protocols Are Easier to Verify* (Section 2, pp. 53:3–53:4)][guillou2025waitonly], which
are defined there for protocols with finite sets of states and messages and for $n \ge 1$
processes. -/
def IsInfiniteExecution {n : ℕ} (ρ : ℕ → Fin n → Q) : Prop :=
  P.IsInitial (ρ 0) ∧ ∀ i, P.Step (ρ i) (ρ (i + 1))

end Protocol

end Cslib.Distributed.BroadcastNetwork
