/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Logic.Function.Basic

/-!
# Lossy channel systems

Finite control and alphabets with unbounded FIFO channel contents, spontaneous message losses,
and infinite computations that repeat deadlocked states.
-/

@[expose] public section

namespace Cslib.Distributed.LossyChannelSystems

/-- A transition operation over actions `A`, channels `C` and messages `M`: `send c m` sends the
message `m` on channel `c`, `receive c m` receives `m` from channel `c`, and `action a` performs
the visible action `a` when `a = some a'` or the internal action `τ` when `a = none`. -/
inductive Operation (A C M : Type*) where
  | send (channel : C) (message : M)
  | receive (channel : C) (message : M)
  | action (label : Option A)
deriving DecidableEq

/-- A control state and an arbitrary finite message word for every channel. -/
def GlobalState (S C M : Type*) := S × (C → List M)

/-- Operational semantics of a lossy channel system with initial control state `s₀` and
transition table `δ`. The initial global state is `s₀` with every channel empty. A step either
sends `m` on `c` along a send transition of `δ`, appending `m` at the tail of channel `c`;
receives `m` from `c` along a receive transition of `δ`, removing `m` from the head of channel
`c`; loses one message anywhere in one channel without changing the control state; or performs
an action transition of `δ` without changing the channels. A computation is an infinite
sequence of global states that starts at the initial state and at each step either takes a
step or, at a state with no step, repeats it. The outer label `none` denotes send, receive or
loss; `some none` denotes `τ`, and `some (some a)` denotes the visible action `a`. -/
structure Semantics {S A C M : Type*} [DecidableEq C]
    (s₀ : S) (δ : Finset (S × Operation A C M × S)) where
  initial : GlobalState S C M
  initial_eq : initial = (s₀, fun _ => [])
  lts : LTS (GlobalState S C M) (Option (Option A))
  step_iff : ∀ (p q : GlobalState S C M) (label : Option (Option A)),
    lts.Tr p label q ↔
      (∃ (c : C) (m : M),
        (p.1, Operation.send c m, q.1) ∈ δ ∧ label = none ∧
        q.2 = Function.update p.2 c (p.2 c ++ [m])) ∨
      (∃ (c : C) (m : M) (w : C → List M),
        (p.1, Operation.receive c m, q.1) ∈ δ ∧ label = none ∧
        p.2 = Function.update w c (m :: w c) ∧ q.2 = w) ∨
      (∃ (c : C) (m : M) (x y : List M),
        label = none ∧ q.1 = p.1 ∧ p.2 c = x ++ m :: y ∧
        q.2 = Function.update p.2 c (x ++ y)) ∨
      (∃ a : Option A,
        (p.1, Operation.action a, q.1) ∈ δ ∧ label = some a ∧ q.2 = p.2)
  IsComputation : (ℕ → GlobalState S C M) → Prop
  computation_iff : ∀ γ : ℕ → GlobalState S C M,
    IsComputation γ ↔ γ 0 = initial ∧ ∀ n : ℕ,
      lts.UnlabelledTr (γ n) (γ (n + 1)) ∨
        (lts.IsTerminal (γ n) ∧ γ (n + 1) = γ n)

/-- **Lossy channel systems.** A *lossy channel system* is a tuple
$L = \langle S, s_0, A, C, M, \delta \rangle$ where $S$ is a finite set of control states with
initial state $s_0$, $A$ a finite set of actions, $C$ a finite set of channels, $M$ a finite set of
messages, and $\delta$ a finite set of transitions $\langle s_1, \mathit{op}, s_2 \rangle$ whose
label $\mathit{op}$ is a send $c!m$, a receive $c?m$ (with $c \in C$, $m \in M$), or an action
$a \in A \cup \{\tau\}$. Equality of channels is decidable. The system carries its semantics:
the initial global state, the labelled steps and the computations, each given exactly by the
clauses below.

**Semantics.** A global state is $\langle s, w \rangle$ with $s \in S$ and $w : C \to M^*$ giving
the contents of each channel; the initial global state is $\langle s_0, \varepsilon \rangle$ with
all channels empty. The steps are:

1. for $\langle s_1, c!m, s_2 \rangle \in \delta$:
   $\langle s_1, w \rangle \to \langle s_2, w[c := w(c) \cdot m] \rangle$ (append $m$ to $c$);
2. for $\langle s_1, c?m, s_2 \rangle \in \delta$:
   $\langle s_1, w[c := m \cdot w(c)] \rangle \to \langle s_2, w \rangle$ (remove $m$ from the head
   of $c$);
3. if $w(c) = x \cdot m \cdot y$ then
   $\langle s, w \rangle \to \langle s, w[c := x \cdot y] \rangle$ (lose a message anywhere in a
   channel);
4. for $\langle s_1, a, s_2 \rangle \in \delta$:
   $\langle s_1, w \rangle \xrightarrow{a} \langle s_2, w \rangle$.

Steps of the first three kinds carry no label; a step of the fourth kind carries the label $a$,
which is $\tau$ or a visible action.

A *computation* is an infinite sequence $\gamma_0 \gamma_1 \cdots$ of global states with
$\gamma_0$ initial such that each $\gamma_{i+1}$ is a successor of $\gamma_i$ by a step of any
kind, or $\gamma_i$ has no successor and $\gamma_{i+1} = \gamma_i$ (a deadlocked state is repeated
forever).

Source: [P. A. Abdulla and B. Jonsson, *Undecidable verification problems for programs with
unreliable channels*, ICALP 1994, LNCS 820, pp. 316–327 (Definition 2.1; the semantics and
computations of Section 2)][abdulla1994undecidable], read in the authors' archived copy at
<https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94.ps>: Definition 2.1, the
semantics and computations of Section 2, and Theorem 3.1 of that copy; journal version
[P. A. Abdulla and B. Jonsson, *Undecidable verification problems for programs with unreliable
channels*, Information and Computation 130(1) (1996), pp. 71–90][abdulla1996undecidable]
(not read; unverified). The decidable equality of channels is this definition's convention. -/
structure LossyChannelSystem (S A C M : Type*) [Finite S] [Finite A] [Finite C] [Finite M]
    [DecidableEq C] where
  initial : S
  transitions : Finset (S × Operation A C M × S)
  semantics : Semantics initial transitions

/-- **The lossy channel system with a given transition table.** For finite types `S`, `A`, `C`
and `M` of control states, visible actions, channels and messages, with decidable equality of
channels, an initial control state `s₀` and a finite set `δ` of transitions, this is the lossy
channel system with initial control state `s₀` and transitions `δ`. Its initial global state,
steps and computations are defined by the right-hand sides of the clauses of `Semantics`. -/
def LossyChannelSystem.ofTransitions {S A C M : Type*} [Finite S] [Finite A] [Finite C]
    [Finite M] [DecidableEq C] (s₀ : S) (δ : Finset (S × Operation A C M × S)) :
    LossyChannelSystem S A C M :=
  let lts : LTS (GlobalState S C M) (Option (Option A)) :=
    ⟨fun p label q =>
      (∃ (c : C) (m : M),
        (p.1, Operation.send c m, q.1) ∈ δ ∧ label = none ∧
        q.2 = Function.update p.2 c (p.2 c ++ [m])) ∨
      (∃ (c : C) (m : M) (w : C → List M),
        (p.1, Operation.receive c m, q.1) ∈ δ ∧ label = none ∧
        p.2 = Function.update w c (m :: w c) ∧ q.2 = w) ∨
      (∃ (c : C) (m : M) (x y : List M),
        label = none ∧ q.1 = p.1 ∧ p.2 c = x ++ m :: y ∧
        q.2 = Function.update p.2 c (x ++ y)) ∨
      (∃ a : Option A,
        (p.1, Operation.action a, q.1) ∈ δ ∧ label = some a ∧ q.2 = p.2)⟩
  { initial := s₀
    transitions := δ
    semantics :=
      { initial := (s₀, fun _ => [])
        initial_eq := rfl
        lts := lts
        step_iff := fun _ _ _ => Iff.rfl
        IsComputation := fun γ => γ 0 = (s₀, fun _ => []) ∧ ∀ n : ℕ,
          lts.UnlabelledTr (γ n) (γ (n + 1)) ∨ (lts.IsTerminal (γ n) ∧ γ (n + 1) = γ n)
        computation_iff := fun _ => Iff.rfl } }

end Cslib.Distributed.LossyChannelSystems
