/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Part

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Logic.DeterministicThreeCounterMachineWanted

/-- **Registers of a $3$-counter machine.** The three registers $\mathsf{a}$, $\mathsf{b}$ and
$\mathsf{c}$, each holding a natural number. -/
private inductive Register where
  | a : Register
  | b : Register
  | c : Register
deriving DecidableEq

/-- **Instructions of a $3$-counter machine.** $\mathrm{inc}(p, r, q)$: from state $p$, add $1$
to register $r$ and go to state $q$. $\mathrm{jzdec}(p, r, q_0, q_1)$: from state $p$, go to
state $q_0$ if register $r$ is $0$, and otherwise subtract $1$ from $r$ and go to state $q_1$. -/
private inductive Instr (Q : Type*) where
  | inc (p : Q) (r : Register) (q : Q) : Instr Q
  | jzdec (p : Q) (r : Register) (q₀ q₁ : Q) : Instr Q
deriving DecidableEq

/-- **Source state of an instruction.** The first state parameter $p$ of $\mathrm{inc}(p, r, q)$
or $\mathrm{jzdec}(p, r, q_0, q_1)$. -/
private def Instr.src {Q : Type*} : Instr Q → Q
  | .inc p _ _ => p
  | .jzdec p _ _ _ => p

/-- **$3$-counter machines.** A $3$-counter machine over a finite set $Q$ of states is a start
state $q_S \in Q$ together with a finite set of instructions. -/
private structure Machine (Q : Type*) [Finite Q] [DecidableEq Q] where
  -- The start state $q_S$.
  start : Q
  -- The finite set of instructions.
  instrs : Finset (Instr Q)

/-- **Deterministic $3$-counter machines.** A machine is deterministic when each $p \in Q$ is
the source of at most one instruction, and exactly one state has no instruction sourced at
it. -/
private def IsDeterministic {Q : Type*} [Finite Q] [DecidableEq Q] (M : Machine Q) : Prop :=
  (∀ (p : Q) (i₁ i₂ : Instr Q), i₁ ∈ M.instrs → i₂ ∈ M.instrs →
    i₁.src = p → i₂.src = p → i₁ = i₂) ∧
  ∃! qF : Q, ∀ i ∈ M.instrs, i.src ≠ qF

/-- **Configurations.** A configuration $\langle q, a, b, c \rangle$ has a state $q \in Q$ and
values $a, b, c \in \mathbb{N}$ of the registers $\mathsf{a}$, $\mathsf{b}$ and $\mathsf{c}$. -/
private structure Config (Q : Type*) where
  -- The current state.
  state : Q
  -- The value of register $\mathsf{a}$.
  a : ℕ
  -- The value of register $\mathsf{b}$.
  b : ℕ
  -- The value of register $\mathsf{c}$.
  c : ℕ

/-- **Applying an instruction.** $\mathrm{inc}(p, r, q)$ adds $1$ to $r$ and moves to $q$;
$\mathrm{jzdec}(p, r, q_0, q_1)$ moves to $q_0$ when $r$ is $0$, and otherwise subtracts $1$
from $r$ and moves to $q_1$. -/
private def applyInstr {Q : Type*} : Instr Q → Config Q → Config Q
  | .inc _ .a q, κ => { κ with a := κ.a + 1, state := q }
  | .inc _ .b q, κ => { κ with b := κ.b + 1, state := q }
  | .inc _ .c q, κ => { κ with c := κ.c + 1, state := q }
  | .jzdec _ .a q₀ q₁, κ =>
      if κ.a = 0 then { κ with state := q₀ } else { κ with a := κ.a - 1, state := q₁ }
  | .jzdec _ .b q₀ q₁, κ =>
      if κ.b = 0 then { κ with state := q₀ } else { κ with b := κ.b - 1, state := q₁ }
  | .jzdec _ .c q₀ q₁, κ =>
      if κ.c = 0 then { κ with state := q₀ } else { κ with c := κ.c - 1, state := q₁ }

/-- **Starting configuration.** The configuration $\langle q_S, x, 0, 0 \rangle$ on input
$x \in \mathbb{N}$. -/
private def startCfg {Q : Type*} [Finite Q] [DecidableEq Q] (M : Machine Q) (x : ℕ) : Config Q :=
  ⟨M.start, x, 0, 0⟩

/-- **Candidate semantics data for a $3$-counter machine.** A bundle of a state $q \in Q$, a
partial step map on configurations, a partial run map assigning to each configuration and
$n \in \mathbb{N}$ a configuration, a predicate on configurations and $k \in \mathbb{N}$, a
predicate on inputs $x \in \mathbb{N}$, and a partial function
$f : \mathbb{N} \rightharpoonup \mathbb{N}$. This bundle imposes no correctness conditions;
they are imposed by the subtype returned by the deterministic $3$-counter machine
definition. -/
private structure Semantics (Q : Type*) [Finite Q] [DecidableEq Q] (M : Machine Q) where
  -- Candidate final state.
  final : Q
  -- Candidate successor map on configurations.
  step : Config Q → Option (Config Q)
  -- Candidate run map.
  run : Config Q → ℕ → Option (Config Q)
  -- Candidate step-count predicate.
  canPerform : Config Q → ℕ → Prop
  -- Candidate halting predicate.
  halts : ℕ → Prop
  -- Candidate computed partial function.
  eval : ℕ → Part ℕ

/-- **Deterministic $3$-counter machines.** A $3$-counter machine $\mathcal{M}$ has three
registers $\mathsf{a}$, $\mathsf{b}$ and $\mathsf{c}$ holding natural numbers, a finite set $Q$
of states, a start state $q_S \in Q$, and finitely many instructions of the forms
$\mathrm{inc}(p, r, q)$ and $\mathrm{jzdec}(p, r, q_0, q_1)$. It is deterministic when each
state is the source of at most one instruction and exactly one state, the final state $q_F$,
is the source of none. The specification has a witness only when $\mathcal M$ is deterministic. The
successor of a configuration in a state $p \ne q_F$ runs the instruction whose source is $p$:
$\mathrm{inc}(p, r, q)$ adds $1$ to $r$ and enters $q$; $\mathrm{jzdec}(p, r, q_0, q_1)$ enters
$q_0$ unchanged when $r$ is $0$, and otherwise subtracts $1$ from $r$ and enters $q_1$.
A configuration $\langle q, a, b, c \rangle$ whose state differs from
$q_F$ has one successor, and the run from a configuration iterates successors until $q_F$;
the machine can perform $k$ steps when the run has configurations
$\kappa_0, \ldots, \kappa_k$. It halts on $x$ when the run from
$\langle q_S, x, 0, 0 \rangle$ reaches $q_F$, runs forever otherwise, and computes the partial
function $f : \mathbb{N} \rightharpoonup \mathbb{N}$, with $f(x)$ defined if and only if the
machine halts on $x$, and then equal to the value of $\mathsf{a}$ in the halting configuration.

Source: S. L. Kuznetsov, "Commutative action logic", Journal of Logic and Computation
33(6):1437–1462, 2023, Section 3.1, pp. 8–9, https://doi.org/10.1093/logcom/exac008, read as
arXiv:2102.11639v1, https://arxiv.org/abs/2102.11639v1. The successor, run and step-count
notions are this formalization's explication of Section 3.1. -/
public def_wanted deterministicThreeCounterMachine (Q : Type*) [Finite Q] [DecidableEq Q]
    (M : Machine Q) (hM : IsDeterministic M) :
    { S : Semantics Q M //
      (∀ i ∈ M.instrs, i.src ≠ S.final) ∧
      (∀ q : Q, (∀ i ∈ M.instrs, i.src ≠ q) → q = S.final) ∧
      (∀ κ : Config Q, κ.state = S.final → S.step κ = none) ∧
      (∀ κ : Config Q, ∀ i : Instr Q, i ∈ M.instrs → i.src = κ.state →
        S.step κ = some (applyInstr i κ)) ∧
      (∀ κ : Config Q, S.run κ 0 = some κ) ∧
      (∀ κ : Config Q, ∀ n : ℕ, S.run κ (n + 1) = (S.run κ n).bind S.step) ∧
      (∀ κ : Config Q, ∀ k : ℕ, S.canPerform κ k ↔ ∃ κ', S.run κ k = some κ') ∧
      (∀ x : ℕ, S.halts x ↔
        ∃ k κ, S.run (startCfg M x) k = some κ ∧ κ.state = S.final) ∧
      (∀ x y : ℕ, y ∈ S.eval x ↔
        ∃ k κ, S.run (startCfg M x) k = some κ ∧ κ.state = S.final ∧ κ.a = y) }

end WantedExt.Logic.DeterministicThreeCounterMachineWanted
