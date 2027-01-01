/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.GR1
public import CSLibExt.Computability.Games.OmegaRealizability
public import CSLibExt.Logics.LTL.ReactiveDesign
public import Mathlib.Order.Hom.Set

/-!
# The GR(1) game for advisory synthesis

GR(1) specifications over disjoint finite families of Boolean input and output variables, their
realizability by finite-state Mealy machines, and the associated game, in the convention of
W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop Control
Systems*, TACAS 2014, §§4.1–4.3.

The input variables are indexed by a finite type `X` and the output variables by a finite type
`Y`. The variables of the specification are those of the disjoint union `X ⊕ Y`, so the two
families are disjoint by construction. An input is the set of input variables that are true, an
element of `Set X`, and an output is an element of `Set Y`; a valuation of all variables is a
pair in `Set X × Set Y`.

## Main definitions

* `GR1Spec`: the data of a GR(1) specification, and `GR1Spec.formula` its LTL implication
  `ψ^env → ψ^sys`, built with `Cslib.LTL.reactiveDesignSpecification`.
* `GR1Spec.Realizable`: realizability of the specification by a finite-state Mealy machine, that
  is `Cslib.Games.OmegaFiniteStateRealizable` of the set of words satisfying the formula.
* `GR1Spec.IsInitial`, `GR1Spec.game`, `GR1Spec.Step`, `GR1Spec.IsFinitePlay`,
  `GR1Spec.IsInfinitePlay` and `GR1Spec.SystemWins`: the associated game on valuations of
  `X ⊕ Y`, its maximal plays from initial states, and the plays won by the system.

In this convention a finite maximal play is won by the environment
(`GR1Spec.not_systemWins_of_isFinitePlay`). This differs from
`Cslib.Games.GameStructure.Strategy.WinsFrom`, where a finite play ending at a state with no
allowed input is won by the system.
-/

@[expose] public section

namespace Cslib.ControlTheory.HumanInTheLoop

open Cslib.LTL Cslib.Games

universe u

/-- **Variables true at a valuation.** For an input $x \subseteq X$ and an output
$y \subseteq Y$, the set of variables of the disjoint union $X \sqcup Y$ that are true at the
valuation $(x, y)$: an input variable is true when it lies in $x$, and an output variable when it
lies in $y$. This is the inverse of Mathlib's order isomorphism `Set.sumEquiv`, the set
$\mathrm{inl}(x) \cup \mathrm{inr}(y)$. -/
abbrev trueVars {X Y : Type*} (s : Set X × Set Y) : Set (X ⊕ Y) :=
  Set.sumEquiv.symm s

/-- **GR(1) specification.** Let $X$ and $Y$ be disjoint finite sets of Boolean input and output
variables. A GR(1) specification is an implication $\psi^{\rm env} \to \psi^{\rm sys}$, where
each side is the conjunction of an initial Boolean condition on $X \cup Y$, transition clauses
$\mathbf G B$ and fairness clauses $\mathbf G \mathbf F C$. Each fairness test $C$ is a Boolean
expression in the current values of the variables of $X \cup Y$. Each transition test $B$ is a
Boolean expression in the current values of the variables of $X \cup Y$ and in next values: on
the environment side next values of input variables only, and on the system side next values of
input and output variables.

Here the variables are those of $X \sqcup Y$, the inputs are the left summand, and a Boolean
expression is a propositional formula. An atom `Sum.inl v` of a transition test is the current
value of `v` and an atom `Sum.inr v` its next value; on the environment side `v` ranges over the
input variables. The finite lists of clauses may be empty. The formula itself is
`GR1Spec.formula`.

Source: W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop
Control Systems*, TACAS 2014, §4.1. -/
structure GR1Spec (X Y : Type u) [Finite X] [Finite Y] where
  /-- The initial condition $\theta^{\rm env}$ of the environment on $X \cup Y$. -/
  envInitial : PropFormula (X ⊕ Y)
  /-- The transition tests of the environment, on current values and next input values. -/
  envSteps : List (PropFormula ((X ⊕ Y) ⊕ Set.range (Sum.inl : X → X ⊕ Y)))
  /-- The fairness tests of the environment, on current values. -/
  envFairness : List (PropFormula (X ⊕ Y))
  /-- The initial condition $\theta^{\rm sys}$ of the system on $X \cup Y$. -/
  sysInitial : PropFormula (X ⊕ Y)
  /-- The transition tests of the system, on current values and next values of all variables. -/
  sysSteps : List (PropFormula ((X ⊕ Y) ⊕ (X ⊕ Y)))
  /-- The fairness tests of the system, on current values. -/
  sysFairness : List (PropFormula (X ⊕ Y))

namespace GR1Spec

variable {X Y : Type u} [Finite X] [Finite Y] (φ : GR1Spec X Y)

/-- **The LTL formula of a GR(1) specification.** For a GR(1) specification over disjoint finite
sets $X$ and $Y$ of input and output variables, the LTL formula over the variables of
$X \sqcup Y$

$$\Bigl(\theta^{\rm env} \wedge \bigwedge_i \mathbf G B^{\rm env}_i \wedge
\bigwedge_k \mathbf G \mathbf F C^{\rm env}_k\Bigr) \to
\Bigl(\theta^{\rm sys} \wedge \bigwedge_j \mathbf G B^{\rm sys}_j \wedge
\bigwedge_l \mathbf G \mathbf F C^{\rm sys}_l\Bigr),$$

where in a transition test $B$ the next value of a variable $v$ is the formula
$\mathbf X\, v$. An empty conjunction is truth.

Source: W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop
Control Systems*, TACAS 2014, §4.1. -/
def formula : Formula (X ⊕ Y) :=
  reactiveDesignSpecification (Set.range Sum.inl) φ.envInitial φ.envSteps φ.envFairness
    φ.sysInitial φ.sysSteps φ.sysFairness

/-- **Realizability of a GR(1) specification.** Let $X$ and $Y$ be disjoint finite sets of input
and output variables. A GR(1) specification is realizable if some finite-state Mealy transducer,
reading inputs in $2^X$ and writing outputs in $2^Y$, satisfies the implication
$\psi^{\rm env} \to \psi^{\rm sys}$ on every input word, using the current input for the current
output: for every input word $x_0 x_1 \cdots$, with $y_0 y_1 \cdots$ the outputs of the
transducer, where $y_n$ is the output of the transition on $x_n$ from the state reached after
$x_0 \cdots x_{n-1}$, the ω-word of valuations $(x_0, y_0)(x_1, y_1) \cdots$ satisfies the LTL
formula of the specification, a variable being true at $(x_n, y_n)$ when it lies in $x_n$ or
in $y_n$.

Source: W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop
Control Systems*, TACAS 2014, §4.1. -/
def Realizable : Prop :=
  OmegaFiniteStateRealizable (Word.language (fun s v => v ∈ trueVars s) φ.formula)

/-- **Initial state of the GR(1) game.** For a GR(1) specification over disjoint finite sets
$X$ and $Y$ of input and output variables, a valuation $(x, y) \in 2^X \times 2^Y$ is an initial
state of its game when it satisfies both the initial condition of the environment and that of
the system.

Source: W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop
Control Systems*, TACAS 2014, §4.2. -/
def IsInitial (s : Set X × Set Y) : Prop :=
  φ.envInitial.eval (trueVars s) ∧ φ.sysInitial.eval (trueVars s)

/-- **The game structure of a GR(1) specification.** For a GR(1) specification over disjoint
finite sets $X$ and $Y$ of input and output variables, the game whose states are the valuations
$(x, y) \in 2^X \times 2^Y$ of $X \cup Y$. An initial state satisfies both initial conditions
(these are conditions on states, so the initial constraint on inputs alone is trivial). From a
current valuation $s$ the environment may choose an input $x'$ when $s$ and the next input
values $x'$ meet all its transition tests, and the system may then choose an output $y'$ when
$s$ and the next values $(x', y')$ meet all its transition tests; the pair $(x', y')$ is the
next valuation.

Source: W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop
Control Systems*, TACAS 2014, §4.2. -/
def game : GameStructure (Set X) (Set Y) where
  θe := Set.univ
  θs := {s | φ.IsInitial s}
  ρe s x := ∀ b ∈ φ.envSteps,
    b.eval {a | Sum.elim (· ∈ trueVars s) (fun i => i.1 ∈ Sum.inl '' x) a}
  ρs s x y := ∀ b ∈ φ.sysSteps,
    b.eval {a | Sum.elim (· ∈ trueVars s) (· ∈ trueVars (x, y)) a}

/-- **Step of the GR(1) game.** For a GR(1) specification over disjoint finite sets $X$ and $Y$
of input and output variables, a step from a valuation $s$ to a valuation $(x', y')$ consists of
an environment input $x'$ meeting, with $s$, all transition tests of the environment, followed by
a system output $y'$ meeting, with $s$ and $x'$, all transition tests of the system.

Source: W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop
Control Systems*, TACAS 2014, §4.2. -/
def Step (s t : Set X × Set Y) : Prop :=
  φ.game.ρe s t.1 ∧ φ.game.ρs s t.1 t.2

/-- **Infinite play of the GR(1) game.** For a GR(1) specification over disjoint finite sets $X$
and $Y$ of input and output variables, an infinite sequence of valuations $s_0, s_1, \dots$ is an
infinite play of its game when $s_0$ is an initial state and each $s_{k+1}$ is reached from
$s_k$ by a step. Such a sequence is maximal, as it never ends.

Source: W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop
Control Systems*, TACAS 2014, §4.2. -/
def IsInfinitePlay (π : ℕ → Set X × Set Y) : Prop :=
  φ.IsInitial (π 0) ∧ ∀ k, φ.Step (π k) (π (k + 1))

/-- **Finite play of the GR(1) game.** For a GR(1) specification over disjoint finite sets $X$
and $Y$ of input and output variables and a natural number $k$, a finite sequence of valuations
$s_0, \dots, s_k$ (the first $k + 1$ values of `π`) is a finite play of its game when $s_0$ is an
initial state, each $s_{i+1}$ with $i < k$ is reached from $s_i$ by a step, and the sequence is
maximal: no step leads from $s_k$ to any valuation.

Source: W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop
Control Systems*, TACAS 2014, §4.2. -/
def IsFinitePlay (k : ℕ) (π : ℕ → Set X × Set Y) : Prop :=
  φ.IsInitial (π 0) ∧ (∀ i < k, φ.Step (π i) (π (i + 1))) ∧ ∀ t, ¬ φ.Step (π k) t

/-- **Plays won by the system in the GR(1) game.** Let $X$ and $Y$ be disjoint finite sets of
input and output variables and consider a GR(1) specification with environment fairness tests
$C^{\rm env}_1, \dots, C^{\rm env}_m$ and system fairness tests
$C^{\rm sys}_1, \dots, C^{\rm sys}_n$. In its game, whose states are the valuations of
$X \cup Y$, the system wins exactly the infinite plays on which satisfaction of all environment
fairness clauses implies satisfaction of all system fairness clauses: the sequence of
valuations $s_0, s_1, \dots$ is an infinite play, and if every $C^{\rm env}_i$ holds at $s_k$ for
infinitely many $k$, then every $C^{\rm sys}_j$ holds at $s_k$ for infinitely many $k$. In
particular, the system wins no finite maximal play: in this convention a finite maximal play is
an environment win.

Source: W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop
Control Systems*, TACAS 2014, §4.2. -/
def SystemWins (π : ℕ → Set X × Set Y) : Prop :=
  φ.IsInfinitePlay π ∧
    GR1Holds (fun i : Fin φ.envFairness.length => {s | φ.envFairness[i].eval (trueVars s)})
      (fun j : Fin φ.sysFairness.length => {s | φ.sysFairness[j].eval (trueVars s)}) π

/-- **A finite maximal play is an environment win.** For a GR(1) specification over disjoint
finite sets of input and output variables, no sequence of valuations whose first $k + 1$ values
form a finite play of the GR(1) game is won by the system. -/
theorem not_systemWins_of_isFinitePlay {k : ℕ} {π : ℕ → Set X × Set Y}
    (h : φ.IsFinitePlay k π) : ¬ φ.SystemWins π :=
  fun hw => h.2.2 _ (hw.1.2 k)

end GR1Spec

end Cslib.ControlTheory.HumanInTheLoop
