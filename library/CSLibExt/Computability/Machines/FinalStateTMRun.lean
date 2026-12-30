/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.FinalStateTM
public import Mathlib.Data.Set.Finite.Basic

/-!
# Runs and halting of Turing machines with final states

For a Turing machine $M = (Q, q_0, F, \Gamma, \beta, \delta)$ with final states
(`Cslib.Computability.FinalStateTM`, in `CSLibExt.Computability.Machines.FinalStateTM`), this
module defines its tapes, indexed by the integers and blank at all but finitely many squares,
its configurations, the successor of a configuration, the run of the machine on a tape, and
halting.

## Main definitions

* `FinalStateTM.Tape`, `FinalStateTM.Tape.write`: tapes and writing a letter on a square.
* `FinalStateTM.Cfg`: configurations.
* `FinalStateTM.moveHead`: one move of the head.
* `FinalStateTM.step`: the successor of a configuration.
* `FinalStateTM.init`, `FinalStateTM.run`: the initial configuration and the run on a tape.
* `FinalStateTM.Halts`: halting on a tape.

## Main statements

* `FinalStateTM.halts_of_start_mem_final`: a machine whose start state is final halts on every
  tape without making a step.

## References

* [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three*
  (§3.1, p. 14)][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2, whose
  numbering is used
-/

public section

namespace Cslib.Computability.FinalStateTM

variable {Q Γ : Type*} (M : FinalStateTM Q Γ)

/-- **Tapes of a Turing machine with final states.** For a Turing machine $M$ with final states,
tape alphabet $\Gamma$ and blank letter $\beta$ (`Cslib.Computability.FinalStateTM`), a tape of
$M$ is a map $T : \mathbb{Z} \to \Gamma$, one letter on each square $n \in \mathbb{Z}$, with
$T(n) = \beta$ for all but finitely many $n$.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three*
(§3.1, p. 14, the tape indexed by the integers and the input tape, blank outside a finite set of
squares)][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2, whose numbering
is used. -/
structure Tape where
  /-- The letter $T(n)$ on each square $n$. -/
  toFun : ℤ → Γ
  /-- All but finitely many squares carry the blank letter. -/
  finite_nonblank : {n : ℤ | toFun n ≠ M.blank}.Finite

variable {M}

/-- **Writing a letter on a tape.** Let $M$ be a Turing machine with final states, tape alphabet
$\Gamma$ and blank letter $\beta$, and $T$ a tape of $M$: a map $\mathbb{Z} \to \Gamma$ equal to
$\beta$ at all but finitely many squares. For a square $h \in \mathbb{Z}$ and a letter
$\gamma \in \Gamma$, `T.write h γ` is the tape $T'$ of $M$ with $T'(h) = \gamma$ and
$T'(n) = T(n)$ for every square $n \ne h$.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three*
(§3.1, p. 14, the letter written on the current square at a time step)][cairns2018sandpiles] (not
read; unverified); read in arXiv:1508.00161v2, whose numbering is used. -/
def Tape.write (T : M.Tape) (h : ℤ) (γ : Γ) : M.Tape where
  toFun := Function.update T.toFun h γ
  finite_nonblank := (T.finite_nonblank.insert h).subset fun n hn => by
    by_cases hnh : n = h
    · exact Or.inl hnh
    · exact Or.inr (by simpa [Function.update_of_ne hnh] using hn)

/-- **The letters of a written tape.** For a Turing machine $M$ with final states and tape
alphabet $\Gamma$, a tape $T$ of $M$, a square $h \in \mathbb{Z}$ and a letter
$\gamma \in \Gamma$, the tape `T.write h γ`, written with $\gamma$ on the square $h$, carries
the letters of $T$ updated at $h$ to $\gamma$ (`Function.update`). -/
theorem Tape.write_toFun (T : M.Tape) (h : ℤ) (γ : Γ) :
    (T.write h γ).toFun = Function.update T.toFun h γ := by
  rw [Tape.write]

variable (M) in
/-- **Configurations of a Turing machine with final states.** For a Turing machine $M$ with
final states, set of states $Q$, tape alphabet $\Gamma$ and blank letter $\beta$
(`Cslib.Computability.FinalStateTM`), a configuration of $M$ is a triple $(q, T, h)$ of a state
$q \in Q$, a tape $T$ of $M$ (a map $\mathbb{Z} \to \Gamma$ equal to $\beta$ at all but
finitely many squares) and the position $h \in \mathbb{Z}$ of the head.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three*
(§3.1, p. 14, the state, the tape and the head of the machine at a time step)][cairns2018sandpiles]
(not read; unverified); read in arXiv:1508.00161v2, whose numbering is used. -/
structure Cfg where
  /-- The current state $q$. -/
  state : Q
  /-- The current tape $T$. -/
  tape : M.Tape
  /-- The position $h$ of the head. -/
  head : ℤ

/-- **Moving the head.** For a direction $d$, the left or the right (`Turing.Dir`), and a head
position $h \in \mathbb{Z}$, `moveHead d h` is the position after one move of the head in the
direction $d$: $h - 1$ for the left and $h + 1$ for the right.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three*
(§3.1, p. 14, the move of the head by one square in the direction it is given)][cairns2018sandpiles]
(not read; unverified); read in arXiv:1508.00161v2, whose numbering is used. -/
def moveHead : Turing.Dir → ℤ → ℤ
  | .left, h => h - 1
  | .right, h => h + 1

/-- **Moving the head to the left.** For a head position $h \in \mathbb{Z}$, one move of the head
to the left (`moveHead`) leads to the position $h - 1$. -/
theorem moveHead_left (h : ℤ) : moveHead .left h = h - 1 := by
  rw [moveHead]

/-- **Moving the head to the right.** For a head position $h \in \mathbb{Z}$, one move of the head
to the right (`moveHead`) leads to the position $h + 1$. -/
theorem moveHead_right (h : ℤ) : moveHead .right h = h + 1 := by
  rw [moveHead]

open Classical in
variable (M) in
/-- **The successor of a configuration.** Let $M = (Q, q_0, F, \Gamma, \beta, \delta)$ be a
Turing machine with final states and $(q, T, h)$ a configuration of $M$: a state, a tape (a map
$\mathbb{Z} \to \Gamma$ equal to $\beta$ at all but finitely many squares) and a head position. If
$q \in F$, the configuration has no successor, and `M.step` returns `none`. Otherwise, with
$\delta(q, T(h)) = (q', \gamma', d)$, its successor is $(q', T', h')$, where $T'(h) = \gamma'$,
$T'(n) = T(n)$ for $n \ne h$, and $h' = h - 1$ if $d$ is the left and $h' = h + 1$ if $d$ is
the right.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three*
(§3.1, p. 14, one time step of the machine)][cairns2018sandpiles] (not read; unverified); read in
arXiv:1508.00161v2, whose numbering is used. -/
noncomputable def step (c : M.Cfg) : Option M.Cfg :=
  if hc : c.state ∈ M.final then none
  else
    some ⟨(M.trans ⟨c.state, hc⟩ (c.tape.toFun c.head)).1,
      c.tape.write c.head (M.trans ⟨c.state, hc⟩ (c.tape.toFun c.head)).2.1,
      moveHead (M.trans ⟨c.state, hc⟩ (c.tape.toFun c.head)).2.2 c.head⟩

/-- **Configurations without a successor.** For a Turing machine $M$ with set $F$ of final states
and a configuration $c$ of $M$ in the state $q$, `M.step c` is `none`, so that $c$ has no
successor, if and only if $q \in F$. -/
theorem step_eq_none_iff (c : M.Cfg) : M.step c = none ↔ c.state ∈ M.final := by
  rw [step]
  by_cases hc : c.state ∈ M.final
  · simp [hc]
  · simp [hc]

/-- **The successor of a configuration in a state that is not final.** Let
$M = (Q, q_0, F, \Gamma, \beta, \delta)$ be a Turing machine with final states and
$c = (q, T, h)$ a configuration of $M$, with state $q \notin F$, tape $T$ and head position $h$,
and write $\delta(q, T(h)) = (q', \gamma', d)$. Then `M.step c` is `some` of the configuration
with state $q'$, the tape `T.write h γ'` (the tape $T$ with $\gamma'$ written on the square $h$)
and the head position `moveHead d h`, which is $h - 1$ if $d$ is the left and $h + 1$ if $d$ is
the right. -/
theorem step_of_not_mem_final (c : M.Cfg) (hc : c.state ∉ M.final) :
    M.step c = some ⟨(M.trans ⟨c.state, hc⟩ (c.tape.toFun c.head)).1,
      c.tape.write c.head (M.trans ⟨c.state, hc⟩ (c.tape.toFun c.head)).2.1,
      moveHead (M.trans ⟨c.state, hc⟩ (c.tape.toFun c.head)).2.2 c.head⟩ := by
  rw [step, dite_eq_right hc]

variable (M) in
/-- **The initial configuration.** Let $M$ be a Turing machine with final states, start state
$q_0$, tape alphabet $\Gamma$ and blank letter $\beta$, and $T_0$ a tape of $M$: a map
$\mathbb{Z} \to \Gamma$ equal to $\beta$ at all but finitely many squares. Then `M.init T₀` is
the configuration $(q_0, T_0, 0)$, in the start state with the head at position $0$, from which
the run of $M$ on $T_0$ (`M.run`) starts.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three*
(§3.1, p. 14, the starting position $0$ of the head and the input tape $T_0$)][cairns2018sandpiles]
(not read; unverified); read in arXiv:1508.00161v2, whose numbering is used. -/
def init (T₀ : M.Tape) : M.Cfg :=
  ⟨M.start, T₀, 0⟩

/-- **The components of the initial configuration.** For a Turing machine $M$ with final states
and start state $q_0$ and a tape $T_0$ of $M$, the initial configuration `M.init T₀` is the
configuration $(q_0, T_0, 0)$. -/
theorem init_eq (T₀ : M.Tape) : M.init T₀ = ⟨M.start, T₀, 0⟩ := by
  rw [init]

variable (M) in
/-- **The run of a Turing machine with final states.** Let $M$ be a Turing machine with final
states, start state $q_0$, tape alphabet $\Gamma$ and blank letter $\beta$, and $T_0$ a tape of
$M$: a map $\mathbb{Z} \to \Gamma$ equal to $\beta$ at all but finitely many squares. The run of
$M$ on $T_0$ starts from the configuration $(q_0, T_0, 0)$ (`M.init T₀`) and passes from each
configuration to its successor (`M.step`) for as long as there is one: `M.run T₀ n` is `some` of
the configuration after $n$ steps, or `none` if the run has ended before.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three*
(§3.1, p. 14, the machine moving again at each time step)][cairns2018sandpiles] (not read;
unverified); read in arXiv:1508.00161v2, whose numbering is used. -/
noncomputable def run (T₀ : M.Tape) (n : ℕ) : Option M.Cfg :=
  (fun o : Option M.Cfg => o.bind M.step)^[n] (some (M.init T₀))

/-- **The start of a run.** For a Turing machine $M$ with final states and start state $q_0$ and a
tape $T_0$ of $M$, the run of $M$ on $T_0$ is at the initial configuration $(q_0, T_0, 0)$ after
zero steps. -/
theorem run_zero (T₀ : M.Tape) : M.run T₀ 0 = some (M.init T₀) := by
  rw [run, Function.iterate_zero_apply]

/-- **One more step of a run.** For a Turing machine $M$ with final states, a tape $T_0$ of $M$
and $n \in \mathbb{N}$, the run of $M$ on $T_0$ after $n + 1$ steps is the successor
(`M.step`) of its configuration after $n$ steps, and `none` if that configuration has no
successor or the run has ended before $n$ steps. -/
theorem run_succ (T₀ : M.Tape) (n : ℕ) : M.run T₀ (n + 1) = (M.run T₀ n).bind M.step := by
  unfold run
  rw [Function.iterate_succ_apply']

variable (M) in
/-- **Halting of a Turing machine with final states.** Let $M$ be a Turing machine with final
states, with start state $q_0$, set $F$ of final states, tape alphabet $\Gamma$ and blank letter
$\beta$. It halts on a tape $T_0$ of $M$, a map $\mathbb{Z} \to \Gamma$ equal to $\beta$ at all
but finitely many squares, if its run on $T_0$ (`M.run T₀`), from the configuration
$(q_0, T_0, 0)$ through successors, reaches a configuration whose state is in $F$.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three*
(§3.1, p. 14, the machine halting when it enters a final state and continuing forever
otherwise)][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2, whose numbering
is used. -/
def Halts (T₀ : M.Tape) : Prop :=
  ∃ n : ℕ, ∃ c : M.Cfg, M.run T₀ n = some c ∧ c.state ∈ M.final

/-- **Halting, unfolded.** A Turing machine $M$ with set $F$ of final states halts on a tape
$T_0$ of $M$ if and only if, for some $n \in \mathbb{N}$, the configuration of its run on $T_0$
after $n$ steps exists and has its state in $F$. -/
theorem halts_iff (T₀ : M.Tape) :
    M.Halts T₀ ↔ ∃ n : ℕ, ∃ c : M.Cfg, M.run T₀ n = some c ∧ c.state ∈ M.final :=
  Iff.rfl

/-- **A machine whose start state is final halts at once.** Let $M$ be a Turing machine with final
states whose start state $q_0$ is final. Then $M$ halts on every tape $T_0$ of $M$, and
`M.step` sends the initial configuration $(q_0, T_0, 0)$ to `none`: it has no successor.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three*
(§3.1, p. 14, the machine stopping as soon as its state is final)][cairns2018sandpiles] (not read;
unverified); read in arXiv:1508.00161v2, whose numbering is used; the case of the start state is
derived here. -/
theorem halts_of_start_mem_final (h : M.start ∈ M.final) (T₀ : M.Tape) :
    M.Halts T₀ ∧ M.step (M.init T₀) = none :=
  ⟨⟨0, M.init T₀, run_zero T₀, h⟩, (step_eq_none_iff _).mpr h⟩

end Cslib.Computability.FinalStateTM
