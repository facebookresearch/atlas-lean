/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.CounterMachineTerminal
public import Mathlib.Logic.Function.Basic

/-!
# Two-counter machines with increment, decrement and zero-test transitions

A two-counter machine `(Q, q₀, δ)` has a finite set of states, an initial state and a transition
relation `δ ⊆ Q × Γ × Q` over the instructions `inc(j)`, `dec(j)` and `zero(j)` for the two
counters. This module defines, for these machines, determinism, the successor relation on
configurations, computations from the initial configuration `(q₀, 0, 0)` and halting.

## Main definitions

* `Deterministic`: deterministic machines.
* `Step`: the successor relation on configurations.
* `IsFiniteComputation`, `IsInfiniteComputation`: computations.
* `Halts`: having a finite computation.

## Implementation notes

* A machine is main's `Cslib.CounterMachine Q 2`: its initial state is `q₀`, its instruction set
  `instr q` is the set `δ(q)` of the pairs `(γ, q')` with `(q, γ, q') ∈ δ`, so that `δ` is the set
  of the triples `(q, γ, q')` with `(γ, q') ∈ instr q`, and its terminal states are the states with
  no transition. The instructions are main's
  `Cslib.CounterMachine.Op 2`, whose `test j` is the instruction `zero(j)`, and the configurations
  are main's `Cslib.CounterMachine.Configuration Q 2`, pairs of a state and the two counter
  values. The counters are indexed by `Fin 2`, so the source's counters `1` and `2` are `0` and
  `1` here. Main defines no successor relation or computations for these machines.
* A finite computation `c_0 … c_n` is given by its length `n` and a sequence `f : ℕ → _` with
  `f i = c_i` for `i ≤ n`; the values of `f` after `n` play no role. A computation stops at a
  configuration with no successor: at a state with no transition, or, for a machine that is not
  deterministic, also where every transition is a decrement of an empty counter or a zero test of
  a nonempty one.

## References

* M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer games*,
  Logical Methods in Computer Science 7(3), paper 20, 2011, read as arXiv:1109.4017v2, the
  published version.
-/

@[expose] public section

namespace Cslib.ZeroTestTwoCounterMachine

open CounterMachine

variable {Q : Type*} [Finite Q]

/-- **Deterministic machines.** A two-counter machine `M`, whose transitions are the triples
`(q, γ, q')` with `(γ, q') ∈ M.instr q`, is deterministic when the set `M.instr q` of the
transitions out of each state `q` is empty, or a single transition `(inc(j), q')`, or exactly the
two transitions `(zero(j), q₁)` and `(dec(j), q₂)` for one counter `j`.

Source: M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer
games*, Logical Methods in Computer Science 7(3), paper 20, 2011, read as arXiv:1109.4017v2, the
published version (§4.3, p. 26). -/
def Deterministic (M : CounterMachine Q 2) : Prop :=
  ∀ q, (M.instr q : Set (Op 2 × Q)) = ∅ ∨
    (∃ j q', (M.instr q : Set (Op 2 × Q)) = {(.inc j, q')}) ∨
    (∃ j q₁ q₂, (M.instr q : Set (Op 2 × Q)) = {(.test j, q₁), (.dec j, q₂)})

/-- **Successor configurations.** A configuration `c'` is a successor of `c` when the machine has
a transition `(γ, q')` out of the state of `c`, with `q'` the state of `c'`, whose instruction
matches the counters: `inc(j)` adds one to counter `j`, `dec(j)` needs counter `j` to be at least
one and subtracts one from it, and `zero(j)` needs counter `j` to be zero and changes no counter;
the other counter keeps its value.

Source: M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer
games*, Logical Methods in Computer Science 7(3), paper 20, 2011, read as arXiv:1109.4017v2, the
published version (§4.3, p. 26). -/
def Step (M : CounterMachine Q 2) (c c' : Configuration Q 2) : Prop :=
  ∃ γ, (γ, c'.1) ∈ M.instr c.1 ∧
    match γ with
    | .inc j => c'.2 = Function.update c.2 j (c.2 j + 1)
    | .dec j => 1 ≤ c.2 j ∧ c'.2 = Function.update c.2 j (c.2 j - 1)
    | .test j => c.2 j = 0 ∧ c'.2 = c.2

/-- **The initial configuration** `(q₀, 0, 0)`: the initial state with both counters zero.

Source: M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer
games*, Logical Methods in Computer Science 7(3), paper 20, 2011, read as arXiv:1109.4017v2, the
published version (§4.3, p. 26). -/
def initConfig (M : CounterMachine Q 2) : Configuration Q 2 :=
  (M.init, fun _ => 0)

/-- **Finite computations.** The configurations `f 0, …, f n` form a finite computation when
`f 0` is the initial configuration, each `f (i + 1)` with `i < n` is a successor of `f i`, and
`f n` has no successor.

Source: M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer
games*, Logical Methods in Computer Science 7(3), paper 20, 2011, read as arXiv:1109.4017v2, the
published version (§4.3, pp. 26–27). -/
def IsFiniteComputation (M : CounterMachine Q 2) (n : ℕ) (f : ℕ → Configuration Q 2) : Prop :=
  f 0 = initConfig M ∧ (∀ i < n, Step M (f i) (f (i + 1))) ∧ ∀ c, ¬ Step M (f n) c

/-- **Infinite computations.** A sequence `f` of configurations is an infinite computation when
`f 0` is the initial configuration and each `f (i + 1)` is a successor of `f i`.

Source: M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer
games*, Logical Methods in Computer Science 7(3), paper 20, 2011, read as arXiv:1109.4017v2, the
published version (§4.3, pp. 26–27). -/
def IsInfiniteComputation (M : CounterMachine Q 2) (f : ℕ → Configuration Q 2) : Prop :=
  f 0 = initConfig M ∧ ∀ i, Step M (f i) (f (i + 1))

/-- **Halting.** A machine halts when it has a finite computation.

Source: M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer
games*, Logical Methods in Computer Science 7(3), paper 20, 2011, read as arXiv:1109.4017v2, the
published version (§4.3, p. 27). -/
def Halts (M : CounterMachine Q 2) : Prop :=
  ∃ n f, IsFiniteComputation M n f

end Cslib.ZeroTestTwoCounterMachine
