/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.CounterMachineTerminal
public import Mathlib.Data.Finset.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation

/-!
# Two-counter machines with zero tests

A two-counter machine has an initial state, a set of final states and finitely many transitions.
Each transition leads from a state to a state and increments or decrements one of the two counters,
or tests one of them for zero. A configuration is a state together with the values of the two
counters, natural numbers. The machine accepts when finitely many steps lead from the initial state
with both counters zero to a final state with both counters zero.

## Main definitions

* `TwoCounterMachine Q`: the two-counter machines with states in `Q`.
* `TwoCounterMachine.Step M`: the steps of a machine `M`, on the configurations, a state and the
  values of the two counters.
* `TwoCounterMachine.Accepts M`: acceptance by `M`.

## Main statements

* `TwoCounterMachine.accepts_iff`: `M` accepts exactly when finitely many steps lead from the
  initial state with both counters zero to a final state with both counters zero.

## Implementation notes

* The instructions are the library's operations `Cslib.CounterMachine.Op 2` (`inc i`, `dec i` and
  the zero test `test i`), and the configurations are the library's
  `Cslib.CounterMachine.Configuration Q 2`, the pairs of a state and the counter values
  `Fin 2 → ℕ`. The counters are indexed by `Fin 2`: counter `0` is the source's counter $1$ and
  counter `1` its counter $2$.
* The library's counter machines `Cslib.CounterMachine` are not reused: they have finitely many
  states and give each state its own set of instructions, nonempty at a nonterminal state and empty
  at a terminal one, while a two-counter machine may have transitions out of a final state and
  states with no transitions.
* The states form an arbitrary type, as in the library's `OneWayCounterMachine`; the transitions
  form a finite set.

## References

* L. Herrmann and J. Osterholzer, *Non-Global Parikh Tree Automata*, Proceedings of the 14th
  International Workshop on Non-Classical Models of Automata and Applications (NCMA 2024),
  Electronic Proceedings in Theoretical Computer Science 407 (2024), 100–117,
  https://doi.org/10.4204/EPTCS.407.8, read as arXiv:2409.06973v1 (§6).
-/

public section

namespace Cslib.Computability.Machines

/-- **Two-counter machine.** A two-counter machine $\mathcal M = (Q, q_0, Q_f, T)$ with states in
$Q$ consists of an initial state $q_0 \in Q$, a set $Q_f \subseteq Q$ of final states and a finite
set $T$ of transitions. A transition $(q, x, q')$ leads from the state $q$ to the state $q'$ and
carries an operation $x$ on the counters (`Cslib.CounterMachine.Op`): the increment
$\mathrm{inc}(i)$ or the decrement $\mathrm{dec}(i)$ of a counter $i$, or the zero test $0(i)$ of a
counter $i$, for $i$ one of the two counters. Here $Q$ is an arbitrary type, and the counters are
indexed by `Fin 2`, counter `0` being the first counter and counter `1` the second.

Source: introduced here, for the two-counter machines of L. Herrmann and J. Osterholzer,
*Non-Global Parikh Tree Automata*, Proceedings of NCMA 2024, Electronic Proceedings in Theoretical
Computer Science 407 (2024), 100–117, https://doi.org/10.4204/EPTCS.407.8, read as
arXiv:2409.06973v1, §6, p. 113, which have a finite set $Q$ of states and number the two counters
$1$ and $2$. -/
structure TwoCounterMachine (Q : Type*) where
  /-- The initial state $q_0$. -/
  init : Q
  /-- The set $Q_f$ of final states. -/
  final : Set Q
  /-- The finite set $T$ of transitions: `(q, x, q')` leads from `q` to `q'` with the operation
  `x`. -/
  trans : Finset (Q × CounterMachine.Op 2 × Q)

namespace TwoCounterMachine

variable {Q : Type*}

/-- **Step of a two-counter machine.** Let $\mathcal M$ be a two-counter machine with states in $Q$
and set of transitions $T$. A configuration is a pair $(q, k)$ of a state $q \in Q$ and the values
$k = (k_1, k_2)$ of the two counters, natural numbers (`Cslib.CounterMachine.Configuration`). A
configuration $(q, k)$ steps to a configuration $(q', k')$ by a transition $(q, x, q') \in T$ as
follows: for $x = \mathrm{inc}(i)$, $k'$ adds $1$ to counter $i$; for $x = \mathrm{dec}(i)$, the
step needs $k_i > 0$, and $k'$ subtracts $1$ from counter $i$; for $x = 0(i)$, the step needs
$k_i = 0$, and $k' = k$. In each case the other counter keeps its value. The relation
$\Rightarrow_{\mathcal M}$ consists of these steps.

Source: L. Herrmann and J. Osterholzer, *Non-Global Parikh Tree Automata*, EPTCS 407 (2024), read
as arXiv:2409.06973v1, §6, p. 113, where the configurations are the triples in
$Q \times \mathbb{N} \times \mathbb{N}$. -/
inductive Step (M : TwoCounterMachine Q) :
    CounterMachine.Configuration Q 2 → CounterMachine.Configuration Q 2 → Prop
  /-- A step by a transition `(q, inc i, q')`: counter `i` increases by one. -/
  | inc {q q' : Q} {i : Fin 2} {k : Fin 2 → ℕ}
      (h : (q, CounterMachine.Op.inc i, q') ∈ M.trans) :
      Step M (q, k) (q', Function.update k i (k i + 1))
  /-- A step by a transition `(q, dec i, q')` when counter `i` is positive: counter `i` decreases
  by one. -/
  | dec {q q' : Q} {i : Fin 2} {k : Fin 2 → ℕ}
      (h : (q, CounterMachine.Op.dec i, q') ∈ M.trans) (hk : 0 < k i) :
      Step M (q, k) (q', Function.update k i (k i - 1))
  /-- A step by a transition `(q, test i, q')` when counter `i` is zero: no counter changes. -/
  | zero {q q' : Q} {i : Fin 2} {k : Fin 2 → ℕ}
      (h : (q, CounterMachine.Op.test i, q') ∈ M.trans) (hk : k i = 0) :
      Step M (q, k) (q', k)

/-- **Acceptance by a two-counter machine.** A two-counter machine $\mathcal M$ with initial state
$q_0$ and set of final states $Q_f$ accepts if $(q_0, 0, 0) \Rightarrow_{\mathcal M}^* (q_f, 0, 0)$
for some $q_f \in Q_f$, where $\Rightarrow_{\mathcal M}^*$ is the reflexive and transitive closure
of the step relation $\Rightarrow_{\mathcal M}$.

Source: L. Herrmann and J. Osterholzer, *Non-Global Parikh Tree Automata*, EPTCS 407 (2024), read
as arXiv:2409.06973v1, §6, p. 113. -/
def Accepts (M : TwoCounterMachine Q) : Prop :=
  ∃ q ∈ M.final, Relation.ReflTransGen M.Step (M.init, fun _ => 0) (q, fun _ => 0)

/-- **Acceptance unfolded.** A two-counter machine `M` accepts exactly when finitely many steps of
`M`, possibly none, lead from the initial state with both counters zero to some final state with
both counters zero.

Source: L. Herrmann and J. Osterholzer, *Non-Global Parikh Tree Automata*, EPTCS 407 (2024), read
as arXiv:2409.06973v1, §6, p. 113. -/
theorem accepts_iff (M : TwoCounterMachine Q) :
    M.Accepts ↔
      ∃ q ∈ M.final, Relation.ReflTransGen M.Step (M.init, fun _ => 0) (q, fun _ => 0) :=
  Iff.rfl

end TwoCounterMachine

end Cslib.Computability.Machines
