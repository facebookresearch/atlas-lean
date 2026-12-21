/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Basic

@[expose] public section

namespace WantedExt.Logic.LabelledCounterMachineWanted

/-- **Counter operations.** For $n$ counters, the set $Op_n$ of counter operations consists of
$i^{++}$, $i^{--}$ and $i^{??}$ for each counter $i < n$: $i^{++}$ adds one to counter $i$,
$i^{--}$ subtracts one from it, and $i^{??}$ tests whether it is zero. When $n = 0$ there are
no operations.

Source: C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis,
King's College London, 2016, §8.1, pp. 104–105,
https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf. -/
inductive CounterOp (n : ℕ) where
  | inc : Fin n → CounterOp n
  | dec : Fin n → CounterOp n
  | test : Fin n → CounterOp n

/-- **Counter-machine data.** A tuple $(Q, q_{\mathsf{init}}, n, \Delta, H, C)$ where $Q$ is a
finite set of control states, $q_{\mathsf{init}} \in Q$ is the initial state, $n$ is the number
of counters, $\Delta \subseteq Q \times Op_n \times Q$ is a set of labelled transitions,
$H \subseteq Q$ is a set of halting states, and $C$ is a set of pairs $(q, v)$ of a state
$q \in Q$ and a counter valuation $v : \{0, \dots, n-1\} \to \omega$. The defining conditions on
$H$ and $C$ select the counter machines among these tuples.

Source: C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis,
King's College London, 2016, §8.1, pp. 104–105,
https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf. -/
structure CounterMachineData where
  numStates : ℕ
  numCounters : ℕ
  init : Fin numStates
  transition : Set (Fin numStates × CounterOp numCounters × Fin numStates)
  halt : Set (Fin numStates)
  configs : Set (Fin numStates × (Fin numCounters → ℕ))

/-- **Counter machines given by labelled transitions.** A counter machine is a tuple
$\mathcal{M} = (Q, q_{\mathsf{init}}, n, \Delta, H)$ where $Q$ is a finite set of control states,
$q_{\mathsf{init}} \in Q$ is the initial state, $n < \omega$ is the number of counters numbered
$0, \dots, n-1$ (including $n = 0$, with no counters), $\Delta \subseteq Q \times Op_n \times Q$
is a set of labelled transitions over the counter operations $Op_n = \{i^{++}, i^{--}, i^{??}
: i < n\}$, and $H \subseteq Q$ is the set of halting states, determined by $\Delta$: $q \in H$
exactly when no transition $(q, \alpha, q') \in \Delta$ starts from $q$. A configuration of
$\mathcal{M}$ is a pair $(q, v)$ of a state $q \in Q$ and a function
$v : \{0, \dots, n-1\} \to \omega$, and $\mathrm{Conf}_{\mathcal{M}}$ is the set of all
configurations.

Sources: C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis,
King's College London, 2016, §8.1, pp. 104–105,
https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf,
crediting counter machines to M. L. Minsky, *Computation: Finite and Infinite Machines*,
Prentice-Hall, 1967. -/
def_wanted CounterMachine :
  {T : Type // T = {M : CounterMachineData //
    (∀ q, q ∈ M.halt ↔ ¬∃ α q', (q, α, q') ∈ M.transition) ∧ M.configs = Set.univ}}

end WantedExt.Logic.LabelledCounterMachineWanted
