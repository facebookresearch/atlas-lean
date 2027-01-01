/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The event-driven system of interacting trajectories

This module defines the system of interacting trajectories of Friedl, Nemkin and Tóbiás (Definition
2.1) for a finite input as an event-driven simulation, and on it the resident change times, the
resident type and the resident fitness (Definition 2.2), the number of kinks (Equation (8)) and
degeneracy (Definition 2.4).

An input is a size `n` and two sequences `t a : ℕ → ℝ`: the index `i`, `1 ≤ i ≤ n`, is born at the
time `t i` with the slope `a i`, and the index `0` starts at height `1` with slope `0`. It is
ordered (`IsOrderedInput`) when `0 ≤ t 1 < ⋯ < t n` and every `a i` is positive.

A `State` records an event time, the height and the right slope of every index at that time, how
many indices are born and which have reached height `0` from above. From a state the next event time
is the least of the next birth time and of the times at which an alive index reaches height `1` from
below or `0` from above; `step` processes every event at that time at once, and when there is no
event the state stays as it is. `state m` is the state after `m` steps; `height` and `slope` read
the last of the states `0, …, 3 n + 2` that is not after the given time and extend it linearly. The
potential `3 · #unborn + #alive + #(alive with a positive slope)` decreases at every event, so after
`3 n + 2` steps no event is left (`nextTime_state_fuel` in the module of the continued lines).

## Main definitions

* `IsOrderedInput`: the input is ordered.
* `step`, `state`: the event-driven system.
* `height`, `slope`, `leftSlope`: the heights `h_i(s)`, right slopes `v_i(s)` and left slopes
  `v_i(s-)`.
* `IsResidentChangeTime`, `residentType`, `residentFitness`: Definition 2.2.
* `kinkCount`: the number `k_n` of kinks at resident change times, Equation (8).
* `IsDegenerate`: Definition 2.4.

## References

* K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and other
  algorithmic aspects of interacting trajectories*, Random Structures & Algorithms 69 (2026),
  e70087, https://doi.org/10.1002/rsa.70087; numbering of arXiv:2502.11561v4 (the version read).
-/

@[expose] public section

open Set Finset

namespace Domains.Biology.PopulationGenetics.InteractingTrajectories

/-- **Ordered input of interacting trajectories.** The input of size $n$ with birth times
$t_1, \ldots, t_n$ and initial slopes $a_1, \ldots, a_n$ is ordered:
$0 \le t_1 < t_2 < \cdots < t_n$ and $a_i > 0$ for every $1 \le i \le n$. Only the values of $t$ and
$a$ at $1, \ldots, n$ enter the condition.

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Equation (2) for finite $n$ and Theorem 3.3 ("ordered");
numbering of arXiv:2502.11561v4 (the version read). -/
def IsOrderedInput (n : ℕ) (t a : ℕ → ℝ) : Prop :=
  (1 ≤ n → 0 ≤ t 1) ∧ (∀ i j, 1 ≤ i → i < j → j ≤ n → t i < t j) ∧ ∀ i, 1 ≤ i → i ≤ n → 0 < a i

-- A state of the event-driven system: an event time, the heights and right slopes at it, the number
-- of indices born and the set of those that have reached height `0` from above.
structure State where
  /-- the event time -/
  time : ℝ
  /-- the heights at `time` -/
  height : ℕ → ℝ
  /-- the right slopes at `time` -/
  slope : ℕ → ℝ
  /-- the indices `1, …, born` are born -/
  born : ℕ
  /-- the indices that have reached height `0` from above -/
  dead : Finset ℕ

namespace State

-- An index is alive in a state when it is born and not dead.
def Alive (S : State) (i : ℕ) : Prop := i ≤ S.born ∧ i ∉ S.dead

instance (S : State) (i : ℕ) : Decidable (S.Alive i) := by unfold Alive; infer_instance

-- The alive indices of a state.
def aliveSet (S : State) : Finset ℕ := (range (S.born + 1)).filter S.Alive

end State

variable (n : ℕ) (t a : ℕ → ℝ)

-- The initial state: index `0` at height `1`, the others at `0`, all slopes `0`, nothing born.
def initState : State where
  time := 0
  height := fun i => if i = 0 then 1 else 0
  slope := fun _ => 0
  born := 0
  dead := ∅

-- The candidate times of the next event from a state: the next birth time, and the times at which
-- an alive index reaches `1` from below or `0` from above.
noncomputable def candidates (S : State) : Finset ℝ :=
  (if S.born < n then {max S.time (t (S.born + 1))} else ∅) ∪
    ((S.aliveSet.filter fun i => 0 < S.slope i).image fun i =>
      S.time + (1 - S.height i) / S.slope i) ∪
    ((S.aliveSet.filter fun i => S.slope i < 0).image fun i =>
      S.time + S.height i / -S.slope i)

-- The time of the next event, the least candidate, if there is one.
noncomputable def nextTime (S : State) : Option ℝ :=
  if h : (candidates n t S).Nonempty then some ((candidates n t S).min' h) else none

-- The heights at `τ'` with the alive indices moved linearly and the others kept.
def movedHeight (S : State) (τ' : ℝ) (i : ℕ) : ℝ :=
  if S.Alive i then S.height i + S.slope i * (τ' - S.time) else S.height i

-- The next index is born at `τ'`.
def IsBirthAt (S : State) (τ' : ℝ) : Prop := S.born < n ∧ max S.time (t (S.born + 1)) = τ'

noncomputable instance (S : State) (τ' : ℝ) : Decidable (IsBirthAt n t S τ') := by
  unfold IsBirthAt; infer_instance

-- The alive indices at moved height `1` at `τ'`.
noncomputable def topSet (S : State) (τ' : ℝ) : Finset ℕ :=
  S.aliveSet.filter fun i => movedHeight S τ' i = 1

-- Some alive index with a positive slope is at moved height `1` at `τ'`.
def IsChangeAt (S : State) (τ' : ℝ) : Prop :=
  ∃ i ∈ S.aliveSet, 0 < S.slope i ∧ movedHeight S τ' i = 1

noncomputable instance (S : State) (τ' : ℝ) : Decidable (IsChangeAt S τ') := by
  unfold IsChangeAt; infer_instance

-- The reduction `v*`: the largest slope of the alive indices at moved height `1` at `τ'`.
noncomputable def vstar (S : State) (τ' : ℝ) : ℝ :=
  if h : (topSet S τ').Nonempty then (topSet S τ').sup' h S.slope else 0

-- The alive indices with a negative slope at moved height `0` at `τ'`.
noncomputable def dies (S : State) (τ' : ℝ) : Finset ℕ :=
  S.aliveSet.filter fun i => S.slope i < 0 ∧ movedHeight S τ' i = 0

/-- **Step of the event-driven system of interacting trajectories.** From a state at the time
$\tau$, in which the indices $1, \ldots, b$ are born, move every alive index $i$ (born and not dead)
linearly to the height $x_i = h_i + v_i (\tau' - \tau)$ at the time $\tau'$, and keep the height of
every other index. The state at $\tau'$ is then:

* if $b < n$ and $\max(\tau, t_{b+1}) = \tau'$, the index $b + 1$ is born, with height $0$ and slope
  $a_{b+1}$;
* the alive indices with a negative slope and $x_i = 0$ die, with slope $0$;
* if some alive index with a positive slope has $x_i = 1$, let $v^*$ be the largest slope of the
  alive indices with $x_i = 1$; every alive index with $0 < x_i \le 1$ has its slope reduced by
  $v^*$;
* every other height is $x_i$, and every other slope is unchanged.

The step is meant at the next event time but is defined at every $\tau'$.

Source: introduced here, for the dynamics of Friedl, Nemkin and Tóbiás (Random Structures &
Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Definition 2.1 and Equation (4);
numbering of arXiv:2502.11561v4 (the version read)), which are stated there for the continuous
piecewise linear trajectories of an ordered input. -/
noncomputable def step (S : State) (τ' : ℝ) : State where
  time := τ'
  height i := if IsBirthAt n t S τ' ∧ i = S.born + 1 then 0 else movedHeight S τ' i
  slope i :=
    if IsBirthAt n t S τ' ∧ i = S.born + 1 then a i
    else if i ∈ dies S τ' then 0
    else if IsChangeAt S τ' ∧ S.Alive i ∧ 0 < movedHeight S τ' i ∧ movedHeight S τ' i ≤ 1 then
      S.slope i - vstar S τ'
    else S.slope i
  born := if IsBirthAt n t S τ' then S.born + 1 else S.born
  dead := S.dead ∪ dies S τ'

-- One step to the next event time, and no change when there is no event.
noncomputable def advance (S : State) : State :=
  match nextTime n t S with
  | some τ' => step n t a S τ'
  | none => S

/-- **Run of the event-driven system of interacting trajectories.** The state after $m$ steps from
the initial state, at the time $0$, in which the index $0$ has height $1$, every other index height
$0$, every slope is $0$, nothing is born and nothing is dead. Each step goes to the least of: the
next birth time $\max(\tau, t_{b+1})$ when the indices $1, \ldots, b$ are born and $b < n$; the
times $\tau + (1 - h_i) / v_i$ of the alive indices with $v_i > 0$; the times $\tau + h_i / (-v_i)$
of the alive indices with $v_i < 0$. When there is no such time, the state is left unchanged.

Source: introduced here, for the system of interacting trajectories of Friedl, Nemkin and Tóbiás
(Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Definition 2.1;
numbering of arXiv:2502.11561v4 (the version read)), which is stated there for an ordered input. -/
noncomputable def state (m : ℕ) : State := (advance n t a)^[m] (initState)

-- The number `3 n + 2` of steps after which the heights and slopes are read.
def fuel : ℕ := 3 * n + 2

-- The last of the states `0, …, 3 n + 2` whose time is at most `s`, and `0` if there is none.
noncomputable def stateIndex (s : ℝ) : ℕ :=
  Nat.findGreatest (fun m => (state n t a m).time ≤ s) (fuel n)

/-- **Heights of interacting trajectories.** The height $h_i(s)$ of the index $i$ at the time $s$:
with $S$ the last of the states $0, \ldots, 3 n + 2$ of the run whose time is at most $s$ (the
initial state if there is none), $h_i(s) = h_i^S + v_i^S (s - \tau^S)$, its height and slope in $S$
extended linearly from the time $\tau^S$ of $S$.

Source: introduced here, for the trajectories $h_i$ of Friedl, Nemkin and Tóbiás (Random Structures
& Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Definition 2.1, Equation (3);
numbering of arXiv:2502.11561v4 (the version read)), which are stated there for an ordered input. -/
noncomputable def height (i : ℕ) (s : ℝ) : ℝ :=
  let S := state n t a (stateIndex n t a s)
  S.height i + S.slope i * (s - S.time)

/-- **Right slopes of interacting trajectories.** The right slope $v_i(s)$ of the index $i$ at the
time $s$: its slope in the last of the states $0, \ldots, 3 n + 2$ of the run whose time is at most
$s$, and in the initial state if there is none.

Source: introduced here, for the right slopes $v_i$ of Friedl, Nemkin and Tóbiás (Random Structures
& Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Definition 2.1, Equation (1);
numbering of arXiv:2502.11561v4 (the version read)), which are stated there for the trajectories of
an ordered input. -/
noncomputable def slope (i : ℕ) (s : ℝ) : ℝ :=
  (state n t a (stateIndex n t a s)).slope i

-- The last of the states `0, …, 3 n + 2` whose time is less than `s`, and `0` if there is none.
noncomputable def leftStateIndex (s : ℝ) : ℕ :=
  Nat.findGreatest (fun m => (state n t a m).time < s) (fuel n)

/-- **Left slopes of interacting trajectories.** The left slope $v_i(s-)$ of the index $i$ at the
time $s$: its slope in the last of the states $0, \ldots, 3 n + 2$ of the run whose time is less
than $s$, and in the initial state if there is none.

Source: introduced here, for the left limits $v_i(t-)$ of Friedl, Nemkin and Tóbiás (Random
Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Definition 2.2;
numbering of arXiv:2502.11561v4 (the version read)), which are stated there for the trajectories of
an ordered input. -/
noncomputable def leftSlope (i : ℕ) (s : ℝ) : ℝ :=
  (state n t a (leftStateIndex n t a s)).slope i

/-- **Resident change times of interacting trajectories.** The time $s$ is a resident change time:
some index $1 \le i \le n$ has $h_i(s) = 1$ and $h_i(u) < 1$ for all $u$ in an interval
$(s - \delta, s)$, $\delta > 0$.

Source: introduced here, for the resident change times of Friedl, Nemkin and Tóbiás (Random
Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Definition 2.2;
numbering of arXiv:2502.11561v4 (the version read)), which are stated there as the times at which
one of the trajectories $h_i$, $i > 0$, of an ordered input reaches height $1$ from below. -/
def IsResidentChangeTime (s : ℝ) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ n ∧ height n t a i s = 1 ∧
    ∃ δ, 0 < δ ∧ ∀ u ∈ Ioo (s - δ) s, height n t a i u < 1

-- The indices `i ≤ n` with `h_i(s) = 1`.
noncomputable def atOne (s : ℝ) : Finset ℕ := (range (n + 1)).filter fun i => height n t a i s = 1

-- Some index at height `1` has the largest left slope among them.
theorem exists_max_leftSlope (s : ℝ) (h : (atOne n t a s).Nonempty) :
    ((atOne n t a s).filter fun i =>
      ∀ j ∈ atOne n t a s, leftSlope n t a j s ≤ leftSlope n t a i s).Nonempty := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image (atOne n t a s) (fun j => leftSlope n t a j s) h
  exact ⟨i, mem_filter.2 ⟨hi, hmax⟩⟩

/-- **Resident type of interacting trajectories.** The resident type $\varrho(s)$: $0$ for
$s \le 0$; for $s > 0$, among the indices $i \le n$ with $h_i(s) = 1$, the least index with the
largest left slope $v_i(s-)$, and $0$ if no index has height $1$ at $s$.

Source: introduced here, for the resident type of Friedl, Nemkin and Tóbiás (Random Structures &
Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Definition 2.2, Equation (5);
numbering of arXiv:2502.11561v4 (the version read)), which is stated there as
$\arg\max\{v_i(t-) : h_i(t) = 1\}$ for $t > 0$ and $\varrho(0) = 0$, for the trajectories of an
ordered input. -/
noncomputable def residentType (s : ℝ) : ℕ :=
  if s ≤ 0 then 0
  else if h : (atOne n t a s).Nonempty then
    ((atOne n t a s).filter fun i =>
      ∀ j ∈ atOne n t a s, leftSlope n t a j s ≤ leftSlope n t a i s).min'
      (exists_max_leftSlope n t a s h)
  else 0

-- The reduction `v*` of the step from the state `m` if some index reaches `1` from below in it,
-- and `0` otherwise.
noncomputable def changeJump (m : ℕ) : ℝ :=
  match nextTime n t (state n t a m) with
  | some τ' => if IsChangeAt (state n t a m) τ' then vstar (state n t a m) τ' else 0
  | none => 0

/-- **Resident fitness of interacting trajectories.** The resident fitness $f(s)$: the sum, over the
steps of the run up to the last of the states $0, \ldots, 3 n + 2$ whose time is at most $s$, of the
reduction $v^*$ of each step at which some alive index with a positive slope reaches height $1$, and
$0$ for the other steps.

Source: introduced here, for the resident fitness of Friedl, Nemkin and Tóbiás (Random Structures &
Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Definition 2.2, Equation (6);
numbering of arXiv:2502.11561v4 (the version read)), which is stated there as $f(0) = 0$, an upward
jump $\max\{v_i(r-) : h_i(r) = 1\}$ at each resident change time $r$ and constancy in between, for
the trajectories of an ordered input. -/
noncomputable def residentFitness (s : ℝ) : ℝ :=
  ∑ m ∈ range (stateIndex n t a s), changeJump n t a m

/-- **Number of kinks of interacting trajectories.** The number $k_n$ of kinks at resident change
times: the sum, over the resident change times $s$, of the number of indices $i \le n$ with
$h_i(s) > 0$ and $v_i(s-) \ne v_i(s)$, and $0$ if there are infinitely many resident change times.

Source: introduced here, for the number $k_n$ of Friedl, Nemkin and Tóbiás (Random Structures &
Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Equation (8); numbering of
arXiv:2502.11561v4 (the version read)), which is stated there for the trajectories of a
non-degenerate input. -/
noncomputable def kinkCount : ℕ :=
  ∑ᶠ (s : ℝ) (_ : IsResidentChangeTime n t a s),
    ((range (n + 1)).filter fun i =>
      0 < height n t a i s ∧ leftSlope n t a i s ≠ slope n t a i s).card

-- An extinction time of the index `j`: a time `e` after its birth time (`0` for `j = 0`) with
-- `h_j(e) = 0` and `h_j ≠ 0` strictly between them.
def IsExtinctionTime (j : ℕ) (e : ℝ) : Prop :=
  (if j = 0 then 0 else t j) < e ∧ height n t a j e = 0 ∧
    ∀ u ∈ Ioo (if j = 0 then 0 else t j) e, height n t a j u ≠ 0

/-- **Degenerate inputs of interacting trajectories.** The input is degenerate if at least one of
the following holds: three pairwise distinct indices $i, j, k \le n$ have height $1$ at some time
$s > 0$; for some index $j \le n$, an extinction time $e$ of $j$ (a time after its birth time $b_j$,
$0$ for $j = 0$ and $t_j$ otherwise, with $h_j(e) = 0$ and $h_j(u) \ne 0$ for $b_j < u < e$) is a
resident change time or equals a birth time $t_i$, $1 \le i \le n$; some birth time $t_i$,
$1 \le i \le n$, is a resident change time.

Source: introduced here, for degenerate inputs of Friedl, Nemkin and Tóbiás (Random Structures &
Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Definition 2.4; numbering of
arXiv:2502.11561v4 (the version read)), which is stated there for the trajectories of an input as in
Equation (2). -/
def IsDegenerate : Prop :=
  (∃ s, 0 < s ∧ ∃ i j k, i ≤ n ∧ j ≤ n ∧ k ≤ n ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    height n t a i s = 1 ∧ height n t a j s = 1 ∧ height n t a k s = 1) ∨
  (∃ j ≤ n, ∃ e, IsExtinctionTime n t a j e ∧
    (IsResidentChangeTime n t a e ∨ ∃ i, 1 ≤ i ∧ i ≤ n ∧ e = t i)) ∨
  (∃ i, 1 ≤ i ∧ i ≤ n ∧ IsResidentChangeTime n t a (t i))

end Domains.Biology.PopulationGenetics.InteractingTrajectories
