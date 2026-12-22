/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Hybrid.ClosedInvariantExecution
public import Mathlib.Data.EReal.Basic

/-!
# Rectangular and initialized rectangular automata

A rectangular automaton gives each variable, at each location and at each edge, intervals with
rational or infinite endpoints: its initial values, its invariant, its rates, its guard and its
reset target. The products of these intervals over the variables are the rectangles of a
closed-invariant hybrid automaton, whose time steps solve a rectangular differential inclusion
and whose jumps keep the variables that their edge does not reset. A rectangular automaton is
initialized when every edge resets each variable whose rate interval changes along it. Timed
automata and stopwatches are particular patterns of rates and resets.

## References

* T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya,
  *What's Decidable About Hybrid Automata?*, UC Berkeley Memorandum UCB/ERL M98/22,
  §2 (rectangular regions, rectangular automata, initialization) and §3.1 (deterministic jumps,
  timed automata, stopwatches) (not read; unverified).
-/

@[expose] public section

namespace ControlTheory.Hybrid

open Set

/-- **Interval with rational or infinite endpoints.** A set $I$ of real numbers is such an
interval when it has a lower endpoint $a$, rational or $-\infty$, and an upper endpoint $b$,
rational or $+\infty$, such that $I$ contains every real $x$ with $a < x < b$ and every element
$x$ of $I$ satisfies $a \le x \le b$. Each finite endpoint may or may not belong to $I$, so $I$
may be open, closed or half-open, and bounded or unbounded on either side. The definition
includes the empty set (take $a = b = 0$) and each single point $\{q\}$ with $q$ rational
(take $a = b = q$).

Source: T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya, *What's Decidable About Hybrid
Automata?*, UC Berkeley Memorandum UCB/ERL M98/22, §2 (rectangular regions)
(not read; unverified). -/
def IsRatInterval (I : Set ℝ) : Prop :=
  ∃ a b : EReal, (a = ⊥ ∨ ∃ q : ℚ, a = ((q : ℝ) : EReal)) ∧
    (b = ⊤ ∨ ∃ q : ℚ, b = ((q : ℝ) : EReal)) ∧
    ((↑) : ℝ → EReal) ⁻¹' Ioo a b ⊆ I ∧ I ⊆ ((↑) : ℝ → EReal) ⁻¹' Icc a b

/-- **Rectangular automaton.** A rectangular automaton with a finite set $L$ of locations, a
finite set $E$ of named edges and real variables $x_1, \dots, x_n$ consists of:

- for each location $\ell$ and each variable $x_i$, three intervals with rational or infinite
  endpoints (`ControlTheory.Hybrid.IsRatInterval`): the initial values $\mathrm{Init}(\ell)_i$,
  the values $\mathrm{Inv}(\ell)_i$ allowed while the automaton dwells at $\ell$, and the rates
  $\mathrm{Flow}(\ell)_i$, which also form a closed subset of $\mathbb{R}$, that is, a closed
  interval $[a_i, b_i]$ with $a_i$ rational or $-\infty$ and $b_i$ rational or $+\infty$ (an
  infinite endpoint is not a real number, so it is not a rate, and the interval may be
  empty);
- for each edge $e$, a source location $s(e)$, a target location $t(e)$, the finite set $U(e)$
  of variables that $e$ resets and, for each variable $x_i$, two intervals with rational or
  infinite endpoints: the pre-jump values $\mathrm{Guard}(e)_i$ that enable $e$ and the
  post-jump values $\mathrm{Target}(e)_i$.

Unlike the cited source, which allows open, half-open and closed rate intervals alike
(not read; unverified), this definition requires closed rate intervals; it also omits the
source's observation labels (not read; unverified).

Distinct edges may have the same source and target. The products over the variables of these
intervals are the rectangles of its hybrid automaton
(`ControlTheory.Hybrid.RectangularAutomaton.toClosedInvariantAutomaton`): the initial regions
$\prod_i \mathrm{Init}(\ell)_i$, the invariants $\prod_i \mathrm{Inv}(\ell)_i$, the flow
rectangles $\prod_i [a_i, b_i]$, the guards $\prod_i \mathrm{Guard}(e)_i$ and the reset
targets $\prod_i \mathrm{Target}(e)_i$.

Source: T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya, *What's Decidable About Hybrid
Automata?*, UC Berkeley Memorandum UCB/ERL M98/22, §2 (rectangular automata)
(not read; unverified). -/
structure RectangularAutomaton (L E : Type*) (n : ℕ) [Finite L] [Finite E] where
  /-- The interval of initial values of each variable at each location. -/
  initial : L → Fin n → Set ℝ
  /-- The interval of values of each variable allowed while dwelling at each location. -/
  invariant : L → Fin n → Set ℝ
  /-- The closed interval of rates of each variable at each location. -/
  flow : L → Fin n → Set ℝ
  /-- The source location of each edge. -/
  source : E → L
  /-- The target location of each edge. -/
  target : E → L
  /-- The interval of pre-jump values of each variable that enable each edge. -/
  guard : E → Fin n → Set ℝ
  /-- The variables that each edge resets. -/
  resets : E → Finset (Fin n)
  /-- The interval of post-jump values of each variable for each edge. -/
  resetTarget : E → Fin n → Set ℝ
  /-- Each interval of initial values has rational or infinite endpoints. -/
  isRatInterval_initial : ∀ l i, IsRatInterval (initial l i)
  /-- Each invariant interval has rational or infinite endpoints. -/
  isRatInterval_invariant : ∀ l i, IsRatInterval (invariant l i)
  /-- Each interval of rates has rational or infinite endpoints. -/
  isRatInterval_flow : ∀ l i, IsRatInterval (flow l i)
  /-- Each interval of rates is closed. -/
  isClosed_flow : ∀ l i, IsClosed (flow l i)
  /-- Each guard interval has rational or infinite endpoints. -/
  isRatInterval_guard : ∀ e i, IsRatInterval (guard e i)
  /-- Each reset-target interval has rational or infinite endpoints. -/
  isRatInterval_resetTarget : ∀ e i, IsRatInterval (resetTarget e i)

namespace RectangularAutomaton

variable {L E : Type*} {n : ℕ} [Finite L] [Finite E] (A : RectangularAutomaton L E n)

/-- **The hybrid automaton of a rectangular automaton.** The closed-invariant hybrid automaton
(`ControlTheory.Hybrid.ClosedInvariantAutomaton`) whose data are the rectangles of the
rectangular automaton $A$:

- its initial states are the pairs $(\ell, x)$ with $x_i \in \mathrm{Init}(\ell)_i$ for every
  $i$;
- the invariant of a location $\ell$ is the rectangle $\prod_i \mathrm{Inv}(\ell)_i$;
- the permitted velocities at $\ell$ form the rectangle $\prod_i \mathrm{Flow}(\ell)_i$ at every
  point, so a time step at $\ell$ solves the differential inclusion
  $\dot x \in \prod_i [a_i, b_i]$;
- each edge $e$ keeps its source and target, and its guard is the rectangle
  $\prod_i \mathrm{Guard}(e)_i$;
- the reset of $e$ at a pre-jump point $x$ is the set of points $y$ of the reset target
  $\prod_i \mathrm{Target}(e)_i$ with $y_i = x_i$ for every variable $x_i$ that $e$ does not
  reset. Such a variable keeps its value, which must also lie in $\mathrm{Target}(e)_i$. -/
def toClosedInvariantAutomaton : ClosedInvariantAutomaton L E n where
  initial := {s | ∀ i, s.2 i ∈ A.initial s.1 i}
  invariant l := {x | ∀ i, x i ∈ A.invariant l i}
  flow l _ := {v | ∀ i, v i ∈ A.flow l i}
  source := A.source
  target := A.target
  guard e := {x | ∀ i, x i ∈ A.guard e i}
  reset e x := {y | (∀ i, y i ∈ A.resetTarget e i) ∧ ∀ i ∉ A.resets e, y i = x i}

/-- **Initialized rectangular automaton.** A rectangular automaton is initialized when every
edge $e$ resets each variable whose interval of rates changes along $e$: for every variable
$x_i$, if $\mathrm{Flow}(s(e))_i \ne \mathrm{Flow}(t(e))_i$ as sets of rates, then
$i \in U(e)$.

Source: T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya, *What's Decidable About Hybrid
Automata?*, UC Berkeley Memorandum UCB/ERL M98/22, §2 (initialization)
(not read; unverified). -/
def IsInitialized : Prop :=
  ∀ e i, A.flow (A.source e) i ≠ A.flow (A.target e) i → i ∈ A.resets e

/-- **Timed automaton.** A rectangular automaton is a timed automaton when every variable has
rate exactly $1$ at every location, $\mathrm{Flow}(\ell)_i = \{1\}$, and its jumps are
deterministic: every initial region $\prod_i \mathrm{Init}(\ell)_i$ is empty or a single point,
and every edge $e$ assigns a single rational value $q$ to each variable $x_i$ that it resets,
$\mathrm{Target}(e)_i = \{q\}$ for each $i \in U(e)$. The value $q$ need not be $0$. Guards,
invariants and the target intervals of the variables that are not reset are not restricted
further.

Source: T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya, *What's Decidable About Hybrid
Automata?*, UC Berkeley Memorandum UCB/ERL M98/22, §3.1 (deterministic jumps, timed automata)
(not read; unverified). -/
def IsTimed : Prop :=
  (∀ l i, A.flow l i = {1}) ∧
    (∀ l, {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ A.initial l i}.Subsingleton) ∧
    ∀ e, ∀ i ∈ A.resets e, ∃ q : ℚ, A.resetTarget e i = {(q : ℝ)}

/-- **Stopwatch.** A variable $x_i$ of a rectangular automaton is a stopwatch when its rate is
fixed at each location to $0$ or to $1$: $\mathrm{Flow}(\ell)_i = \{0\}$ or
$\mathrm{Flow}(\ell)_i = \{1\}$ for every location $\ell$. A location whose interval of rates
for $x_i$ is $[0, 1]$, which lets the rate vary in time, does not meet this condition.

Source: T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya, *What's Decidable About Hybrid
Automata?*, UC Berkeley Memorandum UCB/ERL M98/22, §3.1 (stopwatches) (not read; unverified). -/
def IsStopwatch (i : Fin n) : Prop :=
  ∀ l, A.flow l i = {0} ∨ A.flow l i = {1}

end RectangularAutomaton

end ControlTheory.Hybrid
