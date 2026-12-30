/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Timed.TimedAutomaton
public import Mathlib.Data.Fintype.Option
public import Mathlib.Logic.Function.Const
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Partition.Finpartition

/-!
# Execution-time opacity control of timed automata

A run records the visited locations and the absolute times of its edge labels. An observer
sees just the duration at termination. The strategy emptiness problem asks whether the set
of strategies making the two duration sets equal is empty, not for a decision procedure.
-/

@[expose] public section

namespace WantedExt.ComputerScience.ExecutionTimeOpacityControl

open Cslib.Timed TimedAutomaton

-- Equality is `ClockConstraint.eq`, a conjunction of weak bounds. `tt` is the empty one.
inductive Conjunctive {Clock : Type*} : ClockConstraint Clock → Prop where
  | tt : Conjunctive .tt
  | lt (x : Clock) (n : ℤ) : Conjunctive (.lt x n)
  | le (x : Clock) (n : ℤ) : Conjunctive (.le x n)
  | ge (x : Clock) (n : ℤ) : Conjunctive (.ge x n)
  | gt (x : Clock) (n : ℤ) : Conjunctive (.gt x n)
  | and {g h} : Conjunctive g → Conjunctive h → Conjunctive (.and g h)

structure Automaton (Loc Act Clock : Type*) [Finite Loc] [Finite Act] [Finite Clock]
    [DecidableEq Clock] where
  system : TimedAutomaton Loc (Option Act) Clock
  uniqueStart : ∃ q, system.initial = {q}
  secret : Loc
  finals : Set Loc
  secret_not_final : secret ∉ finals
  controllable : Set Act
  finiteEdges : Set.Finite {e : Loc × Option Act × ClockConstraint Clock × Set Clock × Loc |
    let (q, a, g, r, p) := e
    system.Trans q a g r p}
  invariant_conj : ∀ q, Conjunctive (system.invariant q)
  guard_conj : ∀ {q a g r p}, system.Trans q a g r p → Conjunctive g
  sink : ∀ {q a g r p}, system.Trans q a g r p → q ∉ finals

variable {Loc Act Clock : Type*} [Finite Loc] [Finite Act] [Finite Clock] [DecidableEq Clock]
  (A : Automaton Loc Act Clock)

abbrev Strategy := NNReal → Set A.controllable

def Delay (d : NNReal) (c c' : Config Loc Clock) : Prop :=
  A.system.Delay d c c' ∧ (c.1 ∈ A.finals → d = 0)

-- The indices are the current configuration, elapsed time, visited locations and event log.
inductive Run : Config Loc Clock → NNReal → Set Loc → List (NNReal × Option Act) → Prop where
  | start {c} : A.system.IsInitial c → Run c 0 {c.1} []
  | step {c c' c'' t seen events d a} :
      Run c t seen events → Delay A d c c' → A.system.Step a c' c'' →
      Run c'' (t + d) (insert c''.1 seen) (events ++ [(t + d, a)])

def Compatible (σ : Strategy A) (events : List (NNReal × Option Act)) : Prop :=
  ∀ t label, (t, label) ∈ events → label ∈ some '' (A.controllableᶜ ∪ Subtype.val '' σ t)

-- `none` in the strategy slot means no control; `none` in the event log means silence.
structure Semantics where
  durations : Option (Strategy A) → Bool → Set NNReal
  fullyOpaque : Option (Strategy A) → Prop
  finitelyVarying : Strategy A → Prop
  strategyEmpty : Prop
  durations_eq (s) (isPrivate) : durations s isPrivate =
    {t | ∃ c seen events, Run A c t seen events ∧ c.1 ∈ A.finals ∧
      (A.secret ∈ seen ↔ isPrivate = true) ∧ ∀ σ ∈ s, Compatible A σ events}
  fullyOpaque_iff (s) : fullyOpaque s ↔ durations s true = durations s false
  finitelyVarying_iff (σ) : finitelyVarying σ ↔
    ∀ a b : NNReal, ∃ P : Finpartition (Set.Icc a b),
      ∀ I ∈ P.parts, I.OrdConnected ∧ Function.IsConstOn σ I
  strategyEmpty_iff : strategyEmpty ↔ ¬ ∃ σ, fullyOpaque (some σ)

/-- **Execution-time opacity control of timed automata.** Specify the duration sets, full
opacity, finite variation and strategy emptiness for a timed automaton with finite locations,
actions, clocks and edges, one initial location, a private location and urgent final sinks
excluding the private location. Guards and invariants conjoin single-clock comparisons with
integers. The representation supplies decidable clock equality and, for each clock, a natural
upper bound on all constants tested against it. Finite runs start with valid zero clocks.
During each nonnegative real delay all clocks advance at unit rate and the invariant holds
throughout. An edge whose guard holds then resets the designated clocks to zero and enters
a valid state. A run ending at a final location is private if it visits the private location,
including at the start, and public otherwise. Its duration is the sum of the delays.

Without control all labels, including silence, are allowed. A strategy assigns each absolute
nonnegative real time a subset of the controllable actions. A compatible run takes only
uncontrollable actions or actions enabled at the edge time; silence belongs to neither set.
Full opacity means equality of private and public duration sets, restricted under control to
compatible runs. Finite variation means that every closed bounded time interval admits a finite
partition into intervals of constancy. Emptiness asks whether no strategy gives full opacity,
without imposing finite variation.

Source: [É. André, M. Duflot, L. Laversa and E. Lefaucheux, *Execution-time opacity control
for timed automata* (Definitions 1–2 and 5–8, Assumption 1 and §3,
strategy emptiness problem)][andre2026executionTimeOpacity] (not read; unverified). -/
def_wanted executionTimeOpacityControl : Semantics A

end WantedExt.ComputerScience.ExecutionTimeOpacityControl
