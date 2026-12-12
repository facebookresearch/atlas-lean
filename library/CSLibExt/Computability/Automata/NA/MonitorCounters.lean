/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.Nth

/-!
# Automata with monitor counters

A transition issues one command per counter, without inspecting its integer
value. A start sets an inactive counter to zero; a stop reports its value and
makes it inactive. A report is attributed to the original start position, not
the position of the stop. Accepting runs use infinitely many starts and finish
every started counter. The definitions do not assert a translation complexity
bound or an emptiness algorithm.

Source: Chatterjee, Henzinger and Otop, [§§3.1 and 4.1](https://arxiv.org/abs/1604.06764v4).
-/

@[expose] public section

namespace Cslib.Automata.MonitorCounters

variable {q a n : Nat}

/-- A counter command starts, stops, or adds a signed integer. -/
inductive Command where
  | start
  | stop
  | add (amount : Int)
  deriving DecidableEq

/-- The next cell, or failure for a start on an active cell or a stop on an inactive cell.
An addition to an inactive cell leaves it inactive. -/
def Command.next : Command → Option Int → Option (Option Int)
  | .start, none => some (some 0)
  | .start, some _ => none
  | .stop, none => none
  | .stop, some _ => some none
  | .add k, v => some (v.map fun x => x + k)

/-- The `n` simultaneous commands carried by an edge. -/
abbrev Commands (n : Nat) := Fin n → Command

/-- A finite transition stores source, letter, commands and target. -/
abbrev Edge (q a n : Nat) := Fin q × (Fin a × Commands n) × Fin q

/-- Finite control, alphabet and transition data for `n` monitor counters.
Each transition can start at most one counter. -/
structure Automaton (q a n : Nat) where
  /-- The permitted initial states. -/
  initial : List (Fin q)
  /-- The designated accepting states. -/
  accepting : List (Fin q)
  /-- The list of transitions, independent of the counter values. -/
  edges : List (Edge q a n)
  /-- Two counters started by one edge must be the same counter. -/
  oneStart : ∀ e ∈ edges, ∀ i j, e.2.1.2 i = .start → e.2.1.2 j = .start → i = j

/-- Forget the cells and use the stock nondeterministic automaton with
letter–command-vector labels. -/
def Automaton.toControl (A : Automaton q a n) : NA.FinAcc (Fin q) (Fin a × Commands n) where
  Tr p label r := (p, label, r) ∈ A.edges
  start := {p | p ∈ A.initial}
  accept := {p | p ∈ A.accepting}

/-- There is a single initial state, and each state and input letter has exactly
one target and command vector. Determinism here includes totality. -/
def Automaton.Deterministic (A : Automaton q a n) : Prop :=
  (∃! p, p ∈ A.initial) ∧
    ∀ p l, ∃! next : Fin q × Commands n, (p, (l, next.2), next.1) ∈ A.edges

/-- A run over an infinite word records a state and a vector of cells before
reading each letter, and the commands at that letter. The first state is initial,
and each step follows an edge labeled by the letter and those commands. Initially
each cell is inactive, and all cell transitions are legal. -/
structure Run (A : Automaton q a n) (w : Nat → Fin a) where
  /-- The finite control state before each input letter. -/
  state : Nat → Fin q
  /-- The commands on the transition reading the corresponding letter. -/
  cmd : Nat → Commands n
  /-- The cell values before each input letter; `none` denotes inactivity. -/
  cell : Nat → Fin n → Option Int
  /-- The letter and command trace follows the finite control edges. -/
  control : A.toControl.toNA.Run (fun i => (w i, cmd i)) state
  /-- All counters start inactive. -/
  initialCells : ∀ j, cell 0 j = none
  /-- Each simultaneous update uses the cells before the edge and yields the next cells. -/
  stepCells : ∀ i j, (cmd i j).next (cell i j) = some (cell (i + 1) j)

namespace Run

variable {A : Automaton q a n} {w : Nat → Fin a} (r : Run A w)

/-- The positions whose transition starts a counter. -/
def Starts (r : Run A w) (i : Nat) : Prop := ∃ j, r.cmd i j = .start

/-- Some accepting state occurs infinitely often, some counter starts infinitely
often, and each start has a strictly later stop of that same counter. -/
def Accepting : Prop :=
  (∃ p ∈ A.accepting, ∃ᶠ i in Filter.atTop, r.state i = p) ∧
  (∃ j, ∃ᶠ i in Filter.atTop, r.cmd i j = .start) ∧
  ∀ i j, r.cmd i j = .start → ∃ k > i, r.cmd k j = .stop

/-- At start position `i`, report the value of its counter just before the first
subsequent stop of that counter. Positions without a start report nothing. -/
def Reports (i : Nat) (v : Int) : Prop :=
  ∃ j k, r.cmd i j = .start ∧ i < k ∧ r.cmd k j = .stop ∧
    (∀ l, i < l → l < k → r.cmd l j ≠ .stop) ∧ r.cell k j = some v

/-- A run starts at most one counter at each input position. -/
theorem start_unique {i : Nat} {j k : Fin n} (hj : r.cmd i j = .start)
    (hk : r.cmd i k = .start) : j = k :=
  A.oneStart (r.state i, (w i, r.cmd i), r.state (i + 1)) (r.control.trans i) j k hj hk

/-- Reports are unambiguous, because the started counter and its first stop are unique. -/
theorem reports_unique {i : Nat} {v v' : Int} (hv : r.Reports i v)
    (hv' : r.Reports i v') : v = v' := by
  obtain ⟨j, k, hj, hik, hstop, hmin, hval⟩ := hv
  obtain ⟨j', k', hj', hik', hstop', hmin', hval'⟩ := hv'
  have hidx := r.start_unique hj hj'
  subst j'
  have hpos : k = k' := by
    rcases lt_trichotomy k k' with h | h | h
    · exact (hmin' k hik h hstop).elim
    · exact h
    · exact (hmin k' hik' h hstop').elim
  subst k'
  exact Option.some.inj (hval.symm.trans hval')

/-- Every start of an accepting run has a report. -/
theorem exists_report {i : Nat} (h : r.Accepting) (hs : r.Starts i) : ∃ v, r.Reports i v := by
  classical
  obtain ⟨j, hj⟩ := hs
  have hex : ∃ k, i < k ∧ r.cmd k j = .stop := h.2.2 i j hj
  let k := Nat.find hex
  have hk : i < k ∧ r.cmd k j = .stop := Nat.find_spec hex
  have hmin : ∀ l, i < l → l < k → r.cmd l j ≠ .stop := by
    intro l hil hl hstop
    exact (Nat.find_min hex hl) ⟨hil, hstop⟩
  have hstep := r.stepCells k j
  rw [hk.2] at hstep
  cases hv : r.cell k j with
  | none => simp [hv, Command.next] at hstep
  | some v => exact ⟨v, j, k, hj, hk.1, hk.2, hmin, hv⟩

/-- In an accepting run, the starting positions form an infinite set. -/
theorem starts_infinite (h : r.Accepting) : (Set.ofPred r.Starts).Infinite := by
  obtain ⟨j, hj⟩ := h.2.1
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨i, hi, hj⟩ := Filter.frequently_atTop.1 hj (b + 1)
  exact ⟨i, ⟨j, hj⟩, Nat.lt_of_succ_le hi⟩

/-- The `k`th integer report of an accepting run, in ascending order of start
positions. This skips transitions that do not start any counter. -/
noncomputable def output (h : r.Accepting) (k : Nat) : Int :=
  Classical.choose (r.exists_report h (Nat.nth_mem_of_infinite (r.starts_infinite h) k))

/-- The output at index `k` reports exactly the value of the `k`th start. -/
theorem reports_output (h : r.Accepting) (k : Nat) :
    r.Reports (Nat.nth r.Starts k) (r.output h k) :=
  Classical.choose_spec (r.exists_report h (Nat.nth_mem_of_infinite (r.starts_infinite h) k))

end Run

/-- Evaluate accepted runs with a value function on infinite integer sequences.
The word value is the infimum of those run values, or positive infinity if no
run accepts. The function can be chosen separately from the finite automaton. -/
noncomputable def Automaton.value (A : Automaton q a n) (f : (Nat → Int) → EReal)
    (w : Nat → Fin a) : EReal :=
  sInf {v | ∃ (r : Run A w) (h : r.Accepting), f (r.output h) = v}

/-- A word without any accepting run has value positive infinity. -/
theorem Automaton.value_of_no_run (A : Automaton q a n) (f : (Nat → Int) → EReal)
    (w : Nat → Fin a) (h : ∀ r : Run A w, ¬r.Accepting) : A.value f w = ⊤ := by
  have he : {v | ∃ (r : Run A w) (hr : r.Accepting), f (r.output hr) = v} = ∅ := by
    ext v
    simp [h]
  simp [Automaton.value, he]

/-- The threshold problem asks for some infinite word of value at most the
threshold. In particular this accepts a word at its infimum even if no run
attains that infimum. -/
def Automaton.ThresholdNonempty (A : Automaton q a n) (f : (Nat → Int) → EReal)
    (bound : ℚ) : Prop := ∃ w, A.value f w ≤ ((bound : ℝ) : EReal)

end Cslib.Automata.MonitorCounters
