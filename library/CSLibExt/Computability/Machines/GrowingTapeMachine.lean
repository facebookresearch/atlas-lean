/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import CSLibExt.Computability.Languages.ContextSensitive.LBA
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Seq.Defs

/-!
# Non-recurrence through a machine state

A machine grows its finite tape by one blank at each step. A run is maximal,
and may be infinite even if it visits the designated state only finitely often.
We distinguish runs from one word, from all words and from arbitrary configurations.
-/

@[expose] public section

namespace Cslib.Computability

/-- A nondeterministic machine with finite states and alphabet, no accepting or
rejecting states, and a separate blank. Every rule writes a nonblank and moves
one cell to the left or right. The fields alone make sense on infinite types.
We keep both finiteness assumptions because the machine model on the page
requires a finite state space and a finite tape alphabet.

Source: [David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo,
*Restricted Chase Termination: You Want More than Fairness* (arXiv:2505.16551v1,
Section 2, Definitions 4 to 7 and the paragraph “Computability Theory”, Section 4,
Definitions 14 and 17, the appendix, Definition 45, and Section 5, proof of
Lemma 30)][carral2025restrictedchase] (not read; unverified) -/
structure GrowingTapeMachine (Q Γ : Type*) [_states : Finite Q] [_symbols : Finite Γ] where
  /-- The initial state. -/
  start : Q
  /-- The distinct symbols for the two input bits. -/
  bit : Bool ↪ Γ
  /-- Allowed triples of next state, written symbol and direction, indexed by
  the current state and scanned symbol, with `none` for a blank. -/
  transition : Q → Option Γ → Finset (Q × Γ × Turing.Dir)

namespace GrowingTapeMachine

/-- A configuration with a nonempty tape. The tape can have a nonblank last
cell or a symbol after a blank, as allowed in the reduction to chase termination. -/
structure Config (Q Γ : Type*) where
  /-- Current state. -/
  state : Q
  /-- Tape contents, with `none` for each blank. -/
  tape : List (Option Γ)
  /-- Zero-based head position. -/
  pos : Fin tape.length

variable {Q Γ : Type*}

/-- These configurations correspond to `Language.LBAConfig` with the head on
the tape. This identifies the configuration data alone, since linear bounded
automata keep the tape length fixed. -/
def Config.equivInBoundsLBAConfig :
    Config Q Γ ≃ {c : Language.LBAConfig Q Γ // c.head < c.tape.length} where
  toFun x := ⟨⟨x.state, x.tape, x.pos.val⟩, x.pos.isLt⟩
  invFun c := ⟨c.val.state, c.val.tape, ⟨c.val.head, c.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The time indices occupied by state `q`, including time zero if applicable. -/
def visitTimes (q : Q) (r : Stream'.Seq (Config Q Γ)) : Set ℕ :=
  {i | (r.get? i).map Config.state = some q}

/-- By `Nat.frequently_atTop_iff_infinite`, visits to `q` are finite iff `some q`
is absent from CSLib's set of infinitely recurring values of the state sequence
padded with `none` after termination. -/
theorem finite_visitTimes_iff_notMem_infOcc (q : Q) (r : Stream'.Seq (Config Q Γ)) :
    (visitTimes q r).Finite ↔
      some q ∉ ωSequence.infOcc ⟨fun i => (r.get? i).map Config.state⟩ := by
  change _ ↔ ¬ ∃ᶠ i in Filter.atTop, (r.get? i).map Config.state = some q
  rw [Nat.frequently_atTop_iff_infinite, Set.not_infinite]
  rfl

/-- A finite sequence of configurations visits each state only finitely often. -/
theorem finite_visitTimes_of_terminates (q : Q) {r : Stream'.Seq (Config Q Γ)}
    (hr : r.Terminates) : (visitTimes q r).Finite := by
  obtain ⟨k, hk⟩ := hr
  apply (Set.finite_lt_nat k).subset
  intro i hi
  change i < k
  by_contra h
  have hn := r.le_stable (le_of_not_gt h) hk
  simp [visitTimes, hn] at hi

variable [Finite Q] [Finite Γ] (M : GrowingTapeMachine Q Γ)

/-- Start at the first cell with the input bits followed by one blank.
The empty word starts with just that blank. -/
def initial (w : List Bool) : Config Q Γ :=
  ⟨M.start, w.map (fun b => some (M.bit b)) ++ [none], ⟨0, by simp⟩⟩

/-- A successor uses a rule for the scanned symbol, writes at the head, appends
one blank, and moves as directed. A left move from the first cell is disabled. -/
def Next (x y : Config Q Γ) : Prop :=
  ∃ a d, (y.state, a, d) ∈ M.transition x.state (x.tape.get x.pos) ∧
    y.tape = x.tape.set x.pos.val (some a) ++ [none] ∧
    match d with
    | .left => 0 < x.pos.val ∧ y.pos.val + 1 = x.pos.val
    | .right => y.pos.val = x.pos.val + 1

/-- Each step lengthens the tape by one cell, by `List.length_set` and
`List.length_append` applied to its tape update. -/
theorem Next.tape_length {M : GrowingTapeMachine Q Γ} {x y : Config Q Γ} (h : M.Next x y) :
    y.tape.length = x.tape.length + 1 := by
  obtain ⟨_, _, _, e, _⟩ := h
  simp [e]

/-- A run begins at `x`, follows the transition relation and can end only at a
configuration with no successor. `Stream'.Seq` allows finite and infinite runs. -/
def IsRun (x : Config Q Γ) (r : Stream'.Seq (Config Q Γ)) : Prop :=
  r.get? 0 = some x ∧ ∀ i y, r.get? i = some y →
    match r.get? (i + 1) with
    | some z => M.Next y z
    | none => ¬ ∃ z, M.Next y z

/-- Every run from `x`, including every infinite one, visits `q` only finitely often.

Source: [David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo,
*Restricted Chase Termination: You Want More than Fairness* (arXiv:2505.16551v1,
Section 2, Definitions 4 to 7 and the paragraph “Computability Theory”, Section 4,
Definitions 14 and 17, the appendix, Definition 45, and Section 5, proof of
Lemma 30)][carral2025restrictedchase] (not read; unverified) -/
def NonRecurringFrom (q : Q) (x : Config Q Γ) : Prop :=
  ∀ r, M.IsRun x r → (visitTimes q r).Finite

/-- Non-recurrence through `q` on input word `w`.

Source: [David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo,
*Restricted Chase Termination: You Want More than Fairness* (arXiv:2505.16551v1,
Section 2, paragraph “Computability Theory”)][carral2025restrictedchase] (not read; unverified) -/
def NonRecurringOn (q : Q) (w : List Bool) : Prop :=
  M.NonRecurringFrom q (M.initial w)

/-- Non-recurrence through `q` on every binary input word.

Source: [David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo,
*Restricted Chase Termination: You Want More than Fairness* (arXiv:2505.16551v1,
Section 2, paragraph “Computability Theory”)][carral2025restrictedchase] (not read; unverified) -/
def UniversallyNonRecurring (q : Q) : Prop :=
  ∀ w, M.NonRecurringOn q w

/-- Non-recurrence through `q` from every configuration, including configurations
unreachable from any input word.

Source: [David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo,
*Restricted Chase Termination: You Want More than Fairness* (arXiv:2505.16551v1,
Section 2, paragraph “Computability Theory”)][carral2025restrictedchase] (not read; unverified) -/
def RobustlyNonRecurring (q : Q) : Prop :=
  ∀ x, M.NonRecurringFrom q x

end GrowingTapeMachine

end Cslib.Computability
