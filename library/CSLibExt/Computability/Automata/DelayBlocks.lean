/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Language

/-!
# Automata with delay blocks

An automaton with delay blocks (ADB) runs like a nondeterministic finite automaton whose
transitions may output a symbol after a delay, move silently, or let one time unit pass. A
generating run gives each output symbol its delay plus the number of time units passed before it,
and the run generates the list of its output symbols sorted by these times, symbols with equal
times keeping the order in which the run produced them.

## Main definitions

* `ADBLabel Sym`: the label of a step, `eps`, `tick` or an output `out σ t` with delay `t`.
* `AutomatonWithDelayBlocks Loc Sym`: an ADB with locations `Loc` and output symbols `Sym`.
* `AutomatonWithDelayBlocks.IsGeneratingRun`: the label sequences of generating runs.
* `ADBLabel.outputs`, `ADBLabel.outword`: the timed outputs of a label sequence, in run order and
  sorted by time.
* `IsTimedWord`, `untime`: timed words and their untimed words.
* `AutomatonWithDelayBlocks.timedLanguage`, `AutomatonWithDelayBlocks.untimedLanguage`.

## Implementation notes

The transition relation $\delta$ is given by its three parts, for outputs, for $\epsilon$ and for
$\mathit{tick}$; the output part is empty for delays outside the finite set $D$. Sorting by time
is `List.mergeSort`, which is stable (`List.mergeSort_zipIdx`).

## References

* [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
  (§2)][chatterjee2012timedelay]
-/

public section

namespace Cslib.Automata

/-- **Label of a step of an ADB.** A step is an $\epsilon$-move (`eps`), the passage of one time
unit (`tick`), or the output of a symbol `σ` with delay `t` (`out σ t`).

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, pp. 6–7)][chatterjee2012timedelay]. -/
inductive ADBLabel (Sym : Type*) where
  /-- An $\epsilon$-move, with no output. -/
  | eps
  /-- The passage of one time unit. -/
  | tick
  /-- The output of the symbol `σ` with delay `t`. -/
  | out (σ : Sym) (t : ℕ)

/-- **Automaton with delay blocks.** An ADB $\mathcal A = (L, D, \Sigma, \delta, l_s, L_f)$ has a
finite set `Loc` of locations, among them the starting location $l_s$ (`start`) and the accepting
locations $L_f$ (`accepting`), a set `Sym` of output symbols, a finite set $D$ of delays
(`delays`), and a transition relation $\delta$: a move from `l` to a location of
`outTrans l σ t` outputs `σ` with delay `t` (and `outTrans l σ t` is empty when `t ∉ D`), a move
to a location of `epsTrans l` outputs nothing, and a move to a location of `tickTrans l` lets one
time unit pass. The output symbols form a finite set, as on the ATLAS roadmap page *Automata with
delay blocks*; the source does not require it.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, pp. 6–7)][chatterjee2012timedelay]; the ATLAS roadmap page *Automata with delay blocks*, for
the finiteness of the output symbols. -/
structure AutomatonWithDelayBlocks (Loc Sym : Type*) [Finite Loc] [Finite Sym] where
  /-- The finite set $D$ of delays. -/
  delays : Finset ℕ
  /-- The starting location $l_s$. -/
  start : Loc
  /-- The accepting locations $L_f$. -/
  accepting : Set Loc
  /-- The output transitions $\delta(l, \sigma, t)$. -/
  outTrans : Loc → Sym → ℕ → Set Loc
  /-- The $\epsilon$-transitions $\delta(l, \epsilon)$. -/
  epsTrans : Loc → Set Loc
  /-- The tick transitions $\delta(l, \mathit{tick})$. -/
  tickTrans : Loc → Set Loc
  /-- Output transitions use only the delays of $D$. -/
  outTrans_of_not_mem : ∀ l σ t, t ∉ delays → outTrans l σ t = ∅

/-- **Timed word.** A list of pairs of a symbol and a time is a timed word when its times are
nondecreasing: $t_0 \le t_1 \le \cdots \le t_{m-1}$. The empty list is a timed word.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
def IsTimedWord {Sym : Type*} (w : List (Sym × ℕ)) : Prop :=
  w.Pairwise fun a b => a.2 ≤ b.2

/-- **Untimed word.** The untimed word $\sigma_0 \sigma_1 \cdots \sigma_{m-1}$ of the timed word
$(\sigma_0, t_0) \cdots (\sigma_{m-1}, t_{m-1})$.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
def untime {Sym : Type*} (w : List (Sym × ℕ)) : List Sym :=
  w.map Prod.fst

/-- **Unfolding timed words.** `w` is a timed word exactly when its times are nondecreasing.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
theorem isTimedWord_iff {Sym : Type*} (w : List (Sym × ℕ)) :
    IsTimedWord w ↔ w.Pairwise fun a b => a.2 ≤ b.2 := by
  rw [IsTimedWord]

/-- **Unfolding untimed words.** The untimed word of `w` lists the symbols of `w` in order.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
theorem untime_eq_map {Sym : Type*} (w : List (Sym × ℕ)) : untime w = w.map Prod.fst := by
  rw [untime]

namespace ADBLabel

variable {Sym : Type*}

/-- **Timed outputs in run order.** `outputsFrom k αs` lists, in the order of the labels `αs`, the
symbol of each output label `out σ t` with the time `t + k + j`, where `j` is the number of `tick`
labels before it in `αs`; `outputs αs` is `outputsFrom 0 αs`.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, the timestamps, p. 7)][chatterjee2012timedelay]. -/
def outputsFrom : ℕ → List (ADBLabel Sym) → List (Sym × ℕ)
  | _, [] => []
  | k, eps :: αs => outputsFrom k αs
  | k, tick :: αs => outputsFrom (k + 1) αs
  | k, out σ t :: αs => (σ, t + k) :: outputsFrom k αs

/-- **Timed outputs of a label sequence.** The output symbols of the labels `αs`, each with its
delay plus the number of `tick` labels before it, in the order of the labels.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, the timestamps, p. 7)][chatterjee2012timedelay]. -/
def outputs (αs : List (ADBLabel Sym)) : List (Sym × ℕ) :=
  outputsFrom 0 αs

/-- **Generated timed word.** The timed outputs of the labels `αs` sorted by time, symbols with
equal times keeping the order of `outputs αs` (`List.mergeSort` is stable).

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, the function outword, pp. 7–8)][chatterjee2012timedelay]. -/
def outword (αs : List (ADBLabel Sym)) : List (Sym × ℕ) :=
  (outputs αs).mergeSort fun a b => decide (a.2 ≤ b.2)

/-- **Unfolding the timed outputs.** `outputsFrom` on the empty list and on each kind of label.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
theorem outputsFrom_nil (k : ℕ) : outputsFrom (Sym := Sym) k [] = [] := by
  rw [outputsFrom]

/-- **Unfolding the timed outputs.** An $\epsilon$-label outputs nothing.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
theorem outputsFrom_eps (k : ℕ) (αs : List (ADBLabel Sym)) :
    outputsFrom k (eps :: αs) = outputsFrom k αs := by
  rw [outputsFrom]

/-- **Unfolding the timed outputs.** A `tick` label adds one time unit to the later outputs.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
theorem outputsFrom_tick (k : ℕ) (αs : List (ADBLabel Sym)) :
    outputsFrom k (tick :: αs) = outputsFrom (k + 1) αs := by
  rw [outputsFrom]

/-- **Unfolding the timed outputs.** An output label `out σ t` outputs `σ` at time `t + k`.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
theorem outputsFrom_out (k : ℕ) (σ : Sym) (t : ℕ) (αs : List (ADBLabel Sym)) :
    outputsFrom k (out σ t :: αs) = (σ, t + k) :: outputsFrom k αs := by
  rw [outputsFrom]

/-- **Unfolding the timed outputs of a label sequence.** `outputs αs` is `outputsFrom 0 αs`.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, the timestamps, p. 7)][chatterjee2012timedelay]. -/
theorem outputs_eq (αs : List (ADBLabel Sym)) : outputs αs = outputsFrom 0 αs := by
  rw [outputs]

/-- **Unfolding the generated word.** `outword αs` sorts `outputs αs` by time with
`List.mergeSort`.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, pp. 7–8)][chatterjee2012timedelay]. -/
theorem outword_eq (αs : List (ADBLabel Sym)) :
    outword αs = (outputsFrom 0 αs).mergeSort fun a b => decide (a.2 ≤ b.2) := by
  rw [outword, outputs]

/-- **Generated words are timed words.** The times in `outword αs` are nondecreasing; this is
`List.pairwise_mergeSort` for the comparison of times.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, pp. 7–8)][chatterjee2012timedelay]. -/
theorem isTimedWord_outword (αs : List (ADBLabel Sym)) : IsTimedWord (outword αs) := by
  have h := List.pairwise_mergeSort (le := fun a b : Sym × ℕ => decide (a.2 ≤ b.2))
    (fun _ _ _ hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simpa using Nat.le_total a.2 b.2) (outputs αs)
  rw [IsTimedWord, outword]
  exact h.imp fun hab => by simpa using hab

/-- **Generated words rearrange the outputs.** `outword αs` is a permutation of `outputs αs`:
every output symbol appears exactly once, with its time. This is `List.mergeSort_perm` applied to
`outputs αs`.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, pp. 7–8)][chatterjee2012timedelay]. -/
theorem outword_perm (αs : List (ADBLabel Sym)) : (outword αs).Perm (outputs αs) := by
  rw [outword]
  exact List.mergeSort_perm _ _

end ADBLabel

namespace AutomatonWithDelayBlocks

variable {Loc Sym : Type*} [Finite Loc] [Finite Sym]

/-- **One step of an ADB.** `A.Step l α l'`: the transition relation allows a move from `l` to
`l'` with the label `α`.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, pp. 6–7)][chatterjee2012timedelay]. -/
def Step (A : AutomatonWithDelayBlocks Loc Sym) : Loc → ADBLabel Sym → Loc → Prop
  | l, .eps, l' => l' ∈ A.epsTrans l
  | l, .tick, l' => l' ∈ A.tickTrans l
  | l, .out σ t, l' => l' ∈ A.outTrans l σ t

/-- **Path of an ADB.** `A.Path l αs l'`: a sequence of steps with the labels `αs` leads from `l`
to `l'`; the empty sequence leads from each location to itself.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
def Path (A : AutomatonWithDelayBlocks Loc Sym) : Loc → List (ADBLabel Sym) → Loc → Prop
  | l, [], l' => l = l'
  | l, α :: αs, l' => ∃ l₁, A.Step l α l₁ ∧ A.Path l₁ αs l'

/-- **Generating run.** A label sequence `αs` is the label sequence of a generating run of `A`
when a path with these labels leads from the starting location to an accepting location; the
empty sequence qualifies when the starting location accepts.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
def IsGeneratingRun (A : AutomatonWithDelayBlocks Loc Sym) (αs : List (ADBLabel Sym)) : Prop :=
  ∃ l, A.Path A.start αs l ∧ l ∈ A.accepting

/-- **Timed language.** The timed words that `A` generates: those of the form `outword αs` for the
labels `αs` of a generating run.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 8)][chatterjee2012timedelay]. -/
def timedLanguage (A : AutomatonWithDelayBlocks Loc Sym) : Set (List (Sym × ℕ)) :=
  {w | ∃ αs, A.IsGeneratingRun αs ∧ ADBLabel.outword αs = w}

/-- **Untimed language.** The untimed words of the timed words that `A` generates.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 8)][chatterjee2012timedelay]. -/
def untimedLanguage (A : AutomatonWithDelayBlocks Loc Sym) : Language Sym :=
  {u | ∃ w ∈ A.timedLanguage, untime w = u}

/-- **Unfolding steps.** An $\epsilon$-step, a tick step and an output step follow the matching
part of the transition relation.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, pp. 6–7)][chatterjee2012timedelay]. -/
theorem step_iff (A : AutomatonWithDelayBlocks Loc Sym) (l l' : Loc) (α : ADBLabel Sym) :
    A.Step l α l' ↔ match α with
      | .eps => l' ∈ A.epsTrans l
      | .tick => l' ∈ A.tickTrans l
      | .out σ t => l' ∈ A.outTrans l σ t := by
  cases α <;> rw [Step]

/-- **Unfolding paths.** The empty path leads from `l` to `l'` exactly when `l = l'`.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
theorem path_nil (A : AutomatonWithDelayBlocks Loc Sym) (l l' : Loc) :
    A.Path l [] l' ↔ l = l' := by
  rw [Path]

/-- **Unfolding paths.** A path with labels `α :: αs` is a step with label `α` followed by a path
with labels `αs`.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
theorem path_cons (A : AutomatonWithDelayBlocks Loc Sym) (l l' : Loc) (α : ADBLabel Sym)
    (αs : List (ADBLabel Sym)) :
    A.Path l (α :: αs) l' ↔ ∃ l₁, A.Step l α l₁ ∧ A.Path l₁ αs l' := by
  rw [Path]

/-- **Unfolding generating runs.** `αs` labels a generating run of `A` exactly when a path with
these labels leads from the starting location to an accepting one.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 7)][chatterjee2012timedelay]. -/
theorem isGeneratingRun_iff (A : AutomatonWithDelayBlocks Loc Sym) (αs : List (ADBLabel Sym)) :
    A.IsGeneratingRun αs ↔ ∃ l, A.Path A.start αs l ∧ l ∈ A.accepting := by
  rw [IsGeneratingRun]

/-- **Unfolding the timed language.** `w` is generated by `A` exactly when it is `outword αs`
for the labels `αs` of a generating run.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 8)][chatterjee2012timedelay]. -/
theorem mem_timedLanguage_iff (A : AutomatonWithDelayBlocks Loc Sym) (w : List (Sym × ℕ)) :
    w ∈ A.timedLanguage ↔ ∃ αs, A.IsGeneratingRun αs ∧ ADBLabel.outword αs = w := by
  rw [timedLanguage, Set.mem_ofPred_eq]

/-- **Unfolding the untimed language.** `u` is in the untimed language of `A` exactly when it is
the untimed word of a timed word that `A` generates.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 8)][chatterjee2012timedelay]. -/
theorem mem_untimedLanguage_iff (A : AutomatonWithDelayBlocks Loc Sym) (u : List Sym) :
    u ∈ A.untimedLanguage ↔ ∃ w ∈ A.timedLanguage, untime w = u := by
  rw [untimedLanguage]
  rfl

/-- **Generated words are timed words.** Every word of the timed language of `A` is a timed word.

Source: [K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*
(§2, p. 8)][chatterjee2012timedelay]. -/
theorem isTimedWord_of_mem_timedLanguage (A : AutomatonWithDelayBlocks Loc Sym)
    {w : List (Sym × ℕ)} (hw : w ∈ A.timedLanguage) : IsTimedWord w := by
  obtain ⟨αs, -, rfl⟩ := (A.mem_timedLanguage_iff w).mp hw
  exact ADBLabel.isTimedWord_outword αs

end AutomatonWithDelayBlocks

end Cslib.Automata
