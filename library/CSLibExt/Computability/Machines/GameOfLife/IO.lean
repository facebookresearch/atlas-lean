/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GameOfLife.Locality
public import Mathlib.Logic.Function.Iterate

/-!
# Game of Life with checked input and output ports

A modifier bounds the influence area, checks output sites after an ordinary update,
then deletes outgoing cells and inserts incoming cells. Runs require every finite prefix
to exist; they do not impose a finiteness condition on configurations or component families.

## References

* [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*
  (`gol_io_stepScript.sml`)][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife

/-- An input/output interface for one ordinary Game of Life update.

Source: [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*
(`gol_io_stepScript.sml`), `modifier`][myreenCarneiro2025GolFormalization]. -/
structure Modifier where
  area : State
  deletions : State
  insertions : State
  assertArea : State
  assertContent : State

/-- Deleted and checked sites lie in the component area, and checked live sites lie in
the checked region. Insertions need not lie in the component area. -/
def Modifier.WellFormed (m : Modifier) : Prop :=
  m.deletions ⊆ m.area ∧ m.assertArea ⊆ m.area ∧ m.assertContent ⊆ m.assertArea

/-- One update with bounded influence, checked outputs, and replacement of port cells. -/
def ioStep (m : Modifier) (s t : State) : Prop :=
  influence s ⊆ m.area ∧ step s ∩ m.assertArea = m.assertContent ∧
    t = m.insertions ∪ (step s \ m.deletions)

/-- A time-dependent input/output interface. -/
abbrev Modifiers := ℕ → Modifier

/-- A finite execution starting at absolute generation `n`.

Source: [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*,
`io_steps_def`][myreenCarneiro2025GolFormalization]. -/
def ioSteps : ℕ → Modifiers → ℕ → State → State → Prop
  | 0, _, _, s, t => s = t
  | k + 1, c, n, s, t => ∃ u, ioStep (c n) s u ∧ ioSteps k c (n + 1) u t

@[simp] theorem ioSteps_zero (c : Modifiers) (n : ℕ) (s t : State) :
    ioSteps 0 c n s t ↔ s = t := Iff.rfl

@[simp] theorem ioSteps_succ (k : ℕ) (c : Modifiers) (n : ℕ) (s t : State) :
    ioSteps (k + 1) c n s t ↔ ∃ u, ioStep (c n) s u ∧ ioSteps k c (n + 1) u t := Iff.rfl

/-- All finite prefixes can execute, starting at generation zero. -/
def Run (c : Modifiers) (s : State) : Prop := ∀ k, ∃ t, ioSteps k c 0 s t

/-- A valid one-step interface determines its next state uniquely. -/
theorem ioStep_deterministic {m : Modifier} {s t u : State}
    (ht : ioStep m s t) (hu : ioStep m s u) : t = u := ht.2.2.trans hu.2.2.symm

/-- A valid finite execution determines its final state uniquely. -/
theorem ioSteps_deterministic (k : ℕ) {c : Modifiers} {n : ℕ} {s t u : State}
    (ht : ioSteps k c n s t) (hu : ioSteps k c n s u) : t = u := by
  induction k generalizing n s t u with
  | zero => exact ht.symm.trans hu
  | succ k ih =>
    obtain ⟨v, hv, hvt⟩ := ht
    obtain ⟨w, hw, hwu⟩ := hu
    have h := ioStep_deterministic hv hw
    subst w
    exact ih hvt hwu

/-- Pointwise inclusion of execution relations transfers every finite execution. -/
theorem ioSteps_mono {c d : Modifiers}
    (h : ∀ n s t, ioStep (c n) s t → ioStep (d n) s t)
    (k : ℕ) {n : ℕ} {s t : State} (hrun : ioSteps k c n s t) :
    ioSteps k d n s t := by
  induction k generalizing n s with
  | zero => exact hrun
  | succ k ih =>
    obtain ⟨u, hu, hut⟩ := hrun
    exact ⟨u, h n s u hu, ih hut⟩

theorem Run.mono {c d : Modifiers} {s : State} (hrun : Run c s)
    (h : ∀ n s t, ioStep (c n) s t → ioStep (d n) s t) : Run d s := by
  intro k
  obtain ⟨t, ht⟩ := hrun k
  exact ⟨t, ioSteps_mono h k ht⟩

/-- Remove port replacement and allow the whole plane, retaining all output checks. -/
def Modifier.clear (m : Modifier) : Modifier :=
  { m with area := Set.univ, deletions := ∅, insertions := ∅ }

/-- Matching insertion and deletion checks let a port be interpreted internally. -/
def Modifier.CanClear (m : Modifier) : Prop :=
  m.deletions = m.assertArea ∧ m.assertContent = m.insertions

/-- Without replacement, the interface is an ordinary update with output checks. -/
theorem ioStep_clear_iff (m : Modifier) (s t : State) :
    ioStep m.clear s t ↔ t = step s ∧ step s ∩ m.assertArea = m.assertContent := by
  simp only [ioStep, Modifier.clear, Set.subset_univ, Set.sdiff_empty,
    Set.empty_union, true_and]
  exact and_comm

/-- Matching ports can be removed without changing the execution's next state.

Source: [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*,
`io_steps_clear_mods`][myreenCarneiro2025GolFormalization]. -/
theorem ioStep_clear {m : Modifier} {s t : State} (h : ioStep m s t)
    (hc : m.CanClear) : ioStep m.clear s t := by
  classical
  apply (ioStep_clear_iff m s t).mpr
  refine ⟨?_, h.2.1⟩
  rw [h.2.2, ← hc.2, ← h.2.1, hc.1]
  ext p
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
  by_cases hp : p ∈ m.assertArea <;> simp [hp]

/-- Every finite prefix remains valid after internalizing all matched ports. -/
theorem ioSteps_clear {c : Modifiers} (hc : ∀ n, (c n).CanClear)
    (k : ℕ) {n : ℕ} {s t : State} (h : ioSteps k c n s t) :
    ioSteps k (fun n => (c n).clear) n s t :=
  ioSteps_mono (fun n _ _ h => ioStep_clear h (hc n)) k h

/-- Clearing matched interfaces preserves runs. -/
theorem Run.clear {c : Modifiers} {s : State} (h : Run c s)
    (hc : ∀ n, (c n).CanClear) : Run (fun n => (c n).clear) s :=
  h.mono fun n _ _ h => ioStep_clear h (hc n)

/-- A cleared finite execution ends at the corresponding ordinary Game of Life iterate. -/
theorem ioSteps_clear_eq_iterate (k : ℕ) {c : Modifiers} {n : ℕ} {s t : State}
    (h : ioSteps k (fun n => (c n).clear) n s t) : t = step^[k] s := by
  induction k generalizing n s with
  | zero => exact h.symm
  | succ k ih =>
    obtain ⟨u, hu, hut⟩ := h
    have he := ((ioStep_clear_iff (c n) s u).mp hu).1
    rw [ih hut, he, Function.iterate_succ_apply]

end Cslib.Computability.GameOfLife
