/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GameOfLife.IO

/-!
# Internalizing matched Game of Life ports

A port can be removed from insertion and deletion when its inserted pattern agrees with
the checked pattern. This converts communication between adjacent components into ordinary
Game of Life evolution while retaining their output assertions.

## References

* [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*,
  `gol_io_stepScript.sml`, `can_assert_def` and
  `to_assert_run`][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife

/-- Whenever this port is active, it is deleted and checked in full, and its inserted
pattern agrees with its checked pattern. -/
def Modifier.CanAssert (m : Modifier) (port : State) : Prop :=
  port ∩ m.deletions ≠ ∅ → port ⊆ m.deletions ∧ port ⊆ m.assertArea ∧
    m.insertions ∩ port = m.assertContent ∩ port

/-- Retain assertions but remove an active matched port from insertion and deletion. -/
noncomputable def Modifier.assertPort (m : Modifier) (port : State) : Modifier := by
  classical
  exact if port ∩ m.deletions = ∅ then m else
    { m with insertions := m.insertions \ port, deletions := m.deletions \ port }

/-- Inserting and deleting a checked matching port has the same result as leaving it alone. -/
theorem ioStep_assertPort {m : Modifier} {s t port : State} (h : ioStep m s t)
    (hc : m.CanAssert port) : ioStep (m.assertPort port) s t := by
  classical
  unfold Modifier.assertPort
  split
  · exact h
  · rename_i ha
    obtain ⟨hdel, harea, hmatch⟩ := hc ha
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2]
    ext p
    by_cases hp : p ∈ port
    · have hi : p ∈ m.insertions ↔ p ∈ m.assertContent := by
        have he := Set.ext_iff.mp hmatch p
        simpa only [Set.mem_inter_iff, hp, and_true] using he
      have hx : p ∈ m.assertContent ↔ p ∈ step s := by
        rw [← h.2.1]
        simp [harea hp]
      simp [hp, hdel hp, hi, hx]
    · simp [hp]

/-- Matched ports can be internalized throughout a finite execution. -/
theorem ioSteps_assertPort {c : Modifiers} {port : State}
    (hc : ∀ n, (c n).CanAssert port) (k : ℕ) {n : ℕ} {s t : State}
    (h : ioSteps k c n s t) :
    ioSteps k (fun n => (c n).assertPort port) n s t :=
  ioSteps_mono (fun n _ _ h => ioStep_assertPort h (hc n)) k h

/-- Matched ports can be internalized throughout an unbounded run. -/
theorem Run.assertPort {c : Modifiers} {s port : State} (h : Run c s)
    (hc : ∀ n, (c n).CanAssert port) : Run (fun n => (c n).assertPort port) s :=
  h.mono fun n _ _ h => ioStep_assertPort h (hc n)

end Cslib.Computability.GameOfLife
