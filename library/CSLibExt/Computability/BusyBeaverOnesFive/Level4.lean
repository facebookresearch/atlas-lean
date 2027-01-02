/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Loops
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import all CSLibExt.Computability.BusyBeaverOnesFive.Search
import all CSLibExt.Computability.BusyBeaverOnesFive.KernelEval
import all CSLibExt.Computability.BusyBeaverOnesFive.Pipeline
import Mathlib.Tactic

/-!
# The parts of the search

The first four levels of the search are done at once. The machines that wait after them are divided
into parts, which are searched separately. The tables that are left after a part of the search are
found while the file is elaborated, and appear as a literal in the statement about this part.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

/-- The stages of the first four levels. -/
def phasesLow : List Stage := [⟨3, 4, false⟩, ⟨15, 16, false⟩, ⟨63, 64, false⟩]

/-- The stages of the levels five, six and seven. -/
def phasesMid : List Stage := [⟨31, 32, false⟩]

/-- The stages of the last level, which has the most lanes. -/
def phasesHigh : List Stage :=
  [⟨7, 8, false⟩, ⟨15, 16, false⟩, ⟨31, 32, true⟩, ⟨63, 64, false⟩]

/-- The machines that wait after four levels. -/
noncomputable def level4 : Batch :=
  Batch.unpack (kernel_nat% go [phasesLow, phasesLow, phasesLow, phasesLow] root Hard.empty
    fun w _ => w.hand)

/-- The tables that are left after four levels. -/
noncomputable def hard4 : Hard :=
  Hard.unpack (kernel_nat% go [phasesLow, phasesLow, phasesLow, phasesLow] root Hard.empty
    fun _ h => h.hand)

theorem level4_eq : go [phasesLow, phasesLow, phasesLow, phasesLow] root Hard.empty
    (fun w h => decide (w = level4 ∧ h = hard4)) = true := by decide +kernel

/-- The levels after the fourth one. -/
def levelsHigh : List (List Stage) :=
  [phasesMid, phasesMid, phasesMid, phasesHigh]

/-- The number of steps before the fifth level. -/
def steps4 : ℕ := 1 + ([phasesLow, phasesLow, phasesLow, phasesLow].map duration).sum

/-- The machines with numbers from `a` to `a + n - 1` after four levels lead only to good
machines. -/
def Part (a n : ℕ) : Prop := ∀ i, a ≤ i → i < a + n → level4.LaneSettled steps4 i

/-- Search the part with the numbers from `a` to `a + n - 1` and pass on the tables that are
left. -/
noncomputable def searchPart (a n : ℕ) (k : Hard → Bool) : Bool :=
  level4.compress (rng a n) fun b => search levelsHigh b Hard.empty k

theorem part_of_searchPart {a n x : ℕ}
    (H : searchPart a n (fun h => decide (h = Hard.unpack x)) = true) (hx : (Hard.unpack x).Good) :
    Part a n := by
  intro i h₁ h₂
  obtain ⟨b, hb, H₁⟩ := Batch.compress_sound H
  obtain ⟨h, hh, H₂⟩ := search_sound hb
  rw [of_decide_eq_true hh] at H₂
  have hs := (H₂ hx).2 steps4 (by decide)
  exact Batch.laneSettled_of_compress hs (H₁ i (by rw [testBit_rng]; simp [h₁, h₂]))

theorem Part.append {a n m : ℕ} (h₁ : Part a n) (h₂ : Part (a + n) m) : Part a (n + m) :=
  fun i ha hi => (Nat.lt_or_ge i (a + n)).elim (h₁ i ha) fun h => h₂ i h (by omega)

theorem root_settled (h : hard4.Good) (H : Part 0 7324) : root.Settled 1 := by
  obtain ⟨b, h', hk, hset⟩ := go_sound level4_eq
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true hk
  have hn : level4.n = 7324 := by decide +kernel
  exact (hset h).2 1 (by decide) fun i hi => H i i.zero_le (by omega)

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
