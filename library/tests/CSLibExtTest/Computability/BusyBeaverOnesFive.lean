/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.BusyBeaverOnesFive
import all CSLibExt.Computability.BusyBeaverOnesFive.Certify
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import all CSLibExt.Computability.BusyBeaverOnesFive.Loops
import all CSLibExt.Computability.BusyBeaverOnesFive.Search
import all CSLibExt.Computability.BusyBeaverOnesFive.Pipeline
import all CSLibExt.Computability.BusyBeaverOnesFive.Level4
import all CSLibExt.Computability.BusyBeaverOnesFive.Weights
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Cells
import all CSLibExt.Computability.BusyBeaverOnesFive.Blocks
import all CSLibExt.Computability.BusyBeaverOnesFive.March
import all CSLibExt.Computability.BusyBeaverOnesFive.LaneCheck
import all CSLibExt.Computability.BusyBeaverOnesFive.Labels
import all CSLibExt.Computability.BusyBeaverOnesFive.Cover
import all CSLibExt.Computability.BusyBeaverOnesFive.Split

/-!
# Five-state Busy Beaver score tests

Apply the score bound to an arbitrary halting tape and extract a halting machine that attains 4098.
The run from word to word accepts a machine that halts, and rejects it when fewer steps or fewer
ones are allowed or when a second instruction is undefined. The check for a cycle only accepts the
right number of steps. The tactic for the parts of the search proves a small part, and fails when a
machine that needs a proof of its own has none.
-/

open Cslib.BusyBeaver Cslib.BusyBeaverWanted

example (M : Machine 5) (h : Halts M) : onesAt M (haltTime M h) ≤ 4098 := by
  simpa only [scoreOf, dite_eq_left h, busyBeaverOnes_five_wanted] using
    scoreOf_le_busyBeaverOnes M

example : ∃ (M : Machine 5) (h : Halts M), onesAt M (haltTime M h) = 4098 := by
  obtain ⟨M, hM⟩ := exists_scoreOf_eq 5
  rw [busyBeaverOnes_five_wanted] at hM
  by_cases h : Halts M
  · exact ⟨M, h, by simpa only [scoreOf, dite_eq_left h] using hM⟩
  · simp [scoreOf, h] at hM

section

open Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

-- The code of `1RB1LB_1LA0LC_---1LD_1RD0RA_1RA1RA`, which halts after 107 steps.
private def halting : ℕ := 260315459957861376

example : blockCheck halting 11 1000 1000 1000 = true := by decide +kernel

-- The machine reaches its only undefined instruction after 106 steps, and there are 12 ones. The
-- cells are read in words of `B + 1`; with short words the head crosses several of them at once.
private def runWithFewerThan (B steps ones : ℕ) : Prop :=
  withTable halting (fun t t' => blockRun (B + 1) 1 1000 steps ones (fun _ _ _ _ _ => false) 1000 0
    false t t' .a 0 [] []) = true

example : runWithFewerThan 11 107 13 ∧ runWithFewerThan 2 107 13 := by
  unfold runWithFewerThan; decide +kernel

example : ¬ runWithFewerThan 11 106 13 ∧ ¬ runWithFewerThan 2 106 13 := by
  unfold runWithFewerThan; decide +kernel

example : ¬ runWithFewerThan 11 107 12 := by unfold runWithFewerThan; decide +kernel

-- The last instruction of the state `E` is removed: then two instructions are undefined.
example : blockCheck (halting - 7 * 2 ^ 55) 11 1000 1000 1000 = false := by decide +kernel

-- With `1RB` and `1RA` on blank cells a machine moves right forever, in a cycle of two steps.
private def moving : ℕ := 11 * 2 ^ 10 + 7 * 2 ^ 20

example : withTable moving (fun t _ => cycleCheck t 0 0 0 1) = true := by decide +kernel

example : withTable moving (fun t _ => cycleCheck t 0 0 0 0) = false := by decide +kernel

example : Part 6818 1 := by search_part

example (_ : Known 726752636277107712) : Part 3658 1 := by search_part

-- Without the statement about this machine there is no certificate for one of the tables.
example : True := by
  fail_if_success have : Part 3658 1 := by search_part
  trivial

end
