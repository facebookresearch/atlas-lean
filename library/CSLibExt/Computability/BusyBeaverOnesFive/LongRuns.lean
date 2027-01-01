/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaverOnesFive.Cover
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import all CSLibExt.Computability.BusyBeaverOnesFive.LaneCheck
import all CSLibExt.Computability.BusyBeaverOnesFive.Cover
import all CSLibExt.Computability.BusyBeaverOnesFive.Blocks
import all CSLibExt.Computability.BusyBeaverOnesFive.Cells
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Weights

/-!
# Runs from word to word for some machines

Some machines halt after more than 60,000 steps, up to 47,176,870; one of them prints 4098 ones.
Others never halt, but their tapes are too long for labels. The kernel runs all of them from word to
word.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

theorem known_of_halt {T : ℕ} (h : LaneCert.halt.check T = true) : Known T :=
  fun _ hM => LaneCert.good h hM

theorem known.«1RB0LC_1RC1RD_1LA0RB_0RE---_1LC1RA» : Known 266862816797273088 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1LC_0LA0LD_1LA---_1LB1RE_0RD0RB» : Known 381373310585711616 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB---_1LC1RC_0RE0LD_1LC0LB_1RD1RA» : Known 273890019885722624 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RD_1LC0LE_0RA0LB_1RE---_1LC1RC» : Known 555094224846564352 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC1RD_1LA1LC_---1RE_1RA0RB» : Known 368978962792295424 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC1RD_1LA1LC_---1RE_1LA0RB» : Known 366727162978610176 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC1RD_1LA1LC_---1RE_0LE0RB» : Known 383615661581249536 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC1RD_1LA1LC_---0RE_1LC1RB» : Known 411727974880226304 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC1LB_1RA1LD_1RA1LE_---0LC» : Known 433092724570434560 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC0RD_1LA1LC_---1RE_1LC1RB» : Known 411763159218760704 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC0RD_1LA1LC_---1RE_0LE1RB» : Known 419644458566659072 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC1LB_1RA1LD_1RA0LE_---1LC» : Known 469086337217309696 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC1LB_1RA1LD_0RE0LE_---1LC» : Known 469102829891726336 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_0LC0RC_---1RD_1LE1RB_1LA1LE» : Known 762645008087231488 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC1LB_1RA0LD_1RC1LE_---1LC» : Known 469130283322682368 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC1LB_0RC1LD_1RA0LE_---1LC» : Known 469086344733502464 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC1LB_1RA0LD_0RB1LE_---1LC» : Known 469124785764543488 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC0RD_1LA1LC_---1RE_1LC0LA» : Known 159561580086012928 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_0LC0RC_---1RD_1LE0LA_1LA1LE» : Known 762398717482609664 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC1LB_1RA0LD_1RC1LE_---0RB» : Known 361043892265790464 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB1RA_1LC1LB_1RA0LD_0RB1LE_---0RB» : Known 361038394707651584 :=
  known_of_halt (by decide +kernel)

theorem known.«1RB0LD_1LC1RD_1LA1LC_---1RE_1RA0RB» : Known 368978962792590336 :=
  known_of_halt (by decide +kernel)

-- The champion needs the last four steps, which `LaneCert.halt` leaves out.
theorem known.«1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA» : Known 144719527940631552 := by
  intro M hM
  have hgood : GoodAt 47176870 M (initial 5) := goodAt_of_blockCheck
    (T := 144719527940631552) (B := 11) (f := 1000000) (k := 1000000) (by decide +kernel) hM
  by_cases hnext : (M 4 0).2.2 = none
  · have hfit := table_fits hM
    refine .inr ⟨fun q => ?_, hgood⟩
    fin_cases q
    · exact .inl (congrArg Prod.fst (hfit 0 false true true 1 (by decide +kernel)))
    · exact .inl (congrArg Prod.fst (hfit 1 false true true 2 (by decide +kernel)))
    · exact .inl (congrArg Prod.fst (hfit 2 false true true 3 (by decide +kernel)))
    · exact .inl (congrArg Prod.fst (hfit 3 false true false 0 (by decide +kernel)))
    · exact .inr hnext
  · exact .inl (goodAt_of_not_halts (state_ne_none_of_gap (q := 4) (a := false)
      (by decide +kernel) hM (by decide +kernel) hnext (Option.some_ne_none _)))

/-! ### Machines whose blocks of equal words grow

The head runs back and forth over blocks of equal words, and after a fixed number of steps from word
to word the numbers of words have grown by fixed numbers. -/

theorem known_of_bounce {T : ℕ} (B K k₀ : ℕ) (cL cR : List ℕ) (k : ℕ)
    (h : bounceCheck T B K 100000 k₀ cL cR k = true) : Known T := fun _ hM =>
  good_of_not_halts (not_halts_of_bounceCheck h hM)

theorem known.«1RB1RD_1LC0LD_1LE1LD_1LB0RA_1RA---» : Known 8102908400348160 :=
  known_of_bounce 19 20 31 [0] [0, 15, 0, 0] 312 (by decide +kernel)

theorem known.«1RB1RD_1LC---_1LE1LD_1RE0LC_1RA0RD» : Known 656847753600150528 :=
  known_of_bounce 19 20 29 [15, 0, 0] [0] 312 (by decide +kernel)

theorem known.«1RB0RE_1RC1RE_1LD---_1LA1LE_1RA0LD» : Known 585086440065149952 :=
  known_of_bounce 19 21 29 [15, 0, 0] [0] 312 (by decide +kernel)

theorem known.«1RB0RD_1LC1LE_1RA0LB_1RC---_0LC0RE» : Known 806161109086710784 :=
  known_of_bounce 2 1 426 [0] [6, 0, 0] 35 (by decide +kernel)

-- This run is much longer than the four others, and the kernel needs more than the default depth.
set_option maxRecDepth 1000 in
theorem known.«1RB---_0RC1RD_0LD1RC_1LE0RA_1RA0LE» : Known 728691968932064256 :=
  known_of_bounce 19 20 1036 [5, 0, 40, 0] [0, 35, 0] 2810 (by decide +kernel)

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
