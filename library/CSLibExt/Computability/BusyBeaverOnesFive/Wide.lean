/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Certify
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import all CSLibExt.Computability.BusyBeaverOnesFive.Search
import all CSLibExt.Computability.BusyBeaverOnesFive.Pipeline
import all CSLibExt.Computability.BusyBeaverOnesFive.Labels
import all CSLibExt.Computability.BusyBeaverOnesFive.LaneCheck
import all CSLibExt.Computability.BusyBeaverOnesFive.Cover
import all CSLibExt.Computability.BusyBeaverOnesFive.Split

/-!
# Machines that need many labels
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem known.«1RB0LD_1RC0LB_1LA0RE_1RB0RC_0RA---» : Known 7260836845857792 := by wide_labels

theorem known.«1RB0LE_0RC1RB_1RD0RB_1LA0LB_0LD---» : Known 18301735427255296 := by wide_labels

theorem known.«1RB0RD_1LC1LB_1RD0LB_0RE1RA_---1RA» : Known 252472354588404736 := by wide_labels

theorem known.«1RB0RD_0LC1LB_1LD1LA_1RA1LE_0LA---» : Known 5250358390107136 := by wide_labels

theorem known.«1RB0RD_1LC1LB_1RA0LB_0RE1RA_---1LB» : Known 324529935741430784 := by wide_labels

theorem known.«1RB---_0RC0RB_0LD1LE_1LD0LE_1LA0LE» : Known 726928558137551872 := by wide_labels

theorem known.«1RB---_0LC0RE_0LD1LC_1RA0RB_0RD1RD» : Known 705173346593025024 := by wide_labels

theorem known.«1RB1RE_1RC0LB_1LD0RD_1RA1LB_---0LC» : Known 432670557171592192 := by wide_labels

theorem known.«1RB0LE_1LC0RD_1LA0RC_1LC0LA_0LB---» : Known 9162717417581568 := by wide_labels

theorem known.«1RB0LD_1RC0LB_0RD---_1RE0LB_1LA0RA» : Known 222109065004198912 := by wide_labels

theorem known.«1RB0RE_1RC0RB_1LD0RA_1LA1LC_---0LC» : Known 432808683386907648 := by wide_labels

theorem known.«1RB0RE_1LC1LB_1RD0LB_---1RA_0RD1LE» : Known 777117521921387520 := by wide_labels

theorem known.«1RB0LA_1LC0RE_1RA0LD_1RA0RB_0RC---» : Known 16122697022057472 := by wide_labels

theorem known.«1RB---_0RC1RE_1LD0RB_0LE0RE_0RA0LC» : Known 439897372724571136 := by wide_labels

theorem known.«1RB1LC_1RC1RE_1RD0LC_1LA0RA_---0LD» : Known 576677789599968256 := by wide_labels

theorem known.«1RB0LD_1RC0LB_0RD---_1RE0RE_1LA0RA» : Known 222601646213442560 := by wide_labels

theorem known.«1RB1RC_1LC1RE_1LD0LB_0RA1RD_0RC---» : Known 16437992752655360 := by wide_labels

theorem known.«1RB0RD_1LC0LA_1RA0LB_1RE---_0RC0LA» : Known 159903358081641472 := by wide_labels

theorem known.«1RB0LA_1LC0RC_1RD1LA_1RA1RE_---0LB» : Known 289047505974471680 := by wide_labels

theorem known.«1RB0RC_1LC0RE_0LD1LC_1LA0LC_0RA---» : Known 7183574073027584 := by wide_labels

theorem known.«1RB0RE_1LC0LE_1RE0LD_0LB---_0RA1RE» : Known 835427102107577344 := by wide_labels

theorem known.«1RB0RD_1LC1LB_1RD0LB_1RE1RA_---1LA» : Known 180415860062104576 := by wide_labels

theorem known.«1RB0LA_1RC1RE_0RD---_0RE0LE_1LA1RB» : Known 402674163555380224 := by wide_labels

theorem known.«1RB---_0RC0RB_0LD1LE_1LD1RC_1LA0LE» : Known 726752636277107712 := by wide_labels

theorem known.«1RB---_0RC0RB_0LD1LE_1LD0LE_1LA1RC» : Known 546784573042732032 := by wide_labels

theorem known.«1RB1LE_1RC0RA_0LD1LC_1LA1LB_0LB---» : Known 9329820235901952 := by wide_labels

theorem known.«1RB1RD_0RC---_0RD0LD_1LE1RA_1RA0LE» : Known 728727189174463488 := by wide_labels

theorem known.«1RB1LC_1RC0RE_1RD0LC_1LA0RA_---1RB» : Known 396533804471593984 := by wide_labels

theorem known.«1RB0LA_1RC---_0RD1RE_0LE1RD_1LA0RB» : Known 366608772643302400 := by wide_labels

theorem known.«1RB0RC_1LC0RA_1LA0LD_1LE---_0LB0RC» : Known 513434002604370944 := by wide_labels

theorem known.«1RB0RC_1RC0LB_1LD0RE_1RB0LA_0RD---» : Known 20419804891917312 := by wide_labels

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
