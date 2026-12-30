/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import all CSLibExt.Computability.BusyBeaverOnesFive.Search
import all CSLibExt.Computability.BusyBeaverOnesFive.Pipeline
import all CSLibExt.Computability.BusyBeaverOnesFive.Level4
import all CSLibExt.Computability.BusyBeaverOnesFive.Cover
import all CSLibExt.Computability.BusyBeaverOnesFive.Champion
import all CSLibExt.Computability.BusyBeaverOnesFive.Special
import all CSLibExt.Computability.BusyBeaverOnesFive.LongRuns
import all CSLibExt.Computability.BusyBeaverOnesFive.Wide
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part1
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part2
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part3
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part4
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part5
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part6
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part7
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part8
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part9
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part10
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part11
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part12
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part13
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part14
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part15
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part16
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part17
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part18
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part19
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part20
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part21
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part22
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part23
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part24
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part25
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part26
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part27
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part28
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part29
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part30
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part31
import all CSLibExt.Computability.BusyBeaverOnesFive.Parts.Part32
import all CSLibExt.Computability.BusyBeaverOnesFive.Certify

/-!
# The Busy Beaver score for five states

Among the machines with five states and two symbols that halt when started on the blank tape, the
largest number of ones on the tape is 4098.

A machine that does better can be chosen so that its first instruction is `1RB`, up to the names of
the states and mirror images. The search defines the other instructions when they are used and runs
every machine for a fixed number of steps. Of the machines that have not halted by then, some halt
later, after up to 47,176,870 steps, and their runs are checked to the end; all others have a
certificate that they never halt. So the search also bounds the number of steps, which
`BusyBeaverStepsFive` uses.

The proof is divided into the modules of the folder `BusyBeaverOnesFive`:

* `Semantics` reduces the upper bounds for the number of ones and the number of steps to machines
  whose first instruction is `1RB`.
* `Lanes`, `Batch`, `Loops`, `Packed`, `Search` and `Pipeline` define the search, which runs many
  machines at once. `Level4` divides it into the parts that the modules in `Parts` search.
* `Labels` and `LaneCheck` define the certificates for the tables that are left. `FindTables` and
  `FindLabels` find the tables and the labels, and the tactics in `Certify` turn them into proofs.
* `Wide`, `LongRuns` and `Special` prove the theorems about the 102 tables that need more than that.
* `Champion` shows that one machine leaves 4098 ones.
-/

namespace Cslib.BusyBeaverWanted

open Cslib.BusyBeaver busyBeaverOnes_five_wanted

namespace busyBeaverOnes_five_wanted

theorem hard4_good : hard4.Good := by
  unfold hard4
  good_tables

/-- All parts of the search. -/
theorem all_parts : Part 0 7324 := by
  have h₁ : Part 0 248 :=
    part1 known.«1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LC---» known.«1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0LA»
  have h₂ : Part 0 496 := h₁.append (part2 known.«1RB1LA_0LC0RE_---1LD_1RA0LC_1RA1RE»)
  have h₃ : Part 0 666 := h₂.append (part3 known.«1RB0RC_1LC0RE_0LD1LC_1LA0LC_0RA---»)
  have h₄ : Part 0 804 :=
    h₃.append (part4 known.«1RB0LA_1RC---_0RD1RE_0LE1RD_1LA0RB»
      known.«1RB0LE_1RC1RB_1RD1LC_0LE0RB_---1LA» known.«1RB1LB_0RC0LD_1RD1RC_1LE0LA_---1LA»
      known.«1RB0LA_1RC1RE_0RD---_0RE0LE_1LA1RB» known.«1RB0LD_1RC0LB_0RD---_1RE0LB_1LA0RA»
      known.«1RB0LD_1RC0LB_0RD---_1RE0RE_1LA0RA» known.«1RB1LA_1RC0LE_1RD0RA_1RE---_1LA1LB»
      known.«1RB0RE_1LC0RA_0LC1LD_1LA---_0RB0LD» known.«1RB1RE_1LC1RB_0RA0LD_1LB1LD_---0RA»
      known.«1RB1LE_1RC0RA_0LD1LC_1LA1LB_0LB---»)
  have h₅ : Part 0 1033 :=
    h₄.append (part5 known.«1RB0RE_1RC0RB_1LD0RA_1LA1LC_---0LC»
      known.«1RB1RC_1LC1RE_1LD0LB_0RA1RD_0RC---» known.«1RB1LC_1LC1RA_0LE0LD_0RA1RD_---0LC»
      known.«1RB1RA_1LC1LB_1RA1LD_1RA1LE_---0LC» known.«1RB1RA_1LC1LB_1RA1LD_1RA0LE_---1LC»
      known.«1RB1RA_1LC1LB_0RC1LD_1RA0LE_---1LC»)
  have h₆ : Part 0 1220 :=
    h₅.append (part6 known.«1RB1RA_1LC1LB_1RA0LD_0RB1LE_---0RB»
      known.«1RB1RA_1LC1LB_1RA0LD_0RB1LE_---1LC» known.«1RB1RA_1LC1LB_1RA0LD_1RC1LE_---0RB»
      known.«1RB1RA_1LC1LB_1RA0LD_1RC1LE_---1LC» known.«1RB0RC_1LC0LE_0LD0LB_1RA---_1LB0RD»
      known.«1RB---_0LC1RE_0LD1LC_1RA1LB_0RB0RA» known.«1RB---_0LC0RE_0LD1LC_1RA0RB_0RD1RD»)
  have h₇ : Part 0 1475 :=
    h₆.append (part7 known.«1RB0RD_1LC1LB_1RD0LB_1RE1RA_---1LA»
      known.«1RB0RD_1LC1LB_1RD0LB_0RE1RA_---1RA» known.«1RB---_1LC0LE_1RD0LB_0RD1RA_0LC0RA»
      known.«1RB0RE_1LC1LB_1RD0LB_---1RA_0RD1LE» known.«1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1RA»
      known.«1RB1RD_0RC---_0RD0LD_1LE1RA_1RA0LE» known.«1RB1RE_1RC0LB_1LD0RD_1RA1LB_---0LC»)
  have h₈ : Part 0 1763 :=
    h₇.append (part8 known.«1RB---_1LC1LD_1RD1LC_1RE0LB_1RA0RC»
      known.«1RB0RC_1LC0RA_1LA0LD_1LE---_0LB0RC» known.«1RB1RA_1LC0LD_---1LD_1RE1LE_0RA0LB»
      known.«1RB---_1RC1LB_1LD1RE_1LB0LD_1RA0RC»)
  have h₉ : Part 0 2009 := h₈.append (part9 known.«1RB0LD_1RC0RA_0RD0RB_1LE---_1LB0LC»)
  have h₁₀ : Part 0 2320 := h₉.append (part10 known.«1RB0LC_1RC1RD_1LA0RB_0RE---_1LC1RA»)
  have h₁₁ : Part 0 2663 := h₁₀.append part11
  have h₁₂ : Part 0 2963 :=
    h₁₁.append (part12 known.«1RB---_0RC1RE_1LD0RB_0LE0RE_0RA0LC»
      known.«1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA» known.«1RB1LC_1RC0RE_1RD0LC_1LA0RA_---1RB»
      known.«1RB1LC_1RC1RE_1RD0LC_1LA0RA_---0LD»)
  have h₁₃ : Part 0 3235 :=
    h₁₂.append (part13 known.«1RB1RA_1LC1LB_1RA1LD_0RE0LE_---1LC»
      known.«1RB0RC_1RC0LB_1LD0RE_1RB0LA_0RD---»)
  have h₁₄ : Part 0 3607 := h₁₃.append (part14 known.«1RB0LD_1RC0LB_1LA0RE_1RB0RC_0RA---»)
  have h₁₅ : Part 0 3848 :=
    h₁₄.append (part15 known.«1RB---_0RC0RB_0LD1LE_1LD1RC_1LA0LE»
      known.«1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1RC» known.«1RB1LC_0LA0LD_1LA---_1LB1RE_0RD0RB»)
  have h₁₆ : Part 0 4157 := h₁₅.append (part16 known.«1RB1LC_1LB1RA_0LE0LD_0RA1RD_---0LC»)
  have h₁₇ : Part 0 4380 :=
    h₁₆.append (part17 known.«1RB1RA_1RC1LB_0LD0RA_1RA1LE_---0LD»
      known.«1RB0RE_1RC1RE_1LD---_1LA1LE_1RA0LD»)
  have h₁₈ : Part 0 4599 :=
    h₁₇.append (part18 known.«1RB0RD_0LC1LB_1LD1LA_1RA1LE_0LA---»
      known.«1RB1RC_1LC1RB_1LD0RA_1LE0LB_1LA---»)
  have h₁₉ : Part 0 4778 := h₁₈.append part19
  have h₂₀ : Part 0 5031 :=
    h₁₉.append (part20 known.«1RB1RA_1LC0RD_1LA1LC_---1RE_1LC0LA»
      known.«1RB1RA_1LC0RD_1LA1LC_---1RE_1LC1RB» known.«1RB1RA_1LC0RD_1LA1LC_---1RE_0LE1RB»
      known.«1RB0LE_1LC0RD_1LA0RC_1LC0LA_0LB---» known.«1RB0RD_1LC0LA_1RA0LB_1RE---_0RC0LA»
      known.«1RB0RD_1LC1LB_1RA0LB_0RE1RA_---1LB» known.«1RB0RD_1LC1LE_1RA0LB_1RC---_0LC0RE»)
  have h₂₁ : Part 0 5331 :=
    h₂₀.append (part21 known.«1RB1RD_1LC---_1LE1LD_1RE0LC_1RA0RD»
      known.«1RB1RA_1LC1RD_1LA1LC_---1RE_1LA0RB» known.«1RB1RA_1LC1RD_1LA1LC_---1RE_1RA0RB»
      known.«1RB0LD_1LC1RD_1LA1LC_---1RE_1RA0RB» known.«1RB1RA_1LC1RD_1LA1LC_---0RE_1LC1RB»
      known.«1RB1RA_1LC1RD_1LA1LC_---1RE_0LE0RB»)
  have h₂₂ : Part 0 5524 := h₂₁.append (part22 known.«1RB1RD_1LC0LE_0RA0LB_1RE---_1LC1RC»)
  have h₂₃ : Part 0 5735 := h₂₂.append (part23 known.«1RB0LA_1LC0RC_1RD1LA_1RA1RE_---0LB»)
  have h₂₄ : Part 0 5952 :=
    h₂₃.append (part24 known.«1RB0LE_0RC1RB_1RD0RB_1LA0LB_0LD---»
      known.«1RB1RA_1LC0LC_0LE0RD_0RA1LB_1LD---»)
  have h₂₅ : Part 0 6158 :=
    h₂₄.append (part25 known.«1RB---_0RC0RB_0LD1LE_1LD0LE_1LA1RC»
      known.«1RB---_0RC0RB_0LD1LE_1LD0LE_1LA0LE» known.«1RB---_0RC1RD_0LD1RC_1LE0RA_1RA0LE»
      known.«1RB---_0RC1RC_1RD1RB_1LE1LD_0RA0LE» known.«1RB---_0RC1LD_1RD1RC_1LE1LB_0RA0LE»
      known.«1RB---_0RC1RC_1RD1RC_1LE1LD_0RA0LE» known.«1RB---_0RC1LB_1RD1RC_1LE1LD_0RA0LE»
      known.«1RB---_0RC1LC_1RD1RC_1LE1LD_0RA0LE»)
  have h₂₆ : Part 0 6289 := h₂₅.append (part26 known.«1RB1RD_1LC0LD_1LE1LD_1LB0RA_1RA---»)
  have h₂₇ : Part 0 6439 := h₂₆.append (part27 known.«1RB1RE_1LC1LB_0RD0LC_1LE---_0RA1RA»)
  have h₂₈ : Part 0 6569 :=
    h₂₇.append (part28 known.«1RB0RB_0RC0LD_1RD---_0LE1RA_1LA1LE»
      known.«1RB1RA_0LC0RC_---1RD_1LE0LA_1LA1LE» known.«1RB1RA_0LC0RC_---1RD_1LE1RB_1LA1LE»
      known.«1RB0LD_1RC0RE_1RD---_1LE1LA_1RA1LE»)
  have h₂₉ : Part 0 6801 :=
    h₂₈.append (part29 known.«1RB1LA_0LC0RE_---1LD_1LA0LC_1RA1RE»
      known.«1RB0RE_0RC0RA_1LD---_1LA0LB_1RA0LC» known.«1RB0LA_1LC0RE_1RA0LD_1RA0RB_0RC---»
      known.«1RB---_1LC1RC_0RE0LD_1LC0LB_1RD1RA»)
  have h₃₀ : Part 0 7013 := h₂₉.append (part30 known.«1RB0RE_1LC0LE_1RE0LD_0LB---_0RA1RE»)
  have h₃₁ : Part 0 7172 :=
    h₃₀.append (part31 known.«1RB0RA_0LC1RA_1RE1LD_1LC0LD_---0RB»
      known.«1RB---_0LC1LC_1LD1LB_1RE1RD_0LA0RE» known.«1RB1LC_1LA1RB_1LD0LA_1RE0RD_---0RB»
      known.«1RB---_0LC1RD_1LD1LC_1RE0RE_0RA0LB»)
  have h₃₂ : Part 0 7324 :=
    h₃₁.append (part32 known.«1RB0RD_1RC---_1LD1LE_1RE1LD_1RA0LC»
      known.«1RB1RA_1LC1LE_0RD0LC_1RE---_0RA1LB» known.«1RB1RA_1LC1LB_0RD0LC_1RE---_0RA1RA»
      known.«1RB1RA_1LC1LB_0RD0LC_1RE---_0RA1LA» known.«1RB1RA_1LC1LB_0RD0LC_1RE---_0RA1LE»
      known.«1RB1RE_1LC1LB_0RD0LC_1RE---_0RA1RA» known.«1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1RE»)
  exact h₃₂

/-- A machine with five states that halts on the blank tape does so within 47,176,870 steps and
leaves at most 4098 ones. -/
theorem goodAt_initial (M : Machine 5) : GoodAt 47176870 M (initial 5) :=
  goodAt_of_normalized (good_of_root_settled (root_settled hard4_good all_parts)) M

public theorem Internal.haltTime_le_five (M : Machine 5) (h : Halts M) : haltTime M h ≤ 47176870 :=
  haltTime_le_of_goodAt (goodAt_initial M) h

end busyBeaverOnes_five_wanted

/-- **Five-state Busy Beaver score value.** Rado's score function $\Sigma$ satisfies
$\Sigma(5) = 4098$: among the two-symbol Busy Beaver machines with $5$ working states that halt
when started on the blank tape, the largest number of ones left on the tape at the halting time
is $4098$.

Source: The bbchallenge Collaboration, *Determination of the fifth Busy Beaver value*,
arXiv:2509.12337 (2025). -/
public theorem busyBeaverOnes_five_wanted :
    busyBeaverOnes 5 = 4098 := by
  refine le_antisymm ?_ le_busyBeaverOnes_five
  rw [busyBeaverOnes]
  exact Finset.sup_le fun M _ => scoreOf_le_of_goodAt (goodAt_initial M)

end Cslib.BusyBeaverWanted
