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
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Cascade
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeRun
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeSound
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeMacro
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeCheck
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeTable
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks1
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks2
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks3
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks4
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks5
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks6
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks7
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks8
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks9
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks10
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks11
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks12
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks13
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks14
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks15
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks16
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks17
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks18
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks19
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks20
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks21
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks22
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeChecks.Checks23
import Mathlib.Tactic

/-!
# The cascade machine never halts
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade

open Cslib.BusyBeaver Program

theorem period_valid : period.Valid :=
  checkMacro_spec (T := fun _ => .none) (R := fun _ => .none) (n := 1000) (h := .stop)
    (fun _ => trivial) (fun _ => trivial) (by decide +kernel)

/-- The items at the start of the run. -/
def firstItems : Items :=
  .digit 2 2048 <| .digit 2 2048 <| .stat 1024 <| .digit 1 12288 <| .digit 2 0 .blank

/-- Every list with the items `x` leads to one with the items `y`. -/
def Leads (x y : Items) : Prop := ∀ (ρ : Val) (L : List Bool), Sat ρ x L →
  ∃ L', Sat ρ y L' ∧ cascade.Reach₁ (cascade.atEnd 2 L) (cascade.atEnd 2 L')

theorem Leads.trans {x y z : Items} (h₁ : Leads x y) (h₂ : Leads y z) : Leads x z := by
  intro ρ L hL
  obtain ⟨L₁, h₃, h₄⟩ := h₁ ρ L hL
  obtain ⟨L₂, h₅, h₆⟩ := h₂ ρ L₁ h₃
  exact ⟨L₂, h₅, h₄.trans h₆.reach⟩

/-- The cells at the start of the run. -/
def firstCells : List Bool :=
  dig 2 <| w 2 <| dig 2 <| w 2 <| sep <| w 1 <| dig 1 <| w 12 <| dig 2 <| w 0 []

theorem start : cascade.Reach ⟨[], 0, []⟩ (cascade.atEnd 2 firstCells) :=
  .of 1779 (by decide +kernel)

theorem sat_first (ρ : Val) : Sat ρ firstItems firstCells :=
  sat_digit (n := 2) (sat_digit (n := 2) (sat_stat (n := 1) (sat_digit (n := 12)
    (sat_digit (n := 0) (x := .blank) rfl (by omega) (of_zero ρ)) (by omega) (of_mul ρ 12))
    (of_one ρ)) (by omega) (of_two ρ)) (by omega) (of_two ρ)

theorem ValidTo.next {i k m : ℕ} (hT : ValidTo table k) (h : GroupChecked i k)
    (hm : k + (macroHints i).length = m) : ValidTo table m :=
  hm ▸ checkFrom_spec (periods_valid period_valid) hT h

/-- All macros are right. -/
theorem table_valid : ValidTo table 700 := by
  have h₀ : ValidTo table 0 := fun i hi => absurd hi (Nat.not_lt_zero i)
  have h₁ : ValidTo table 70 := h₀.next group_0 (by decide +kernel)
  have h₂ : ValidTo table 114 := h₁.next group_1 (by decide +kernel)
  have h₃ : ValidTo table 183 := h₂.next group_2 (by decide +kernel)
  have h₄ : ValidTo table 207 := h₃.next group_3 (by decide +kernel)
  have h₅ : ValidTo table 216 := h₄.next group_4 (by decide +kernel)
  have h₆ : ValidTo table 247 := h₅.next group_5 (by decide +kernel)
  have h₇ : ValidTo table 303 := h₆.next group_6 (by decide +kernel)
  have h₈ : ValidTo table 326 := h₇.next group_7 (by decide +kernel)
  have h₉ : ValidTo table 381 := h₈.next group_8 (by decide +kernel)
  have h₁₀ : ValidTo table 387 := h₉.next group_9 (by decide +kernel)
  have h₁₁ : ValidTo table 405 := h₁₀.next group_10 (by decide +kernel)
  have h₁₂ : ValidTo table 413 := h₁₁.next group_11 (by decide +kernel)
  have h₁₃ : ValidTo table 424 := h₁₂.next group_12 (by decide +kernel)
  have h₁₄ : ValidTo table 426 := h₁₃.next group_13 (by decide +kernel)
  have h₁₅ : ValidTo table 445 := h₁₄.next group_14 (by decide +kernel)
  have h₁₆ : ValidTo table 479 := h₁₅.next group_15 (by decide +kernel)
  have h₁₇ : ValidTo table 498 := h₁₆.next group_16 (by decide +kernel)
  have h₁₈ : ValidTo table 503 := h₁₇.next group_17 (by decide +kernel)
  have h₁₉ : ValidTo table 537 := h₁₈.next group_18 (by decide +kernel)
  have h₂₀ : ValidTo table 543 := h₁₉.next group_19 (by decide +kernel)
  have h₂₁ : ValidTo table 544 := h₂₀.next group_20 (by decide +kernel)
  have h₂₂ : ValidTo table 545 := h₂₁.next group_21 (by decide +kernel)
  have h₂₃ : ValidTo table 546 := h₂₂.next group_22 (by decide +kernel)
  have h₂₄ : ValidTo table 547 := h₂₃.next group_23 (by decide +kernel)
  have h₂₅ : ValidTo table 570 := h₂₄.next group_24 (by decide +kernel)
  have h₂₆ : ValidTo table 576 := h₂₅.next group_25 (by decide +kernel)
  have h₂₇ : ValidTo table 587 := h₂₆.next group_26 (by decide +kernel)
  have h₂₈ : ValidTo table 603 := h₂₇.next group_27 (by decide +kernel)
  have h₂₉ : ValidTo table 620 := h₂₈.next group_28 (by decide +kernel)
  have h₃₀ : ValidTo table 625 := h₂₉.next group_29 (by decide +kernel)
  have h₃₁ : ValidTo table 627 := h₃₀.next group_30 (by decide +kernel)
  have h₃₂ : ValidTo table 630 := h₃₁.next group_31 (by decide +kernel)
  have h₃₃ : ValidTo table 633 := h₃₂.next group_32 (by decide +kernel)
  have h₃₄ : ValidTo table 635 := h₃₃.next group_33 (by decide +kernel)
  have h₃₅ : ValidTo table 636 := h₃₄.next group_34 (by decide +kernel)
  have h₃₆ : ValidTo table 650 := h₃₅.next group_35 (by decide +kernel)
  have h₃₇ : ValidTo table 667 := h₃₆.next group_36 (by decide +kernel)
  have h₃₈ : ValidTo table 668 := h₃₇.next group_37 (by decide +kernel)
  have h₃₉ : ValidTo table 678 := h₃₈.next group_38 (by decide +kernel)
  have h₄₀ : ValidTo table 683 := h₃₉.next group_39 (by decide +kernel)
  have h₄₁ : ValidTo table 687 := h₄₀.next group_40 (by decide +kernel)
  have h₄₂ : ValidTo table 689 := h₄₁.next group_41 (by decide +kernel)
  have h₄₃ : ValidTo table 691 := h₄₂.next group_42 (by decide +kernel)
  have h₄₄ : ValidTo table 693 := h₄₃.next group_43 (by decide +kernel)
  have h₄₅ : ValidTo table 695 := h₄₄.next group_44 (by decide +kernel)
  have h₄₆ : ValidTo table 697 := h₄₅.next group_45 (by decide +kernel)
  have h₄₇ : ValidTo table 698 := h₄₆.next group_46 (by decide +kernel)
  exact h₄₇.next group_47 (by decide +kernel)

theorem PartChecked.leads {i j k : ℕ} (h : PartChecked i j k) (hk : 1 ≤ k) :
    Leads (border i) (border j) := by
  intro ρ L hL
  obtain ⟨L₁, h₁, -, h₂⟩ := events_spec table_valid.below (periods_valid period_valid) ρ hL h
  exact ⟨L₁, h₁, h₂ hk⟩

theorem not_halts {M : Machine 5} (hM : cascade.Fits M) : ¬ Halts M := by
  have h₁ : Leads (border 0) (border 15) :=
    (part_0.leads (by decide)).trans <| (part_1.leads (by decide)).trans <|
     (part_2.leads (by decide)).trans <| (part_3.leads (by decide)).trans <|
     (part_4.leads (by decide)).trans <| (part_5.leads (by decide)).trans <|
     (part_6.leads (by decide)).trans <| (part_7.leads (by decide)).trans <|
     (part_8.leads (by decide)).trans <| (part_9.leads (by decide)).trans <|
     (part_10.leads (by decide)).trans <| (part_11.leads (by decide)).trans <|
     (part_12.leads (by decide)).trans <| (part_13.leads (by decide)).trans <|
     part_14.leads (by decide)
  have h₂ : Leads (border 15) (border 15) := part_15.leads (by decide)
  let ρ : Val := ⟨fun _ => 0, fun _ => [], []⟩
  obtain ⟨L₀, hL₀, hr⟩ := h₁ ρ firstCells (sat_first ρ)
  refine hM.not_halts (fun c => ∃ L, Sat ρ (border 15) L ∧ c = cascade.atEnd 2 L)
    ⟨_, start.trans hr.reach, L₀, hL₀, rfl⟩ ?_
  rintro c ⟨L, hL, rfl⟩
  obtain ⟨L', hL', hr⟩ := h₂ ρ L hL
  exact ⟨_, hr, L', hL', rfl⟩

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade
