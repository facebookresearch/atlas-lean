/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.MinorityReservesSteps
import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-! # Tests for deferred acceptance with minority reserves, step by step

Two students and two schools with one seat each, as in the tests of school choice with minority
reserves. Student `0` is a majority student and student `1` a minority student; both schools rank
student `0` above student `1`, and school `0` is the only school either student finds acceptable.

* With no reserves, school `0` keeps student `0` in step 1 and rejects student `1`, who has no other
  acceptable school. Step 2 has no rejection: student `0` gets school `0`, and student `1` none.
* With one seat of school `0` reserved for minorities, school `0` keeps student `1` in step 1 and
  rejects student `0`, although she has the higher priority. Step 2 has no rejection: the minority
  student gets the reserved seat. The cumulative-offer matching `daReserves` is the same, and the
  matching is stable under the reserve.
* In a market with three students and three schools, a school weighs a student it holds against a
  new applicant. In step 1, school `1` rejects the minority student `2`, who then applies to school
  `0` in step 2. School `0`, with one seat reserved for minorities, keeps her against student `0`,
  whom it held after step 1, and rejects student `0`, who gets school `2` in step 3.
-/

namespace MathlibExtTest.GameTheory.Matching.MinorityReservesSteps

open Finset MathlibExt.GameTheory.Matching.CollegeAdmissions
  MathlibExt.GameTheory.Matching.MinorityReserves
  MathlibExt.GameTheory.Matching.MinorityReserves.Problem
  MathlibExt.GameTheory.Matching.Contracts.Admissions
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)

-- School `0` first, then the outside option, then school `1`.
private abbrev wantsZero : MathlibExt.Order.StrictTotalOrder (Option (Fin 2)) :=
  rankOrder (fun x => x.elim 1 ![0, 2]) (by decide)

-- Student `0` above student `1`, both above an empty seat.
private abbrev priority : MathlibExt.Order.StrictTotalOrder (Option (Fin 2)) :=
  rankOrder (fun x => x.elim 2 ![0, 1]) (by decide)

private abbrev wanted : Problem (Fin 2) (Fin 2) where
  pref _ := wantsZero
  prio _ := priority
  prio_acceptable _ s := by fin_cases s <;> decide
  cap _ := 1
  card_le_sum_cap := by decide
  minority := {1}

private theorem prefList_wantsZero : prefList wantsZero = [0] :=
  (represents_prefList wantsZero).eq (by unfold Represents; decide)

-- A student applies to school `0` unless it has rejected her.
private theorem applyTo_wanted (R : Fin 2 → Finset (Fin 2)) (s : Fin 2) :
    wanted.applyTo R s = if 0 ∈ R s then none else some 0 := by
  rw [applyTo, prefList_wantsZero]
  by_cases h : (0 : Fin 2) ∈ R s <;> simp [h]

private theorem reserveStage_one : reserveStage priority 1 {1} {0, 1} = {1} := by
  ext s; fin_cases s <;> simp [reserveStage, mem_responsiveChoice, rankOrder]

private theorem reserveStage_one' : reserveStage priority 1 {1} {1} = {1} := by
  ext s; fin_cases s <;> simp [reserveStage, mem_responsiveChoice, rankOrder]

private theorem reserveStage_zero (t : Finset (Fin 2)) : reserveStage priority 0 {1} t = ∅ := by
  ext s; simp [reserveStage, mem_responsiveChoice]

-- From both students, school `0` keeps the minority student under a reserve of one seat, and the
-- majority student under none.
private theorem reserveChoice_one : reserveChoice priority 1 1 {1} {0, 1} = {1} := by
  rw [reserveChoice, reserveStage_one]
  ext s; fin_cases s <;> simp [mem_responsiveChoice]

private theorem reserveChoice_one' : reserveChoice priority 1 1 {1} {1} = {1} := by
  rw [reserveChoice, reserveStage_one']
  ext s; fin_cases s <;> simp [mem_responsiveChoice]

private theorem reserveChoice_zero : reserveChoice priority 1 0 {1} {0, 1} = {0} := by
  rw [reserveChoice, reserveStage_zero]
  ext s; fin_cases s <;> simp [mem_responsiveChoice, rankOrder]

private theorem reserveChoice_zero' : reserveChoice priority 1 0 {1} {0} = {0} := by
  rw [reserveChoice, reserveStage_zero]
  ext s; fin_cases s <;> simp [mem_responsiveChoice, rankOrder]

private theorem applicantsOf_none (c : Fin 2) :
    wanted.applicantsOf (fun _ => ∅) c = if c = 0 then {0, 1} else ∅ := by
  ext s; fin_cases s <;> fin_cases c <;> simp [mem_applicantsOf, applyTo_wanted]

/-! ### One seat of school `0` reserved for minorities -/

private abbrev reserve : Fin 2 → ℕ := ![1, 0]

-- After step 1, school `0` has rejected the majority student.
private theorem rejectionsAfter_one :
    wanted.rejectionsAfter reserve 1 = ![{0}, ∅] := by
  rw [rejectionsAfter_succ]
  funext s
  fin_cases s <;>
    simp [rejectionsAfter, daStep, applyTo_wanted, keptBy, applicantsOf_none, reserveChoice_one]

-- Step 2 has no rejection.
private theorem daStep_reserve :
    wanted.daStep reserve (wanted.rejectionsAfter reserve 1) =
      wanted.rejectionsAfter reserve 1 := by
  have happ : wanted.applicantsOf ![{0}, ∅] 0 = {1} := by
    ext s; fin_cases s <;> simp [mem_applicantsOf, applyTo_wanted]
  rw [rejectionsAfter_one]
  funext s
  fin_cases s <;> simp [daStep, applyTo_wanted, keptBy, happ, reserveChoice_one']

private theorem reserve_le : ∀ c, reserve c ≤ wanted.cap c := fun c => by fin_cases c <;> decide

-- The minority student gets the reserved seat, and the majority student no school.
private theorem assign_reserve : (wanted.daReservesSteps reserve reserve_le).assign =
    ![none, some 0] := by
  rw [daReservesSteps_assign _ daStep_reserve, rejectionsAfter_one]
  funext s
  fin_cases s <;> simp [applyTo_wanted]

-- The cumulative-offer matching is the same.
example : (wanted.daReserves reserve reserve_le).assign = ![none, some 0] := by
  rw [← daReservesSteps_eq_daReserves, assign_reserve]

-- The matching is stable under the reserve.
example : wanted.IsStableReserves reserve (wanted.daReservesSteps reserve reserve_le) :=
  isStableReserves_daReservesSteps _ _ _

/-! ### No reserves -/

private abbrev noReserve : Fin 2 → ℕ := fun _ => 0

-- After step 1, school `0` has rejected the minority student.
private theorem rejectionsAfter_one_noReserve :
    wanted.rejectionsAfter noReserve 1 = ![∅, {0}] := by
  rw [rejectionsAfter_succ]
  funext s
  fin_cases s <;>
    simp [rejectionsAfter, daStep, applyTo_wanted, keptBy, applicantsOf_none, reserveChoice_zero]

-- Step 2 has no rejection.
private theorem daStep_noReserve :
    wanted.daStep noReserve (wanted.rejectionsAfter noReserve 1) =
      wanted.rejectionsAfter noReserve 1 := by
  have happ : wanted.applicantsOf ![∅, {0}] 0 = {0} := by
    ext s; fin_cases s <;> simp [mem_applicantsOf, applyTo_wanted]
  rw [rejectionsAfter_one_noReserve]
  funext s
  fin_cases s <;> simp [daStep, applyTo_wanted, keptBy, happ, reserveChoice_zero']

-- The majority student, of higher priority, gets school `0`, and the minority student no school.
example : (wanted.daReservesSteps noReserve (fun _ => Nat.zero_le _)).assign =
    ![some 0, none] := by
  rw [daReservesSteps_assign _ daStep_noReserve, rejectionsAfter_one_noReserve]
  funext s
  fin_cases s <;> simp [applyTo_wanted]

/-! ### A rejection chain -/

-- Student `0`: school `0`, then school `2`; student `1`: school `1`; student `2`: school `1`, then
-- school `0`. Each lists only her acceptable schools.
private abbrev prefZero : MathlibExt.Order.StrictTotalOrder (Option (Fin 3)) :=
  rankOrder (fun x => x.elim 2 ![0, 3, 1]) (by decide)
private abbrev prefOne : MathlibExt.Order.StrictTotalOrder (Option (Fin 3)) :=
  rankOrder (fun x => x.elim 1 ![2, 0, 3]) (by decide)
private abbrev prefTwo : MathlibExt.Order.StrictTotalOrder (Option (Fin 3)) :=
  rankOrder (fun x => x.elim 2 ![1, 0, 3]) (by decide)
-- Student `0` above student `1` above student `2`, all above an empty seat.
private abbrev prio3 : MathlibExt.Order.StrictTotalOrder (Option (Fin 3)) :=
  rankOrder (fun x => x.elim 3 ![0, 1, 2]) (by decide)

-- Three students and three schools with one seat each; student `2` is the minority student.
private abbrev chain : Problem (Fin 3) (Fin 3) where
  pref := ![prefZero, prefOne, prefTwo]
  prio _ := prio3
  prio_acceptable _ s := by fin_cases s <;> decide
  cap _ := 1
  card_le_sum_cap := by decide
  minority := {2}

private theorem prefList_chain (s : Fin 3) :
    prefList (chain.pref s) = ![[0, 2], [1], [1, 0]] s := by
  fin_cases s
  · exact (represents_prefList prefZero).eq (by unfold Represents; decide)
  · exact (represents_prefList prefOne).eq (by unfold Represents; decide)
  · exact (represents_prefList prefTwo).eq (by unfold Represents; decide)

private theorem applyTo_chain (R : Fin 3 → Finset (Fin 3)) (s : Fin 3) :
    chain.applyTo R s = (![[0, 2], [1], [1, 0]] s).find? fun c => decide (c ∉ R s) := by
  rw [applyTo, prefList_chain]

private theorem stage_zero (t : Finset (Fin 3)) : reserveStage prio3 0 {2} t = ∅ := by
  ext s; simp [reserveStage, mem_responsiveChoice]

private theorem stage_one_02 : reserveStage prio3 1 {2} {0, 2} = {2} := by
  ext s
  fin_cases s <;> simp only [reserveStage, mem_responsiveChoice] <;> simp [rankOrder]

private theorem stage_one_2 : reserveStage prio3 1 {2} {2} = {2} := by
  ext s
  fin_cases s <;> simp only [reserveStage, mem_responsiveChoice] <;> simp [rankOrder]

private theorem stage_one_0 : reserveStage prio3 1 {2} {0} = ∅ := by
  ext s
  fin_cases s <;> simp [reserveStage, mem_responsiveChoice, rankOrder]

private theorem rc_a : reserveChoice prio3 1 1 {2} {0} = {0} := by
  rw [reserveChoice, stage_one_0]
  ext s
  fin_cases s <;> simp [mem_responsiveChoice, rankOrder]

private theorem rc_b : reserveChoice prio3 1 0 {2} {1, 2} = {1} := by
  rw [reserveChoice, stage_zero]
  ext s
  fin_cases s <;> simp [mem_responsiveChoice] <;> simp [rankOrder]

private theorem rc_c : reserveChoice prio3 1 1 {2} {0, 2} = {2} := by
  rw [reserveChoice, stage_one_02]
  ext s
  fin_cases s <;> simp [mem_responsiveChoice, rankOrder]

private theorem rc_d : reserveChoice prio3 1 0 {2} {1} = {1} := by
  rw [reserveChoice, stage_zero]
  ext s
  fin_cases s <;> simp [mem_responsiveChoice, rankOrder]

private theorem rc_e : reserveChoice prio3 1 1 {2} {2} = {2} := by
  rw [reserveChoice, stage_one_2]
  ext s
  fin_cases s <;> simp [mem_responsiveChoice, rankOrder]

private theorem rc_f : reserveChoice prio3 1 0 {2} {0} = {0} := by
  rw [reserveChoice, stage_zero]
  ext s
  fin_cases s <;> simp [mem_responsiveChoice, rankOrder]

-- One seat of school `0` is reserved for minorities.
private abbrev res3 : Fin 3 → ℕ := ![1, 0, 0]

private theorem app1 (c : Fin 3) : chain.applicantsOf (fun _ => ∅) c = ![{0}, {1, 2}, ∅] c := by
  ext s; fin_cases s <;> fin_cases c <;> simp [mem_applicantsOf, applyTo_chain]

-- Step 1: school `1` keeps student `1` and rejects student `2`.
private theorem step1 : chain.rejectionsAfter res3 1 = ![∅, ∅, {1}] := by
  rw [rejectionsAfter_succ]
  funext s
  fin_cases s <;> simp [rejectionsAfter, daStep, applyTo_chain, keptBy, app1, rc_a, rc_b]

private theorem app2 (c : Fin 3) : chain.applicantsOf ![∅, ∅, {1}] c = ![{0, 2}, {1}, ∅] c := by
  ext s; fin_cases s <;> fin_cases c <;> simp [mem_applicantsOf, applyTo_chain]

-- Step 2: student `2` applies to school `0`, which keeps her, a new minority applicant, against
-- student `0`, whom it held, and rejects student `0`.
private theorem step2 : chain.rejectionsAfter res3 2 = ![{0}, ∅, {1}] := by
  rw [rejectionsAfter_succ, step1]
  funext s
  fin_cases s <;> simp [daStep, applyTo_chain, keptBy, app2, rc_c, rc_d]

private theorem app3 (c : Fin 3) : chain.applicantsOf ![{0}, ∅, {1}] c = ![{2}, {1}, {0}] c := by
  ext s; fin_cases s <;> fin_cases c <;> simp [mem_applicantsOf, applyTo_chain]

-- Step 3: student `0` applies to school `2`, and nobody is rejected.
private theorem step3 :
    chain.daStep res3 (chain.rejectionsAfter res3 2) = chain.rejectionsAfter res3 2 := by
  rw [step2]
  funext s
  fin_cases s <;> simp [daStep, applyTo_chain, keptBy, app3, rc_e, rc_d, rc_f]

private theorem res3_le : ∀ c, res3 c ≤ chain.cap c := fun c => by fin_cases c <;> decide

-- Each student ends at a school: student `0` at school `2`, student `1` at school `1`, and the
-- minority student `2` at school `0`.
example : (chain.daReservesSteps res3 res3_le).assign = ![some 2, some 1, some 0] := by
  rw [daReservesSteps_assign _ step3, step2]
  funext s
  fin_cases s <;> simp [applyTo_chain]

end MathlibExtTest.GameTheory.Matching.MinorityReservesSteps
