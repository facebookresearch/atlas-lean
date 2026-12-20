/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.Contracts.Choice
import MathlibExt.GameTheory.Matching.Contracts.Incentives
import Mathlib.Data.Fin.VecNotation

/-! # Tests for the rural hospitals theorem and truthful reporting with contracts

`cross`: doctors A = 0, B = 1 and hospitals x = 0, y = 1, one contract per pair:
`0 = Ax`, `1 = Ay`, `2 = Bx`, `3 = By`. A prefers x, B prefers y, x prefers B, y prefers A; each
hospital has one position. A third doctor C = 2 with the single contract `4 = Cx` is acceptable
to x only after A and B. Choices are substitutes and satisfy the law of aggregate demand. The
two stable sets `{Ax, By}` (doctor-optimal) and `{Ay, Bx}` (hospital-optimal) match the same
doctors (C is unmatched in both) and fill each hospital once. Doctor A's misreports do not help.

`hm` is Hatfield and Milgrom's market before Theorem 8 (p. 924); `hm'` is display (12), between
Theorems 10 and 11 (p. 925). With doctors and hospitals numbered from `0`, contract `2 * d + h`
names doctor `d` and hospital `h`. In the paper's notation, hospital
h₁ ranks `{d₃} ≻ {d₁, d₂} ≻ {d₁} ≻ {d₂}`, so its choices are substitutes but violate the law of
aggregate demand; h₂ has one position and ranks `d₁ ≻ d₂ ≻ d₃`. In `hm` two stable sets give h₁
one and two contracts and differ in matched doctors, so Theorem 8 needs the law of aggregate
demand. In `hm'` doctor d₂ prefers h₂; truthful reporting leaves d₂ unmatched, and reversing the
ranking gets d₂ the job at h₁, so Theorem 11 needs it too.
-/

namespace MathlibExtTest.GameTheory.Matching.Contracts

open MathlibExt.GameTheory.Matching.Contracts Market

/-! ### A market satisfying the law of aggregate demand -/

private abbrev crossDoctor : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]
private abbrev crossHospital : Fin 5 → Fin 2 := ![0, 1, 0, 1, 0]
private abbrev crossPref : Fin 3 → List (Fin 5) := ![[0, 1], [3, 2], [4]]
private abbrev crossRank : Fin 2 → List (Finset (Fin 5)) := ![[{2}, {0}, {4}], [{1}, {3}]]

private abbrev cross : Market (Fin 3) (Fin 2) (Fin 5) :=
  ofRanked crossDoctor crossHospital crossPref (by decide) crossRank (by decide) (by decide)

private theorem cross_substitutes : cross.Substitutes := by
  unfold Substitutes; decide +kernel

private theorem cross_lad : cross.LawOfAggregateDemand := by
  unfold LawOfAggregateDemand; decide +kernel

/-- The doctor-offering algorithm, run: `{Ax, By}`. -/
private theorem cross_doctorOptimal : cross.doctorOptimal = {0, 3} := by decide +kernel

/-- The hospital-offering algorithm, run: `{Ay, Bx}`. -/
private theorem cross_hospitalOptimal : cross.hospitalOptimal = {1, 2} := by decide +kernel

private theorem cross_stable₁ : cross.IsStable {0, 3} := by unfold Market.IsStable; decide +kernel

private theorem cross_stable₂ : cross.IsStable {1, 2} := by unfold Market.IsStable; decide +kernel

/-- At `{Ay, Cx}` both sides accept their assignments. B is unmatched and x prefers B to C,
so the single contract `Bx` blocks. -/
private theorem cross_C_block :
    cross.IsIndividuallyRational {1, 4} ∧ cross.Blocks {1, 4} 0 {2} := by decide +kernel

private theorem cross_not_stable_C : ¬ cross.IsStable {1, 4} :=
  fun hY => (isStable_iff_not_blocks.mp hY).2 0 {2} cross_C_block.2

/-- If B instead holds `By` as well, hospital y rejects it and B will not join x. -/
example : cross.chooseH {1, 3, 4} = {1, 4} ∧ ¬ cross.Blocks {1, 3, 4} 0 {2} := by decide +kernel

/-- Theorem 8 applied to the two different stable sets. -/
private theorem cross_card_choose :
    ∀ h, (cross.choose h {0, 3}).card = (cross.choose h {1, 2}).card :=
  card_choose_eq_of_isStable cross_substitutes cross_lad cross_stable₁ cross_stable₂

private theorem cross_image_doctor :
    ({0, 3} : Finset (Fin 5)).image cross.doctor = ({1, 2} : Finset (Fin 5)).image cross.doctor :=
  image_doctor_eq_of_isStable cross_substitutes cross_lad cross_stable₁ cross_stable₂

/-- The unmatched doctor C is unmatched at every stable set. -/
private theorem cross_C_unmatched {Y : Finset (Fin 5)} (hY : cross.IsStable Y) :
    cross.doctorChoice 2 Y = none := by
  have h := doctorChoice_isSome_iff_of_isStable cross_substitutes cross_lad hY cross_stable₁ 2
  have h₀ : cross.doctorChoice 2 {0, 3} = none := by decide +kernel
  rw [h₀] at h
  simpa using h

/-- Theorem 11: no report of A beats truth for A, in A's true order. -/
private theorem cross_truthful (l : List (Fin 5)) (hl : ∀ x ∈ l, cross.doctor x = 0) :
    cross.doctorChoice 0 (cross.doctorOptimal ∪ (cross.withPref 0 l hl).doctorOptimal) =
      cross.doctorChoice 0 cross.doctorOptimal :=
  doctorChoice_doctorOptimal_union cross_substitutes cross_lad 0 l hl

/-- Reporting y first (`[Ay, Ax]`) gives A the contract `Ay`, worse than its truthful `Ax`. -/
private theorem cross_report_yx : (cross.withPref 0 [1, 0] (by decide)).doctorOptimal = {1, 2} := by
  decide +kernel

/-- Theorem 10 at that report: reporting `[Ay]` alone also gives A the contract `Ay`. -/
private theorem cross_singleton : 1 ∈ (cross.withPref 0 [1] (by decide)).doctorOptimal :=
  mem_doctorOptimal_withPref_singleton cross_substitutes
    (show 1 ∈ (cross.withPref 0 [1, 0] (by decide)).doctorOptimal by decide +kernel) rfl

/-- Theorem 11 at that report, in ranks of A's true list `[Ax, Ay]`. -/
private theorem cross_rank : ∃ w ∈ cross.doctorOptimal, cross.doctor w = 0 ∧
    (cross.dpref 0).idxOf w ≤ (cross.dpref 0).idxOf 1 :=
  exists_idxOf_le_of_mem_doctorOptimal_withPref cross_substitutes cross_lad
    (l := [1, 0]) (hl := by decide)
    (show 1 ∈ (cross.withPref 0 [1, 0] (by decide)).doctorOptimal by decide +kernel) rfl
    (by decide)

/-- Truncating A's true list `[Ax, Ay]` at `Ax` yields `[Ax]`; running DA with that report
still assigns `Ax` and `By`. -/
private theorem cross_truncate :
    cross.truncate 0 0 = [0] ∧
      (cross.withPref 0 (cross.truncate 0 0) truncate_doctor).doctorOptimal = {0, 3} := by
  decide +kernel

/-- A cutoff uses first-occurrence ranks, not a prefix of list entries when entries repeat. -/
example : (cross.withPref 0 [0, 1, 0] (by decide)).truncate 0 0 = [0, 0] := by decide +kernel

/-! ### Hatfield and Milgrom's examples without the law of aggregate demand -/

private abbrev hmDoctor : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
private abbrev hmHospital : Fin 6 → Fin 2 := ![0, 1, 0, 1, 0, 1]
private abbrev hmRank : Fin 2 → List (Finset (Fin 6)) :=
  ![[{4}, {0, 2}, {0}, {2}], [{1}, {3}, {5}]]

/-- d₁ and d₂ prefer h₁, d₃ prefers h₂. -/
private abbrev hm : Market (Fin 3) (Fin 2) (Fin 6) :=
  ofRanked hmDoctor hmHospital ![[0, 1], [2, 3], [5, 4]] (by decide) hmRank (by decide)
    (by decide)

/-- As `hm`, but d₂ prefers h₂. -/
private abbrev hm' : Market (Fin 3) (Fin 2) (Fin 6) :=
  ofRanked hmDoctor hmHospital ![[0, 1], [3, 2], [5, 4]] (by decide) hmRank (by decide)
    (by decide)

private theorem hm_substitutes : hm.Substitutes := by unfold Substitutes; decide +kernel

/-- Adding `d₃h₁` to `{d₁h₁, d₂h₁}` makes h₁ sign one contract instead of two. -/
private theorem hm_choose_card :
    (hm.choose 0 {0, 2}).card = 2 ∧ (hm.choose 0 {0, 2, 4}).card = 1 := by
  decide +kernel

private theorem hm_not_lad : ¬ hm.LawOfAggregateDemand := fun h => by
  have := h 0 {0, 2} {0, 2, 4} (by decide)
  revert this; decide +kernel

/-- Without the law of aggregate demand, Theorem 8's conclusion fails: two stable sets in which
h₁ signs different numbers of contracts and d₂ is matched in only one. -/
private theorem hm_rural_fails : hm.IsStable {1, 4} ∧ hm.IsStable {0, 2, 5} ∧
    (hm.choose 0 {1, 4}).card = 1 ∧ (hm.choose 0 {0, 2, 5}).card = 2 ∧
    hm.doctorChoice 1 {1, 4} = none ∧ hm.doctorChoice 1 {0, 2, 5} = some 2 := by
  unfold Market.IsStable; decide +kernel

private theorem hm'_substitutes : hm'.Substitutes := by unfold Substitutes; decide +kernel

/-- Truthful reporting leaves d₂ unmatched in `hm'`. -/
private theorem hm'_doctorOptimal : hm'.doctorOptimal = {1, 4} := by decide +kernel

/-- Reversing d₂'s list gets d₂ the job at h₁. -/
private theorem hm'_report : (hm'.withPref 1 [2, 3] (by decide)).doctorOptimal = {0, 2, 5} := by
  decide +kernel

/-- Without the law of aggregate demand, Theorem 11's conclusion fails: d₂'s true choice from
both outcomes is the manipulated one. -/
private theorem hm'_manipulation :
    hm'.doctorChoice 1 (hm'.doctorOptimal ∪ (hm'.withPref 1 [2, 3] (by decide)).doctorOptimal) ≠
      hm'.doctorChoice 1 hm'.doctorOptimal := by
  decide +kernel

/-! ### A reported contract outside the true acceptable list -/

private abbrev emptyTrue : Market Unit Unit (Fin 1) :=
  ofRanked (fun _ => ()) (fun _ => ()) (fun _ => []) (by decide)
    (fun _ => [{0}]) (by decide) (by decide)

private abbrev onlyReport := emptyTrue.withPref () [0] (by decide)

private theorem emptyTrue_substitutes : emptyTrue.Substitutes := by
  unfold Substitutes; decide +kernel
private theorem emptyTrue_lad : emptyTrue.LawOfAggregateDemand := by
  unfold LawOfAggregateDemand; decide +kernel

/-- Listing a truly unacceptable contract obtains it, whereas truthful reporting leaves the doctor
unmatched. Evaluating the two outcomes with the true list still selects no contract. -/
example : emptyTrue.doctorOptimal = ∅ ∧ onlyReport.doctorOptimal = {0} ∧
    emptyTrue.doctorChoice () (emptyTrue.doctorOptimal ∪ onlyReport.doctorOptimal) = none ∧
    onlyReport.doctorChoice () onlyReport.doctorOptimal = some 0 := by decide +kernel

example : emptyTrue.doctorChoice () (emptyTrue.doctorOptimal ∪ onlyReport.doctorOptimal) =
    emptyTrue.doctorChoice () emptyTrue.doctorOptimal :=
  doctorChoice_doctorOptimal_union emptyTrue_substitutes emptyTrue_lad () [0] (by decide)

end MathlibExtTest.GameTheory.Matching.Contracts
