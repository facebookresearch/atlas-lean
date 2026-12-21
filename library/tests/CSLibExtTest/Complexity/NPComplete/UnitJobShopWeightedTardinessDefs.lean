/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitJobShopWeightedTardinessDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.UnitJobShopWeightedTardiness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open JobShopScheduling (JobShopSchedulingInstance)

/-- Two processors and two one-task jobs, each a unit task on processor `1`, with
due date and weight `(1, 1)` each; bound `K`. -/
private abbrev twoJobs (K : ℕ) : UnitJobShopWeightedTardinessInstance :=
  ((2, [[(1, 1)], [(1, 1)]], K), [(1, 1), (1, 1)])

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : UnitJobShopWeightedTardinessInstance) :
    unitJobShopWeightedTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitJobShopWeightedTardinessFeasible i := by
  simp [unitJobShopWeightedTardinessDec, bitDecode_bitEncode]

/-- A missing pair reads as `(0, 0)` (`List.getD`): due date `0` and weight `0`. -/
example : (([] : List (ℕ × ℕ)).getD 0 (0, 0)) = (0, 0) := rfl

/-- Job `j` starts at time `j`: only job `1` is late, by `1`. -/
private theorem twoJobs_yes : UnitJobShopWeightedTardinessFeasible (twoJobs 1) :=
  ⟨fun t => t.1.1, by decide, by decide, by decide, fun j => j.1 + 1, by decide,
    by decide⟩

/-- Bound `0` needs both jobs done by time `1` on processor `1`, which a one-processor
schedule forbids. -/
private theorem twoJobs_no : ¬ UnitJobShopWeightedTardinessFeasible (twoJobs 0) := by
  rintro ⟨σ, hinj, -, -, C, hC, hsum⟩
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change ∑ j : Fin 2, (([(1, 1), (1, 1)] : List (ℕ × ℕ)).getD j (0, 0)).2 *
      (C j - (([(1, 1), (1, 1)] : List (ℕ × ℕ)).getD j (0, 0)).1) ≤ 0 at hsum
  rw [Fin.sum_univ_two] at hsum
  change 1 * (C 0 - 1) + 1 * (C 1 - 1) ≤ 0 at hsum
  change C 0 = σ _ + 1 at c0
  change C 1 = σ _ + 1 at c1
  exact absurd (hinj ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ rfl
    (by omega)) (by decide)

/-- Tardiness truncates at zero: a job finishing at time `1` with due date `5` costs nothing,
whatever its weight. -/
example : UnitJobShopWeightedTardinessFeasible ((2, [[(1, 1)]], 0), [(5, 3)]) :=
  ⟨fun _ => 0, by decide, by decide, by decide, fun _ => 1, by decide, by decide⟩

/-- The decision problem accepts the encoding of `twoJobs 1`. -/
example : unitJobShopWeightedTardinessDec (bitEncode (twoJobs 1)) = true := by
  have hw : WellFormed (twoJobs 1) := by unfold WellFormed; decide
  simp [unitJobShopWeightedTardinessDec, bitDecode_bitEncode, hw, twoJobs_yes]

/-- It rejects the encoding of the well-formed instance `twoJobs 0`. -/
example : WellFormed (twoJobs 0) ∧
    unitJobShopWeightedTardinessDec (bitEncode (twoJobs 0)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [unitJobShopWeightedTardinessDec, bitDecode_bitEncode, twoJobs_no]

/-- Malformed but feasible: with no pairs listed every job weighs `0`, so the bound `0` holds,
and the decision problem rejects the instance only through `WellFormed`. -/
example : UnitJobShopWeightedTardinessFeasible ((2, [[(1, 1)]], 0), []) ∧
    unitJobShopWeightedTardinessDec
      (bitEncode (((2, [[(1, 1)]], 0), []) : UnitJobShopWeightedTardinessInstance)) = false := by
  have hw : ¬ WellFormed (((2, [[(1, 1)]], 0), []) : UnitJobShopWeightedTardinessInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, by decide, by decide, fun _ => 1,
    by decide, by decide⟩, ?_⟩
  simp [unitJobShopWeightedTardinessDec, bitDecode_bitEncode, hw]

/-- Malformed: three processors, a task on processor `3`, a task of length `2`, or two
consecutive tasks of a job on one processor. -/
example : ¬ WellFormed (((3, [[(1, 1)]], 1), [(1, 1)]) : UnitJobShopWeightedTardinessInstance) ∧
    ¬ WellFormed (((2, [[(1, 3)]], 1), [(1, 1)]) : UnitJobShopWeightedTardinessInstance) ∧
    ¬ WellFormed (((2, [[(2, 1)]], 1), [(1, 1)]) : UnitJobShopWeightedTardinessInstance) ∧
    ¬ WellFormed (((2, [[(1, 1), (1, 1)]], 1), [(1, 1)]) :
      UnitJobShopWeightedTardinessInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitJobShopWeightedTardinessDec [true] = false := by
  have h : bitDecode (α := UnitJobShopWeightedTardinessInstance) [true] = none := rfl
  simp [unitJobShopWeightedTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitJobShopWeightedTardiness
