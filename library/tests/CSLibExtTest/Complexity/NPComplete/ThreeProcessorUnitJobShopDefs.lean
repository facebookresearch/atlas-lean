/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop

open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : JobShopSchedulingInstance) :
    threeProcessorUnitJobShopDec (bitEncode i) = true ↔
      RestrictedWellFormed i ∧ JobShopSchedulingFeasible i := by
  simp [threeProcessorUnitJobShopDec, bitDecode_bitEncode]

/-- Start times given job by job, in the order of each job's tasks. -/
private def startsOf (s : List (List ℕ)) (i : JobShopSchedulingInstance)
    (t : JobShopScheduling.Task i) : ℕ :=
  (s.getD t.1 []).getD t.2 0

/-- Three one-task jobs of length `1`: two on processor `1`, one on processor `2`; bound `D`. -/
private abbrev three (D : ℕ) : JobShopSchedulingInstance := (3, [[(1, 1)], [(1, 1)], [(1, 2)]], D)

/-- All tasks of `three D` have length `1`. -/
private theorem three_restricted {D : ℕ} (hD : 0 < D) : RestrictedWellFormed (three D) := by
  refine ⟨⟨⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, hD⟩, rfl, 1, ?_⟩, ?_⟩ <;> dsimp only <;> decide

/-- The two processor-`1` jobs run on `[0, 1)` and `[1, 2)`, the third on `[0, 1)`. -/
private theorem three_two_feasible : JobShopSchedulingFeasible (three 2) :=
  ⟨startsOf [[0], [1], [0]] (three 2), by decide, by decide, by decide, by decide⟩

/-- Deadline `1` needs both processor-`1` jobs to start at `0`, which one processor cannot do. -/
private theorem three_one_infeasible : ¬ JobShopSchedulingFeasible (three 1) := by
  rintro ⟨σ, hinj, -, -, hd⟩
  have a := hd ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have b := hd ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 1 ≤ 1 at a
  change σ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ + 1 ≤ 1 at b
  exact absurd (hinj ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ rfl
    (by omega)) (by decide)

/-- The decision problem accepts the encoding of `three 2`. -/
example : threeProcessorUnitJobShopDec (bitEncode (three 2)) = true := by
  simp [threeProcessorUnitJobShopDec, bitDecode_bitEncode, three_restricted, three_two_feasible]

/-- It rejects the encoding of the well-formed instance `three 1`. -/
example : RestrictedWellFormed (three 1) ∧
    threeProcessorUnitJobShopDec (bitEncode (three 1)) = false := by
  refine ⟨three_restricted (by decide), ?_⟩
  simp [threeProcessorUnitJobShopDec, bitDecode_bitEncode, three_one_infeasible]

/-- Malformed: one task of length `2`. All task lengths are equal and a schedule exists, so the
unit-length condition is what rejects the instance. -/
example : ThreeProcessorEqualLengthJobShop.RestrictedWellFormed (3, [[(2, 1)]], 2) ∧
    JobShopSchedulingFeasible (3, [[(2, 1)]], 2) ∧
    ¬ RestrictedWellFormed (3, [[(2, 1)]], 2) ∧
    threeProcessorUnitJobShopDec
      (bitEncode ((3, [[(2, 1)]], 2) : JobShopSchedulingInstance)) = false := by
  have hw : ¬ RestrictedWellFormed (3, [[(2, 1)]], 2) := fun h => by
    simpa using h.2
  refine ⟨⟨by unfold WellFormed; decide, rfl, 2, by decide⟩,
    ⟨startsOf [[0]] _, by decide, by decide, by decide, by decide⟩, hw, ?_⟩
  simp [threeProcessorUnitJobShopDec, bitDecode_bitEncode, hw]

/-- Malformed: two processors instead of three. -/
example : ¬ RestrictedWellFormed (2, [[(1, 1)], [(1, 1)], [(1, 2)]], 2) :=
  fun h => absurd h.1.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeProcessorUnitJobShopDec [true] = false := by
  have h : bitDecode (α := JobShopSchedulingInstance) [true] = none := rfl
  simp [threeProcessorUnitJobShopDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop
