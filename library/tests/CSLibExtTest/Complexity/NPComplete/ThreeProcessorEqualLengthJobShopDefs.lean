/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop

open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : JobShopSchedulingInstance) :
    threeProcessorEqualLengthJobShopDec (bitEncode i) = true ↔
      RestrictedWellFormed i ∧ JobShopSchedulingFeasible i := by
  simp [threeProcessorEqualLengthJobShopDec, bitDecode_bitEncode]

/-- Start times given job by job, in the order of each job's tasks. -/
private def startsOf (s : List (List ℕ)) (i : JobShopSchedulingInstance) (t : Task i) : ℕ :=
  (s.getD t.1 []).getD t.2 0

/-- Three one-task jobs, all of length `1`: two on processor `1`, one on processor `2`;
deadline `D`. -/
private abbrev three (D : ℕ) : JobShopSchedulingInstance := (3, [[(1, 1)], [(1, 1)], [(1, 2)]], D)

/-- All tasks of `three D` have length `1`, so it is an instance of the restriction. -/
private theorem three_restricted {D : ℕ} (hD : 0 < D) : RestrictedWellFormed (three D) := by
  refine ⟨⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, hD⟩, rfl, 1, ?_⟩
  dsimp only
  decide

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
example : threeProcessorEqualLengthJobShopDec (bitEncode (three 2)) = true := by
  simp [threeProcessorEqualLengthJobShopDec, bitDecode_bitEncode, three_restricted,
    three_two_feasible]

/-- It rejects the encoding of the well-formed instance `three 1`. -/
example : RestrictedWellFormed (three 1) ∧
    threeProcessorEqualLengthJobShopDec (bitEncode (three 1)) = false := by
  refine ⟨three_restricted (by decide), ?_⟩
  simp [threeProcessorEqualLengthJobShopDec, bitDecode_bitEncode, three_one_infeasible]

/-- Malformed: tasks of lengths `1` and `2`. The instance is a feasible JOB-SHOP SCHEDULING
instance, so the common-length condition is what rejects it. -/
example : JobShopSchedulingFeasible (3, [[(1, 1)], [(2, 2)]], 2) ∧
    ¬ RestrictedWellFormed (3, [[(1, 1)], [(2, 2)]], 2) ∧
    threeProcessorEqualLengthJobShopDec
      (bitEncode ((3, [[(1, 1)], [(2, 2)]], 2) : JobShopSchedulingInstance)) = false := by
  have hw : ¬ RestrictedWellFormed (3, [[(1, 1)], [(2, 2)]], 2) := by
    rintro ⟨-, -, ℓ, hℓ⟩
    have h1 := hℓ [(1, 1)] (by simp) (1, 1) (by simp)
    have h2 := hℓ [(2, 2)] (by simp) (2, 2) (by simp)
    dsimp only at h1 h2
    omega
  refine ⟨⟨startsOf [[0], [0]] _, by decide, by decide, by decide, by decide⟩, hw, ?_⟩
  simp [threeProcessorEqualLengthJobShopDec, bitDecode_bitEncode, hw]

/-- Malformed: two processors instead of three. -/
example : ¬ RestrictedWellFormed (2, [[(1, 1)], [(1, 1)], [(1, 2)]], 2) :=
  fun h => absurd h.2.1 (by decide)

/-- The common length may be `0`: zero-length tasks form an instance of the restriction. -/
example : RestrictedWellFormed (3, [[(0, 1), (0, 2)]], 1) := by
  refine ⟨by unfold WellFormed; decide, rfl, 0, ?_⟩
  dsimp only
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeProcessorEqualLengthJobShopDec [true] = false := by
  have h : bitDecode (α := JobShopSchedulingInstance) [true] = none := rfl
  simp [threeProcessorEqualLengthJobShopDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop
