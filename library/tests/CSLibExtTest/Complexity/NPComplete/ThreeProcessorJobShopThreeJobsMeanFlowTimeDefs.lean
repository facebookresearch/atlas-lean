/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime

open JobShopScheduling (JobShopSchedulingInstance Task)
open ThreeProcessorJobShopThreeJobs (RestrictedWellFormed)
open TwoProcessorJobShopMeanFlowTime (TwoProcessorJobShopMeanFlowTimeFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : JobShopSchedulingInstance) :
    threeProcessorJobShopThreeJobsMeanFlowTimeDec (bitEncode i) = true ↔
      RestrictedWellFormed i ∧ TwoProcessorJobShopMeanFlowTimeFeasible i := by
  simp [threeProcessorJobShopThreeJobsMeanFlowTimeDec, bitDecode_bitEncode]

/-- Start times given job by job, in the order of each job's tasks. -/
private def startsOf (s : List (List ℕ)) (i : JobShopSchedulingInstance) (t : Task i) : ℕ :=
  (s.getD t.1 []).getD t.2 0

/-- Three one-task jobs of length `1` on processors `1`, `1` and `2`; bound `K` on the total
completion time, on `m` processors. -/
private abbrev three (m K : ℕ) : JobShopSchedulingInstance :=
  (m, [[(1, 1)], [(1, 1)], [(1, 2)]], K)

/-- Starting the jobs at `0`, `1` and `0` gives completion times `1 + 2 + 1 = 4`. -/
private theorem three_four_feasible : TwoProcessorJobShopMeanFlowTimeFeasible (three 3 4) :=
  ⟨startsOf [[0], [1], [0]] _, by decide, by decide, by decide, fun j => [1, 2, 1].getD j 0,
    by decide, by decide⟩

/-- Total `3` forces every job to complete at `1`, so both processor-`1` jobs start at `0`. -/
private theorem three_three_infeasible : ¬ TwoProcessorJobShopMeanFlowTimeFeasible (three 3 3) := by
  rintro ⟨σ, hinj, -, -, C, hC, hsum⟩
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  have c2 := hC ⟨2, by decide⟩ ⟨0, by decide⟩ rfl
  change C ⟨0, by decide⟩ = σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 1 at c0
  change C ⟨1, by decide⟩ = σ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ + 1 at c1
  change C ⟨2, by decide⟩ = σ ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩ + 1 at c2
  change ∑ j : Fin 3, C j ≤ 3 at hsum
  rw [Fin.sum_univ_three] at hsum
  change C ⟨0, by decide⟩ + C ⟨1, by decide⟩ + C ⟨2, by decide⟩ ≤ 3 at hsum
  exact absurd (hinj ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ rfl
    (by omega)) (by decide)

/-- The decision problem accepts the encoding of `three 3 4`. -/
example : threeProcessorJobShopThreeJobsMeanFlowTimeDec (bitEncode (three 3 4)) = true := by
  have hw : RestrictedWellFormed (three 3 4) := ⟨by unfold JobShopScheduling.WellFormed; decide,
    rfl, rfl⟩
  simp [threeProcessorJobShopThreeJobsMeanFlowTimeDec, bitDecode_bitEncode, hw,
    three_four_feasible]

/-- It rejects the encoding of the well-formed instance `three 3 3`. -/
example : RestrictedWellFormed (three 3 3) ∧
    threeProcessorJobShopThreeJobsMeanFlowTimeDec (bitEncode (three 3 3)) = false := by
  refine ⟨⟨by unfold JobShopScheduling.WellFormed; decide, rfl, rfl⟩, ?_⟩
  simp [threeProcessorJobShopThreeJobsMeanFlowTimeDec, bitDecode_bitEncode,
    three_three_infeasible]

/-- Malformed: two processors. The total-completion-time predicate does not read `m`, so it
accepts `three 2 4`; the restriction to `m = 3` is what rejects it. -/
example : TwoProcessorJobShopMeanFlowTimeFeasible (three 2 4) ∧
    ¬ RestrictedWellFormed (three 2 4) ∧
    threeProcessorJobShopThreeJobsMeanFlowTimeDec (bitEncode (three 2 4)) = false := by
  have hw : ¬ RestrictedWellFormed (three 2 4) := fun h => absurd h.2.1 (by decide)
  refine ⟨⟨startsOf [[0], [1], [0]] _, by decide, by decide, by decide,
    fun j => [1, 2, 1].getD j 0, by decide, by decide⟩, hw, ?_⟩
  simp [threeProcessorJobShopThreeJobsMeanFlowTimeDec, bitDecode_bitEncode, hw]

/-- Malformed: two jobs instead of three, and bound `0`. -/
example : ¬ RestrictedWellFormed (3, [[(1, 1)], [(1, 2)]], 4) ∧
    ¬ RestrictedWellFormed (three 3 0) := by
  refine ⟨fun h => absurd h.2.2 (by decide), fun h => absurd h.1 ?_⟩
  unfold JobShopScheduling.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeProcessorJobShopThreeJobsMeanFlowTimeDec [true] = false := by
  have h : bitDecode (α := JobShopSchedulingInstance) [true] = none := rfl
  simp [threeProcessorJobShopThreeJobsMeanFlowTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime
