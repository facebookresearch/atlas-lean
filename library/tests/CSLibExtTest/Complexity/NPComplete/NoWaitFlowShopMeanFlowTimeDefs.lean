/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTimeDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTime

open NoWaitFlowShopScheduling (NoWaitFlowShopSchedulingInstance WellFormed taskLength)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : NoWaitFlowShopSchedulingInstance) :
    noWaitFlowShopMeanFlowTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ NoWaitFlowShopMeanFlowTimeFeasible i := by
  simp [noWaitFlowShopMeanFlowTimeDec, bitDecode_bitEncode]

/-- One processor, two unit jobs, and the bound `K` (on every completion time and on their
sum). -/
private abbrev two (K : ℕ) : NoWaitFlowShopSchedulingInstance := (1, [[1], [1]], K)

/-- The jobs at `0` and `1`: completion times `1 + 2 = 3`. -/
private theorem three_feasible : NoWaitFlowShopMeanFlowTimeFeasible (two 3) := by
  have hq : ∀ x y : Fin (two 3).1, x = y := by decide
  refine ⟨fun _ j => j, ⟨⟨by decide, by unfold taskLength; decide,
    fun j q q' hne => absurd (hq q q') hne, by unfold taskLength; decide⟩, fun j q q' hs => ?_⟩,
    fun j q q' hs => ?_, fun q _ => ?_⟩
  · have := q'.isLt; dsimp only [two] at this; omega
  · have := q'.isLt; dsimp only [two] at this; omega
  · revert q; unfold taskLength; decide

/-- The two jobs start at different times on the one processor, so the completion times sum to
`1 + 2` or more. -/
private theorem two_infeasible : ¬ NoWaitFlowShopMeanFlowTimeFeasible (two 2) := by
  rintro ⟨σ, ⟨⟨hinj, -, -, -⟩, -⟩, -, hs⟩
  have ht : ∀ q j, taskLength (two 2) q j = 1 := by decide
  have hsum := (Finset.sum_le_sum_of_subset (f := fun j => σ 0 j + taskLength (two 2) 0 j)
    (Finset.subset_univ {0, 1})).trans (hs 0 rfl)
  rw [Finset.sum_pair (by decide), ht, ht] at hsum
  have hne : σ 0 0 ≠ σ 0 1 := fun h => absurd (hinj 0 h) (by decide)
  change _ ≤ 2 at hsum
  omega

/-- The decision problem accepts the encoding of `two 3`. -/
example : noWaitFlowShopMeanFlowTimeDec (bitEncode (two 3)) = true := by
  have hw : WellFormed (two 3) := by unfold WellFormed; decide
  simp [noWaitFlowShopMeanFlowTimeDec, bitDecode_bitEncode, hw, three_feasible]

/-- It rejects the encoding of the well-formed instance `two 2`. -/
example : WellFormed (two 2) ∧ noWaitFlowShopMeanFlowTimeDec (bitEncode (two 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [noWaitFlowShopMeanFlowTimeDec, bitDecode_bitEncode, two_infeasible]

/-- Malformed: a job with two task lengths on one processor. Only the first is read, so the
feasibility predicate alone accepts the instance. -/
example : NoWaitFlowShopMeanFlowTimeFeasible (1, [[1, 5]], 1) ∧
    ¬ WellFormed ((1, [[1, 5]], 1) : NoWaitFlowShopSchedulingInstance) := by
  have hq : ∀ x y : Fin 1, x = y := by decide
  refine ⟨⟨fun _ _ => 0, ⟨⟨by decide, by unfold taskLength; decide,
    fun j q q' hne => absurd (hq q q') hne, by unfold taskLength; decide⟩, fun j q q' hs => ?_⟩,
    fun j q q' hs => ?_, fun q _ => ?_⟩, fun h => absurd h.2.1 (by decide)⟩
  · have := q'.isLt; omega
  · have := q'.isLt; omega
  · revert q; unfold taskLength; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : noWaitFlowShopMeanFlowTimeDec [true] = false := by
  have h : bitDecode (α := NoWaitFlowShopSchedulingInstance) [true] = none := rfl
  simp [noWaitFlowShopMeanFlowTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTime
