/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeFlowShopPrecedenceMakespanInstance) :
    multipurposeFlowShopPrecedenceMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeFlowShopPrecedenceMakespanFeasible i := by
  simp [multipurposeFlowShopPrecedenceMakespanDec, bitDecode_bitEncode]

/-- The empty relation is a strict order. -/
private theorem strictOrder_nil (n : ℕ) : IsStrictOrder (Fin n) (Prec []) where
  irrefl a h := by simp [Prec] at h
  trans a b c h := by simp [Prec] at h

/-- The single pair `0 → 1` is a strict order. -/
private theorem strictOrder_arc (n : ℕ) : IsStrictOrder (Fin n) (Prec [(0, 1)]) where
  irrefl a h := by simp [Prec] at h; omega
  trans a b c h h' := by simp [Prec] at h h'; omega

/-- Two unit jobs `0 → 1` on one machine, one stage, and the bound `K`. -/
private abbrev chain (K : ℕ) : MultipurposeFlowShopPrecedenceMakespanInstance :=
  (1, [[0]], [[1], [1]], [(0, 1)], K)

/-- `chain K` is well formed. -/
private theorem chain_wellFormed (K : ℕ) : WellFormed (chain K) := by
  refine ⟨?_, ?_, ?_, ⟨?_, strictOrder_arc 2⟩⟩ <;> dsimp only [chain, StagesWellFormed] <;> decide

/-- Job `0` at time `0`, job `1` at time `1`: makespan `2`. -/
private theorem chain_two_feasible : MultipurposeFlowShopPrecedenceMakespanFeasible (chain 2) :=
  ⟨fun j _ => j, fun _ _ => 0, by
    unfold IsPrecedenceSchedule IsMPMFlowShopSchedule completionTime Prec; decide, by
    unfold completionTime; decide⟩

/-- Job `1` cannot start before job `0` completes, at `1` or later, so it completes at `2` or
later. -/
private theorem chain_one_infeasible :
    ¬ MultipurposeFlowShopPrecedenceMakespanFeasible (chain 1) := by
  rintro ⟨σ, a, ⟨-, hprec⟩, hK⟩
  have c0 := (Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)).trans_eq rfl
  have c1 := (Finset.le_sup (f := fun s => σ 1 s + 1) (Finset.mem_univ 0)).trans (hK 1)
  have hp := (hprec 0 1 (by simp [Prec]) 0)
  have := c0.trans hp
  simp only at c1 this
  omega

/-- The decision problem accepts the encoding of `chain 2`. -/
example : multipurposeFlowShopPrecedenceMakespanDec (bitEncode (chain 2)) = true := by
  simp [multipurposeFlowShopPrecedenceMakespanDec, bitDecode_bitEncode, chain_wellFormed,
    chain_two_feasible]

/-- It rejects the encoding of the well-formed instance `chain 1`. -/
example : WellFormed (chain 1) ∧
    multipurposeFlowShopPrecedenceMakespanDec (bitEncode (chain 1)) = false :=
  ⟨chain_wellFormed 1, by
    simp [multipurposeFlowShopPrecedenceMakespanDec, bitDecode_bitEncode, chain_one_infeasible]⟩

/-- Listing both `0 → 1` and `1 → 0` is not a precedence relation: transitivity would give
`0 → 0`. -/
example : ¬ PrecedenceWellFormed 2 [(0, 1), (1, 0)] := by
  rintro ⟨-, h⟩
  exact h.irrefl 0 (h.trans 0 1 0 (by simp [Prec]) (by simp [Prec]))

/-- The listed pairs must be transitively closed: `0 → 1 → 2` without `0 → 2` is rejected. -/
example : ¬ PrecedenceWellFormed 3 [(0, 1), (1, 2)] := by
  rintro ⟨-, h⟩
  have := h.trans 0 1 2 (by simp [Prec]) (by simp [Prec])
  simp [Prec] at this

/-- In a flow shop the stages of a job run in order: stage `1` before stage `0` is rejected. -/
example : ¬ IsMPMFlowShopSchedule (n := 1) 2 [[0], [1]] (fun _ _ => 1) (fun _ s => 1 - s)
    (fun _ s => s) := by
  unfold IsMPMFlowShopSchedule; decide

/-- Malformed: a processing time `2`. The feasibility predicate uses unit times and accepts the
instance; `WellFormed` rejects it. -/
example : MultipurposeFlowShopPrecedenceMakespanFeasible (1, [[0]], [[2], [1]], [(0, 1)], 2) ∧
    ¬ WellFormed ((1, [[0]], [[2], [1]], [(0, 1)], 2) :
      MultipurposeFlowShopPrecedenceMakespanInstance) ∧
    multipurposeFlowShopPrecedenceMakespanDec (bitEncode ((1, [[0]], [[2], [1]], [(0, 1)], 2) :
      MultipurposeFlowShopPrecedenceMakespanInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0]], [[2], [1]], [(0, 1)], 2) :
      MultipurposeFlowShopPrecedenceMakespanInstance) := fun h => absurd h.2.2.1 (by decide)
  refine ⟨chain_two_feasible, hw, ?_⟩
  simp [multipurposeFlowShopPrecedenceMakespanDec, bitDecode_bitEncode, hw]

/-- Malformed: two stages with the same machine set. -/
example : ¬ StagesWellFormed 1 [[0], [0]] := by unfold StagesWellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeFlowShopPrecedenceMakespanDec [true] = false := by
  have h : bitDecode (α := MultipurposeFlowShopPrecedenceMakespanInstance) [true] = none := rfl
  simp [multipurposeFlowShopPrecedenceMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan
