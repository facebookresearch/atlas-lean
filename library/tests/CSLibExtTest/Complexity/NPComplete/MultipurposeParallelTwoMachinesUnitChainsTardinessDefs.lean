/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardinessDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardiness

open MultiPurposeJobShopThreeJobs (Operation opLength IsMPMJobShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultipurposeParallelTwoMachinesUnitChainsMakespan
  (MultipurposeParallelTwoMachinesUnitChainsMakespanInstance)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeParallelTwoMachinesUnitChainsTardinessInstance) :
    multipurposeParallelTwoMachinesUnitChainsTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsTardinessFeasible i := by
  simp [multipurposeParallelTwoMachinesUnitChainsTardinessDec, bitDecode_bitEncode]

/-- No pairs give no precedence cycle. -/
private theorem precWellFormed_nil (n : ℕ) : UnitFlowShopPrecedenceMakespan.PrecWellFormed n [] :=
  ⟨by simp, fun j h => by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    simp [UnitFlowShopPrecedenceMakespan.Prec] at hc⟩

/-- No pairs give no path of pairs. -/
private theorem not_transGen_nil {n : ℕ} (x y : Fin n) :
    ¬ Relation.TransGen (UnitFlowShopPrecedenceMakespan.Prec []) x y := fun h => by
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
  simp [UnitFlowShopPrecedenceMakespan.Prec] at hc

/-- Two machines, two unit jobs both eligible on machine `1`, no pairs, the bound `K` on the
total tardiness, and the due dates `ds`. -/
private abbrev two (K : ℕ) (ds : List ℕ) :
    MultipurposeParallelTwoMachinesUnitChainsTardinessInstance :=
  (((2, [[(1, [1])], [(1, [1])]], K), []), ds)

/-- `two K [d₀, d₁]` is well formed. -/
private theorem two_wellFormed (K d₀ d₁ : ℕ) : WellFormed (two K [d₀, d₁]) := by
  refine ⟨⟨?_, ?_, precWellFormed_nil 2, fun _ a _ h _ => absurd h.1 (not_transGen_nil _ a),
    fun _ a _ h _ => absurd h.1 (not_transGen_nil a _)⟩, rfl⟩
  · dsimp only [two, MultiPurposeJobShopThreeJobs.MPMWellFormed]; decide
  · dsimp only [two]; decide

/-- Jobs at `0` and `1` meet the due dates `1` and `2`: tardiness `0`. -/
private theorem onTime_feasible :
    MultipurposeParallelTwoMachinesUnitChainsTardinessFeasible (two 0 [1, 2]) :=
  ⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    simp [Prec], by unfold opLength; decide⟩

/-- The operation of job `0` in `two 0 [1, 1]`. -/
private abbrev op0 : Operation (two 0 [1, 1]).1.1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- The operation of job `1` in `two 0 [1, 1]`. -/
private abbrev op1 : Operation (two 0 [1, 1]).1.1 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩

/-- Both jobs are due at `1` on the one machine `1`, so one of them is tardy. -/
private theorem late_infeasible :
    ¬ MultipurposeParallelTwoMachinesUnitChainsTardinessFeasible (two 0 [1, 1]) := by
  rintro ⟨a, σ, ⟨ha, hd, -⟩, -, hK⟩
  have hl : ∀ t, opLength (two 0 [1, 1]).1.1 t = 1 := by unfold opLength; decide
  have a0 : a op0 = 1 := by simpa [MultiPurposeJobShopThreeJobs.eligible] using ha op0
  have a1 : a op1 = 1 := by simpa [MultiPurposeJobShopThreeJobs.eligible] using ha op1
  have h := hd op0 op1 (by decide) (a0.trans a1.symm) (by rw [hl]; decide) (by rw [hl]; decide)
  change _ ≤ 0 at hK
  have hz := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hK)
  have k0 := hz op0 (Finset.mem_univ _)
  have k1 := hz op1 (Finset.mem_univ _)
  rw [hl] at k0 k1
  rw [hl, hl] at h
  change _ - 1 = 0 at k0 k1
  omega

/-- The decision problem accepts the encoding of `two 0 [1, 2]`. -/
example : multipurposeParallelTwoMachinesUnitChainsTardinessDec (bitEncode (two 0 [1, 2])) =
    true := by
  simp [multipurposeParallelTwoMachinesUnitChainsTardinessDec, bitDecode_bitEncode, two_wellFormed,
    onTime_feasible]

/-- It rejects the encoding of the well-formed instance `two 0 [1, 1]`. -/
example : WellFormed (two 0 [1, 1]) ∧
    multipurposeParallelTwoMachinesUnitChainsTardinessDec (bitEncode (two 0 [1, 1])) = false :=
  ⟨two_wellFormed _ _ _, by
    simp [multipurposeParallelTwoMachinesUnitChainsTardinessDec, bitDecode_bitEncode,
      late_infeasible]⟩

/-- With the bound `1` one unit of tardiness is allowed. -/
example : MultipurposeParallelTwoMachinesUnitChainsTardinessFeasible (two 1 [1, 1]) :=
  ⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    simp [Prec], by unfold opLength; decide⟩

/-- Malformed: no due dates. A missing due date reads as `0` (`getD`), so with the bound `3`
the feasibility predicate alone accepts the instance. -/
example : MultipurposeParallelTwoMachinesUnitChainsTardinessFeasible (two 3 []) ∧
    ¬ WellFormed (two 3 []) := by
  refine ⟨⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    simp [Prec], by unfold opLength; decide⟩, fun h => absurd h.2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelTwoMachinesUnitChainsTardinessDec [true] = false := by
  have h : bitDecode (α := MultipurposeParallelTwoMachinesUnitChainsTardinessInstance) [true] =
      none := rfl
  simp [multipurposeParallelTwoMachinesUnitChainsTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardiness
