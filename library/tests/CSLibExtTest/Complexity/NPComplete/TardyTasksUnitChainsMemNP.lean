/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsMemNP

/-!
# Certificates for unit tasks with chain precedences

One verifier accepts a short certificate even when the given schedule has idle time,
and rejects every short certificate for a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.TardyTasksUnitChainsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains
open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
  (IsOneProcessorSchedule)

example : tardyTasksUnitChainsDec ∈ Cslib.Complexity.NP := tardyTasksUnitChains_mem_NP

-- Starting at 0 and 100 meets the first deadline and misses the second one.
private abbrev jobs : TardyTasksUnitChainsInstance := ([1, 1], [(0, 1)], 1)

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode jobs).length ∧ v (bitEncode jobs, w) = true) ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → v ([true], w) = false := by
  obtain ⟨p, v, hv, hs⟩ := tardyTasksUnitChains_mem_NP
  refine ⟨p, v, hv, (hs _).mp ?_, ?_⟩
  · have hw : WellFormed jobs :=
      ⟨by decide, by decide, by decide, by decide,
        { irrefl := by unfold Prec; decide, trans := by unfold Prec; decide },
        by unfold ImmediatePredecessor Prec; decide, by unfold ImmediatePredecessor Prec; decide⟩
    have hf : TardyTasksUnitChainsFeasible jobs :=
      ⟨fun t => if t.val = 0 then 0 else 100, by unfold IsOneProcessorSchedule; decide,
        by unfold Prec; decide, by decide⟩
    simp [tardyTasksUnitChainsDec, hw, hf, bitDecode_bitEncode]
  · intro w hw
    by_contra! he
    have h := (hs [true]).mpr ⟨w, hw, by simpa using he⟩
    have hbad : bitDecode (α := TardyTasksUnitChainsInstance) [true] = none := rfl
    simp [tardyTasksUnitChainsDec, hbad] at h

end CSLibExtTest.Complexity.NPComplete.TardyTasksUnitChainsMemNP
