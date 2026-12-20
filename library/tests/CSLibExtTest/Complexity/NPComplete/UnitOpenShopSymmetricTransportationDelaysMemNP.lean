/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelaysMemNP

/-! # Tests for NP membership of the unit open shop with symmetric delays -/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays

open MetaMathlibExt.BitstringEncoding

-- The same verifier admits a short witness for an empty shop with one machine and
-- rejects all short witnesses for the truncated encoding.
example :
    let x := bitEncode (((1, [], 1), [[0]]) : UnitOpenShopSymmetricTransportationDelaysInstance)
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), ComplexityTheory.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false := by
  intro x
  obtain ⟨p, R, hR, h⟩ := unitOpenShopSymmetricTransportationDelays_mem_NP
  refine ⟨p, R, hR, (h x).mp ?_, ?_⟩
  · simp only [x, unitOpenShopSymmetricTransportationDelaysDec, bitDecode_bitEncode,
      decide_eq_true_eq]
    refine ⟨⟨by unfold NoWaitFlowShopScheduling.WellFormed; decide, by decide, rfl,
      by decide, by decide, by decide⟩, fun _ _ => 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro _ j
      exact Fin.elim0 j
    · intro _ j
      exact Fin.elim0 j
    · intro j
      exact Fin.elim0 j
    · intro _ j
      exact Fin.elim0 j
    · intro j
      exact Fin.elim0 j
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro ha
    have := (h [true]).mpr ⟨w, hw, ha⟩
    change false = true at this
    contradiction

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays
