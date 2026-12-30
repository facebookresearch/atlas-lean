/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysHardness
import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import Mathlib.Tactic.FinCases

/-! # The reduction on balanced and unbalanced groups of four -/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays

open Finset Cslib.Complexity

/-- The reduction composes with Cook–Levin and the existing membership proof. -/
example : NPComplete unitFlowShopTransportationDelaysDec :=
  NPComplete.mk unitFlowShopTransportationDelays_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_unitFlowShopTransportationDelays)

/-- Each residue class can take two short jumps and two long ones. -/
example : UnitFlowShopTransportationDelaysFeasible (fromBins [1, 1, 1, 1, 2, 2, 2, 2] 2 6) := by
  apply (fromBins_iff _ _ _ (by decide) rfl rfl).mpr
  refine ⟨fun i => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩ <;>
    intro b <;> fin_cases b <;> decide

/-- Equal sums alone would allow `5 + 1` against six ones. The offset rules this out. -/
example : ¬ UnitFlowShopTransportationDelaysFeasible (fromBins [1, 1, 1, 1, 1, 1, 1, 5] 2 6) := by
  rw [fromBins_iff _ _ _ (by decide) rfl rfl]
  rintro ⟨bin, hc, hs⟩
  let as := [1, 1, 1, 1, 1, 1, 1, 5]
  let last : Fin as.length := ⟨7, by decide⟩
  let S := univ.filter fun i => bin i = bin last
  have mem : last ∈ S := by simp [S]
  have card : (S.erase last).card = 3 := by rw [card_erase_of_mem mem, hc]
  have lower : 3 ≤ ∑ i ∈ S.erase last, as.get i := by
    have pos : ∀ i : Fin as.length, 1 ≤ as.get i := by decide
    simpa [card] using sum_le_sum (s := S.erase last) (fun i _ => pos i)
  have sum : ∑ i ∈ S, as.get i = 6 := hs _
  rw [← add_sum_erase S as.get mem, show as.get last = 5 by rfl] at sum
  omega

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays
