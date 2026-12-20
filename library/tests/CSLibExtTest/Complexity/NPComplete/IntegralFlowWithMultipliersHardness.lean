/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntegralFlowWithMultipliersHardness
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete

/-! # Tests for the reduction to INTEGRAL FLOW WITH MULTIPLIERS -/

namespace CSLibExtTest.Complexity.NPComplete.IntegralFlowWithMultipliers

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.IntegralFlowWithMultipliers

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec integralFlowWithMultipliersDec :=
  satDec_polyManyOneRed_integralFlowWithMultipliers

-- Equal weights have separate unit-capacity arcs and can both be selected.
example : bitDecode (α := IntegralFlowWithMultipliersInstance)
    (assemble (bitEncode ([3, 3] : List ℕ)) (Computability.encodeNat 6)) =
    some (5, 0, 1, [(0, 3, 1), (0, 4, 1), (3, 2, 3), (4, 2, 3), (2, 1, 6)],
      [1, 1, 1, 3, 3], 6) := by
  rw [assemble_encode, bitDecode_bitEncode]
  rfl

example : IntegralFlowWithMultipliersFeasible (network [3, 3] 6) := by
  rw [network_feasible]
  exact ⟨_, List.Sublist.refl _, rfl⟩

-- The collector cannot forward just two units out of three.
example : ¬IntegralFlowWithMultipliersFeasible (network [3] 2) := by
  rw [network_feasible]
  rintro ⟨l, hl, hsum⟩
  rcases List.sublist_singleton.mp hl with rfl | rfl <;> simp at hsum

-- The scan removes empty frames but keeps repeated nonempty ones in order.
example : dropZeros (bitEncode ([0, 3, 0, 3, 1, 0] : List ℕ)) =
    bitEncode ([3, 3, 1] : List ℕ) := by
  rw [dropZeros_encode]
  rfl

-- The empty selection attains target zero, although the network requires positive demand.
example : integralFlowWithMultipliersDec (convertSS (encodeSS [] 0)) = true := by
  rw [← convertSS_correct, subsetSumDec_encodeSS_eq_true]
  exact ⟨[], List.Sublist.refl _, rfl⟩

-- The fixed no-instance used by the VERTEX COVER reduction is still rejected.
example : integralFlowWithMultipliersDec (convertSS noSS) = false := by
  rw [noSS, ← convertSS_correct]
  exact subsetSumDec_noSS

end CSLibExtTest.Complexity.NPComplete.IntegralFlowWithMultipliers
