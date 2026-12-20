/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BBalancedCut
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# B-BALANCED CUT tests
-/

namespace CSLibExtTest.Complexity.NPComplete.BBalancedCut

open MetaMathlibExt.Complexity.NPComplete.BBalancedCut
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The two equal weights are distinct occurrences. The zero-weight vertex may join either side.
example : bBalancedCutDec (bitEncode ((3, [4, 0, 4], [], (1, 2), 1) : BBalancedCutInstance)) =
    true := by
  simp only [bBalancedCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], {0}, by simp, by decide, by decide⟩

-- A decodable tuple with too few weights is rejected even when all weights are zero.
example : bBalancedCutDec (bitEncode ((2, [0], [], (1, 2), 1) : BBalancedCutInstance)) =
    false := by
  simp [bBalancedCutDec, WellFormed]

-- The same map accepts the empty conjunction and rejects an empty clause and bad framing.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    bBalancedCutDec (f (encodeCNF [])) = true ∧
    bBalancedCutDec (f (encodeCNF [[]])) = false ∧ bBalancedCutDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_bBalancedCut
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, Bool.eq_false_iff.mpr ?_,
    satDec_of_decodeCNF_eq_none (by decide)⟩
  intro hsat
  obtain ⟨_, hv⟩ := (satDec_encodeCNF _).mp hsat
  specialize hv [] (by simp)
  simp at hv

end CSLibExtTest.Complexity.NPComplete.BBalancedCut
