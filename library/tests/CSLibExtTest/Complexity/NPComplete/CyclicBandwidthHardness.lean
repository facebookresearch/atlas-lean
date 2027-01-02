/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CyclicBandwidthHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to CYCLIC BANDWIDTH -/

namespace MetaMathlibExt.Complexity.NPComplete.CyclicBandwidth

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.BitstringEncoding

-- One original vertex gives a five-cycle of positions. The second edge wraps around zero.
example : cyclicBandwidthDec (bitEncode (build 1 [])) = true := by
  simp only [cyclicBandwidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, [0, 2, 1, 4, 3], ?_, ?_⟩
  · unfold WellFormed Bandwidth.WellFormed
    decide
  · decide
  · decide

-- With two original vertices the only pair cannot be forbidden in a linear order.
example : cyclicBandwidthDec (bitEncode (build 2 [(0, 1)])) = false := by
  simp only [cyclicBandwidthDec, bitDecode_bitEncode, decide_eq_false_iff_not,
    correct (n := 2) (es := [(0, 1)]) (by decide) (by decide)]
  rintro ⟨_, r, hr, h⟩
  have := h 0 1 (by decide)
  have := Fin.val_ne_of_ne (hr.ne (show (0 : Fin 2) ≠ 1 by decide))
  omega

-- One reduction must handle a true formula, an empty clause and an undecodable string.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    cyclicBandwidthDec (f (encodeCNF [])) = true ∧
    cyclicBandwidthDec (f (encodeCNF [[]])) = false ∧ cyclicBandwidthDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_cyclicBandwidth
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, hs⟩
    obtain ⟨_, _, hm, _⟩ := hs [] (by simp)
    simp at hm
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.CyclicBandwidth
