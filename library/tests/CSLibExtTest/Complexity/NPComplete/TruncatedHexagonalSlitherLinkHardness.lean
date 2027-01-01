/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLinkHardness

/-!
# Tests of the bitstring reduction
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

open ExactHittingSet BitstringEncoding

/-- An undecodable bitstring produces the empty board. -/
example : reduceHitting [true] = bitEncode (([], []) : TruncatedHexagonalSlitherLinkInstance) :=
  rfl

/-- A duplicate within one row also fails before layout. -/
example : reduceHitting (bitEncode ((1, [[0, 0]]) : ExactHittingSetInstance)) =
    bitEncode (([], []) : TruncatedHexagonalSlitherLinkInstance) := by
  rw [reduceHitting, bitDecode_bitEncode]; rfl

/-- An encoded singleton row is accepted by the generated puzzle. -/
example : truncatedHexagonalSlitherLinkDec
    (reduceHitting (bitEncode ((1, [[0]]) : ExactHittingSetInstance))) = true := by
  classical
  rw [← reduceHitting_correct, exactHittingSetDec, bitDecode_bitEncode]
  apply decide_eq_true
  exact ⟨by unfold ExactHittingSet.WellFormed; decide, {0}, by simp, by simp⟩

/-- Check the direction of the reduction and its exact public interface. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    truncatedHexagonalSlitherLinkDec := satDec_polyManyOneRed_truncatedHexagonalSlitherLink

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
