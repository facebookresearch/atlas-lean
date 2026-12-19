/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling
import all CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-! # Tests for the reduction to precedence-constrained multiprocessor scheduling -/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    precedenceMultiprocessorSchedulingDec :=
  satDec_polyManyOneRed_precedenceMultiprocessorScheduling

-- The empty PARTITION instance is valid, with deadline zero.
example : fromPartition [] =
    bitEncode (([], [], 2, 0) : PrecedenceMultiprocessorSchedulingInstance) := by decide

-- Equal entries give distinct jobs, and a zero-length job is retained.
example : fromPartition (bitEncode ([1, 0, 1] : List ℕ)) =
    bitEncode (([2, 0, 2], [], 2, 2) : PrecedenceMultiprocessorSchedulingInstance) := by decide

-- A dangling continuation bit must not yield the empty yes-instance.
example : precedenceMultiprocessorSchedulingDec (fromPartition [true]) = false := by
  rw [← fromPartition_correct]
  rfl

#print axioms satDec_polyManyOneRed_precedenceMultiprocessorScheduling

end MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling
