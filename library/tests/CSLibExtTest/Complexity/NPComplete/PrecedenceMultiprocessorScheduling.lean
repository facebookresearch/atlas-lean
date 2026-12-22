/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-! # Tests for the reduction to precedence-constrained multiprocessor scheduling -/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan (field_delimit)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    precedenceMultiprocessorSchedulingDec :=
  satDec_polyManyOneRed_precedenceMultiprocessorScheduling

-- The empty PARTITION instance is valid, with deadline zero.
example : fromPartition (bitEncode ([] : List ℕ)) =
    bitEncode (([], [], 2, 0) : PrecedenceMultiprocessorSchedulingInstance) := by
  simp only [fromPartition, Partition.reduceToSubsetSum, bitDecode_bitEncode,
    Cslib.Complexity.Karp.encodeSS, field_delimit]
  rfl

-- Equal entries give distinct jobs, and a zero-length job is retained.
example : fromPartition (bitEncode ([1, 0, 1] : List ℕ)) =
    bitEncode (([2, 0, 2], [], 2, 2) : PrecedenceMultiprocessorSchedulingInstance) := by
  simp only [fromPartition, Partition.reduceToSubsetSum, bitDecode_bitEncode,
    Cslib.Complexity.Karp.encodeSS, field_delimit]
  rfl

-- A dangling continuation bit must not yield the empty yes-instance.
example : precedenceMultiprocessorSchedulingDec (fromPartition [true]) = false := by
  rw [← fromPartition_correct]
  rfl

end MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling
