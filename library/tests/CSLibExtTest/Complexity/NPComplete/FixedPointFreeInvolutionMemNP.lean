/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FixedPointFreeInvolutionMemNP

/-! # Boundary cases for the sparse involution verifier -/

namespace CSLibExtTest.Complexity.NPComplete.FixedPointFreeInvolution

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FixedPointFreeInvolution

example : fixedPointFreeInvolutionDec ∈ Cslib.Complexity.NP := fixedPointFreeInvolution_mem_NP

-- Two isolated vertices, using a noncanonical payload `[false]` for the number two.
example : verify (delimit [false], []) = true := by decide

-- With no vertices the identity has order one. An odd number cannot be paired either.
example : verify (delimit [], []) = false := by decide
example : verify (delimit [true, true], []) = false := by decide

-- Only the two incident vertices need records, even with a large isolated complement.
example : verify (bitEncode ((1024, [(0, 1)]) : FixedPointFreeInvolutionInstance),
    bitEncode ([(0, 1), (1, 0)] : List (ℕ × ℕ))) = true := by decide

-- A partial swap without a reverse record must fail.
example : verify (bitEncode ((2, [(0, 1)]) : FixedPointFreeInvolutionInstance),
    bitEncode ([(0, 1)] : List (ℕ × ℕ))) = false := by decide

-- The swaps are consistent, but they send the sole edge to a nonedge.
example : verify (bitEncode ((4, [(0, 1)]) : FixedPointFreeInvolutionInstance),
    bitEncode ([(0, 2), (2, 0), (1, 3), (3, 1)] : List (ℕ × ℕ))) = false := by decide

-- Even a valid swap does not rescue a duplicated edge.
example : verify (bitEncode ((2, [(0, 1), (0, 1)]) : FixedPointFreeInvolutionInstance),
    bitEncode ([(0, 1), (1, 0)] : List (ℕ × ℕ))) = false := by decide

-- Truncated instance and truncated certificate.
example : verify ([true], []) = false := by decide
example : verify (delimit [false], [true]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.FixedPointFreeInvolution
