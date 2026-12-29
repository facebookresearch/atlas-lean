/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnboundedKnapsackMemNP

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedKnapsack

open BitstringEncoding

example : unboundedKnapsackDec ∈ Cslib.Complexity.NP := unboundedKnapsack_mem_NP

-- Two copies of the first item and one of the second meet both limits exactly.
example : verify (bitEncode (([(2, 3), (1, 2)], 5, 8) : UnboundedKnapsackInstance),
    bitEncode ([2, 1] : List ℕ)) = true := by decide

-- Swapping the counts preserves the length and satisfies the capacity but misses the target.
example : verify (bitEncode (([(2, 3), (1, 2)], 5, 8) : UnboundedKnapsackInstance),
    bitEncode ([1, 2] : List ℕ)) = false := by decide

-- A zero-weight item can require more copies than the capacity.
example : verify (bitEncode (([(0, 1)], 0, 1024) : UnboundedKnapsackInstance),
    bitEncode ([1024] : List ℕ)) = true := by decide

-- A final zero bit can also encode the target 2. Use the decoder, not a canonicality test.
example : verify (delimit (bitEncode ([(0, 1)] : List (ℕ × ℕ))) ++ delimit [] ++ [false],
    bitEncode ([2] : List ℕ)) = true := by decide

-- A target of zero does not excuse an overweight or incomplete certificate.
example : verify (bitEncode (([(1, 0)], 0, 0) : UnboundedKnapsackInstance),
    bitEncode ([1] : List ℕ)) = false := by decide

example : verify (bitEncode (([(1, 0)], 0, 0) : UnboundedKnapsackInstance), []) = false := by
  decide

example : verify (bitEncode (([], 0, 0) : UnboundedKnapsackInstance), []) = true := by decide

example : verify (bitEncode (([], 0, 0) : UnboundedKnapsackInstance), [true]) = false := by decide

example : verify ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.UnboundedKnapsack
