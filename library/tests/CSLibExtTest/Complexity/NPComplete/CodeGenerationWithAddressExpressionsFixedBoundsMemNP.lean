/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBoundsMemNP

/-! # Tests of the fixed-bound address certificate verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds

open MetaMathlibExt.BitstringEncoding

private def accepts (g : List (ℕ × ℕ × ℕ)) (m : ℕ) (a : List ℕ) : Bool :=
  verify (bitEncode (g, m), bitEncode a)

-- Empty code still requires positive memory. The address list must have exactly the right length.
example : accepts [] 1 [] = true := by decide
example : accepts [] 0 [] = false := by decide
example : accepts [] 1 [1] = false := by decide
example : accepts [(0, 0, 0)] 1 [] = false := by decide

-- Both strict endpoints, including a negative expression value in the subtractive case.
example : accepts [(1, 0, 126)] 1 [1] = true := by decide
example : accepts [(1, 0, 127)] 1 [1] = false := by decide
example : accepts [(2, 0, 127)] 1 [1] = true := by decide
example : accepts [(2, 0, 128)] 1 [1] = false := by decide

-- A long instruction needs a free second byte, not just a large enough memory bound.
example : accepts [(3, 0, 128), (0, 0, 0)] 3 [1, 2] = false := by decide
example : accepts [(3, 0, 128), (0, 0, 0)] 3 [1, 3] = true := by decide
example : accepts [(0, 1, 0), (0, 0, 0)] 3 [2, 1] = false := by decide
example : accepts [(0, 1, 0), (0, 0, 0)] 3 [1, 1] = false := by decide

-- An out-of-range reference cannot use the long form to bypass well-formedness.
example : accepts [(0, 1, 0)] 2 [1] = false := by decide
example : accepts [(3, 0, 0)] 2 [1] = false := by decide
example : accepts [(3, 0, 1)] 2 [0] = false := by decide
example : accepts [(3, 0, 1)] 2 [3] = false := by decide

-- The noncanonical one-bit payload `false` decodes to 2, for both memory and the address.
example : verify (delimit (bitEncode ([(3, 0, 1)] : List (ℕ × ℕ × ℕ))) ++ [false],
    delimit [false]) = true := by decide

example : verify ([true], []) = false := by decide
example : verify (bitEncode (([], 1) : CodeGenerationWithAddressExpressionsFixedBoundsInstance),
    [true]) = false := by decide

example : codeGenerationWithAddressExpressionsFixedBoundsDec ∈ Cslib.Complexity.NP :=
  codeGenerationWithAddressExpressionsFixedBounds_mem_NP

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds
