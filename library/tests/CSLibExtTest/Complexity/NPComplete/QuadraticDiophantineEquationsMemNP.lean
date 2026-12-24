/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.QuadraticDiophantineEquationsMemNP

/-!
# Tests of the QUADRATIC DIOPHANTINE EQUATIONS verifier

The raw check on an instance `(a, b, c)` and a certificate `(x, y)`: a solution is accepted, and
a wrong value, a zero unknown, a zero coefficient and an undecodable instance are rejected.
Payloads are read by value, so a certificate whose payloads are not the canonical encodings of
its numbers is accepted when the numbers solve the equation.
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticDiophantineEquations

open MetaMathlibExt.BitstringEncoding

example : quadraticDiophantineEquationsDec ∈ Cslib.Complexity.NP :=
  quadraticDiophantineEquations_mem_NP

-- `3 · 2² + 5 · 1 = 17`.
example : check (bitEncode ((3, 5, 17) : QuadraticDiophantineEquationsInstance))
    (bitEncode ((2, 1) : ℕ × ℕ)) = true := by decide +kernel

-- `3 · 2² + 5 · 2 = 22`, not `17`.
example : check (bitEncode ((3, 5, 17) : QuadraticDiophantineEquationsInstance))
    (bitEncode ((2, 2) : ℕ × ℕ)) = false := by decide +kernel

-- `1 · 2² + 7 · 0 = 4`, but `y` must be positive.
example : check (bitEncode ((1, 7, 4) : QuadraticDiophantineEquationsInstance))
    (bitEncode ((2, 0) : ℕ × ℕ)) = false := by decide +kernel

-- `0 · 1² + 2 · 3 = 6`, but the coefficient `a` must be positive.
example : check (bitEncode ((0, 2, 6) : QuadraticDiophantineEquationsInstance))
    (bitEncode ((1, 3) : ℕ × ℕ)) = false := by decide +kernel

-- The payloads `[false]` and `[true, false]` are read as `2` and `5`: `3 · 2² + 1 · 5 = 17`.
example : check (bitEncode ((3, 1, 17) : QuadraticDiophantineEquationsInstance))
    (delimit [false] ++ [true, false]) = true := by decide +kernel

-- A bit string that does not decode as an instance is rejected.
example : check [true] (bitEncode ((1, 1) : ℕ × ℕ)) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.QuadraticDiophantineEquations
