/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.NColorCompositionAllowedFibonacci

open MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

-- At the lower endpoint only the part (3, 3) fits. At size five this contributes
-- the first nonzero correction to the Fibonacci number.
example : ccoAllowed 3 3 = 1 ∧ ccoAllowed 3 5 = 2 := by
  have h₁ : ccoAllowed 3 1 = 0 := by
    rw [ccoAllowed_eq_sum 3 1 (by decide) (by decide)]
    decide
  have h₃ : ccoAllowed 3 3 + ccoAllowed 3 1 = 1 := ccoAllowed_three_add 3 (by decide)
  have h₅ : ccoAllowed 3 5 + ccoAllowed 3 3 = 3 := ccoAllowed_three_add 5 (by decide)
  omega
