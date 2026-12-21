/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumPellFibStep

/-!
# Tests for the triple convolution of Pell numbers with Fibonacci step numbers

Concrete instances of `compProdSum_pell_fibStep` for `m = 2` and `m = 3`, used in both
directions: to evaluate the composition sum from the two single convolutions, and to evaluate
the two single convolutions from the composition sum computed from its definition. A last check
shows that the identity fails for `m = 0`.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumPellFibStep

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted MetaMathlibExt

/-- Pell, Fibonacci and tribonacci numbers (`m = 3`), `n = 6`: the sum over `K(3, 5)` is `14`,
read off from the right-hand side. -/
example :
    compProdSum (fun i k => ![fun t => (pellNumber t : ℤ), fibStep 2, fibStep 3] i k) 5 =
      14 := by
  rw [compProdSum_pell_fibStep 3 6 (by decide) (by decide)]
  decide

/-- Pell numbers, the Fibonacci `1`-step numbers `0, 1, 1, 1, …` and the Fibonacci numbers
(`m = 2`), `n = 6`: the sum over `K(3, 5)` is `13`, not the `14` of the case `m = 3`. -/
example :
    compProdSum (fun i k => ![fun t => (pellNumber t : ℤ), fibStep 1, fibStep 2] i k) 5 =
      13 := by
  rw [compProdSum_pell_fibStep 2 6 (by decide) (by decide)]
  decide

/-- For `m = 3` and `n = 4`, the right-hand side equals `1`, the sum over `K(3, 3)` evaluated
from the definition of `compProdSum`. -/
example :
    ∑ j ∈ Finset.range 5, fibStep 2 j * ((pellNumber (4 - j) : ℤ) - fibStep 3 (4 - j)) -
        ∑ j ∈ Finset.range 4, (pellNumber j : ℤ) * fibStep 3 (3 - j) = 1 := by
  exact (compProdSum_pell_fibStep 3 4 (by decide) (by decide)).symm.trans (by decide)

/-- Some lower bound on the order is needed: for `m = 0` and `n = 4`, where both Fibonacci step
sequences are the Fibonacci `0`-step numbers `0, 1, 0, 0, …`, the sum over `K(3, 3)` is `1` while
the right-hand side is `3`. -/
example :
    compProdSum (fun i k => ![fun t => (pellNumber t : ℤ), fibStep 0, fibStep 0] i k) 3 ≠
      ∑ j ∈ Finset.range 5, fibStep 0 j * ((pellNumber (4 - j) : ℤ) - fibStep 0 (4 - j)) -
        ∑ j ∈ Finset.range 4, (pellNumber j : ℤ) * fibStep 0 (3 - j) := by
  decide

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumPellFibStep
