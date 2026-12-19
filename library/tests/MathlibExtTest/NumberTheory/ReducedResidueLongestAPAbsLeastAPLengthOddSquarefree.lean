/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReducedResidueLongestAPAbsLeastAPLengthOddSquarefree

namespace MathlibExtTest.NumberTheory.ReducedResidueLongestAPAbsLeastAPLengthOddSquarefree

open MetaMathlibExt

-- For n = 15 = 3 * 5, P = 5 and d = 3, so g(15) = ⌊5 - 6 / 6⌋ = 4.
example : (absLeastAPLength 15 : ℤ) = 4 := by
  have h := absLeastAPLength_odd_squarefree (n := 15) (by norm_num) (by decide)
    (by decide +kernel) (by decide)
  rw [show (15 : ℕ).primeFactors.sup id = 5 from by decide +kernel] at h
  norm_num at h
  exact h

-- For n = 21 = 3 * 7, P = 7 and d = 3, so g(21) = ⌊7 - 8 / 6⌋ = 5 < P - 1.
example : (absLeastAPLength 21 : ℤ) = 5 := by
  have h := absLeastAPLength_odd_squarefree (n := 21) (by norm_num) (by decide)
    (by decide +kernel) (by decide)
  rw [show (21 : ℕ).primeFactors.sup id = 7 from by decide +kernel] at h
  norm_num at h
  exact h

-- For n = 105 = 3 * 5 * 7, P = 7 and d = 15, so g(105) = ⌊7 - 8 / 30⌋ = 6 = P - 1.
example : (absLeastAPLength 105 : ℤ) = 6 := by
  have h := absLeastAPLength_odd_squarefree (n := 105) (by norm_num) (by decide)
    (by decide +kernel) (by decide)
  rw [show (105 : ℕ).primeFactors.sup id = 7 from by decide +kernel] at h
  norm_num at h
  exact h

end MathlibExtTest.NumberTheory.ReducedResidueLongestAPAbsLeastAPLengthOddSquarefree
