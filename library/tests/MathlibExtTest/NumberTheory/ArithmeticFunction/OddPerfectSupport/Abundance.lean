/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Abundance

/-! # Abundance factors at six and divisibility of the geometric sums -/

namespace MetaMathlibExt.OddPerfectSupport

example : geom 7 2 = 57 := by decide

example (k : ℕ) : geom 11 4 ∣ geom 11 (5 * k + 4) := by
  apply geom_dvd (by decide)
  omega

example : abundance 6 2 * abundance 6 3 = 2 := by
  have h : Nat.Perfect 6 := by decide
  have he : Nat.primeFactors 6 = {2, 3} := by
    rw [show 6 = 2 * 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    simp
  simpa [he] using prod_abundance h

end MetaMathlibExt.OddPerfectSupport
