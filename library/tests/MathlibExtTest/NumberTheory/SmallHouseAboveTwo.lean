/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmallHouseAboveTwo
import MathlibExt.NumberTheory.SmallHouseAboveTwo.FixedInterval
import MathlibExt.NumberTheory.SmallHouseAboveTwo.SqrtBound

/-! # Tests for fixed-point intervals and the houses between 2 and 76/33 -/

open NumberField MathlibExt.NumberTheory.SmallHouseAboveTwo FixedInterval
open MathlibExt.NumberTheory.SmallHouseWanted.NumberTheory

namespace MathlibExt.NumberTheory.SmallHouseAboveTwo.SmallHouseAboveTwoTest

-- The product of `⟨-1, 0⟩` and `⟨1, 0⟩` has center `-1` and radius `2`.
example : (((⟨-1, 0⟩ : FixedInterval) * ⟨1, 0⟩).center,
    ((⟨-1, 0⟩ : FixedInterval) * ⟨1, 0⟩).radius) = (-1, 2) := by
  decide +kernel

-- Two rounds of quartering bring the radius `4` down to `1`; one round does not.
example : covered (fun a _ ↦ decide (a.radius ≤ 1)) 2 ⟨0, 4⟩ ⟨0, 4⟩ = true := by decide +kernel

example : covered (fun a _ ↦ decide (a.radius ≤ 1)) 1 ⟨0, 4⟩ ⟨0, 4⟩ = false := by decide +kernel

private local instance rationalCyclotomic : IsCyclotomicExtension {1} ℚ ℚ :=
  IsCyclotomicExtension.singleton_one_of_algebraMap_bijective Function.surjective_id

-- The theorem applies to the rational integers, viewed in the first cyclotomic field `ℚ`.
example (k : ℤ) (h : 2 < house (k : ℚ) ∧ house (k : ℚ) < 76 / 33) :
    house (k : ℚ) = (Real.sqrt 7 + Real.sqrt 3) / 2 ∨ house (k : ℚ) = Real.sqrt 5 ∨
      house (k : ℚ) = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      house (k : ℚ) = (1 + Real.sqrt 5) / Real.sqrt 2 ∨
      house (k : ℚ) = (1 + Real.sqrt 13) / 2 :=
  cyclotomic_integer_house_between_two_and_76_33 1 (isIntegral_intCast k)
    ((maximalRealSubfield ℚ).intCast_mem k) h

-- The bound `√(663 / 125)` of the stronger theorem exceeds `76 / 33`.
example : (76 : ℝ) / 33 < Real.sqrt (663 / 125) := Real.lt_sqrt_of_sq_lt (by norm_num)

-- The stronger theorem applies to the rational integers in the same way, end point included.
example (k : ℤ) (h : 2 < house (k : ℚ) ∧ house (k : ℚ) ≤ Real.sqrt (663 / 125)) :
    house (k : ℚ) = (Real.sqrt 7 + Real.sqrt 3) / 2 ∨ house (k : ℚ) = Real.sqrt 5 ∨
      house (k : ℚ) = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      house (k : ℚ) = (1 + Real.sqrt 5) / Real.sqrt 2 ∨
      house (k : ℚ) = (1 + Real.sqrt 13) / 2 :=
  cyclotomic_integer_house_between_two_and_sqrt_663_125 1 (isIntegral_intCast k)
    ((maximalRealSubfield ℚ).intCast_mem k) h

end MathlibExt.NumberTheory.SmallHouseAboveTwo.SmallHouseAboveTwoTest
