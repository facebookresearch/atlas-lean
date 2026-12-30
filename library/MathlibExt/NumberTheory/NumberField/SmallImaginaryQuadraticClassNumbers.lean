/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers

/-!
# Two imaginary quadratic class numbers

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08 (July 19, 2020), Exercise 4-4, p. 83.
  https://www.jmilne.org/math/CourseNotes/ANT.pdf
-/

public section

namespace NumberField

open Module

variable {K : Type*} [Field K] [NumberField K]

/-- **Class number of $\mathbb Q(\sqrt{-23})$.** A quadratic number field containing a square
root of $-23$ has class number three. Milne, *Algebraic Number Theory*, Exercise 4-4, p. 83. -/
theorem classNumber_eq_three_of_sq_eq_neg_twentyThree (hK : finrank ℚ K = 2) {θ : K}
    (hθ : θ ^ 2 = -23) : classNumber K = 3 := by
  have hs : Squarefree (-23 : ℤ) := by
    rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 23 by decide).squarefree
  have hd : discr K = -23 := by
    simpa using discr_eq_of_sq_eq hK (m := -23) (by simpa using hθ) hs (by decide)
  rw [classNumber_eq_gauss_of_discr_neg hK (by omega), hd]
  decide +kernel

/-- **Class number of $\mathbb Q(\sqrt{-47})$.** A quadratic number field containing a square
root of $-47$ has class number five. Milne, *Algebraic Number Theory*, Exercise 4-4, p. 83. -/
theorem classNumber_eq_five_of_sq_eq_neg_fortySeven (hK : finrank ℚ K = 2) {θ : K}
    (hθ : θ ^ 2 = -47) : classNumber K = 5 := by
  have hs : Squarefree (-47 : ℤ) := by
    rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 47 by decide).squarefree
  have hd : discr K = -47 := by
    simpa using discr_eq_of_sq_eq hK (m := -47) (by simpa using hθ) hs (by decide)
  rw [classNumber_eq_gauss_of_discr_neg hK (by omega), hd]
  decide +kernel

end NumberField
