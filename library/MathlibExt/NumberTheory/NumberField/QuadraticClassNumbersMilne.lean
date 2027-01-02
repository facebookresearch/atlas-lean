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
# Class numbers for the quadratic radicands −6, −43, −67 and −163

We calculate in the reduced-form model of the ideal class group. The radicand and
the field discriminant differ for $-6$, where the reduced-form discriminant is $-24$.

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08, Theorem 4.29 and Aside 4.30, pp. 82–83,
  <https://www.jmilne.org/math/CourseNotes/ANT.pdf>.
-/

namespace NumberField

open Module

variable {K : Type*} [Field K] [NumberField K]

/-- **Class number of $\mathbb Q(\sqrt{-6})$.** A quadratic number field containing a square
root of $-6$ has class number 2.

Source: J. S. Milne, *Algebraic Number Theory*, v3.08, Theorem 4.29, p. 82,
<https://www.jmilne.org/math/CourseNotes/ANT.pdf>; the evaluation at discriminant $-24$ is
derived here by reduced-form enumeration. -/
public theorem classNumber_of_sq_eq_neg_6 (hK : finrank ℚ K = 2) {θ : K}
    (hθ : θ ^ 2 = -6) : classNumber K = 2 := by
  have hs : Squarefree (-6 : ℤ) := by
    rw [← Int.squarefree_natAbs]; change Squarefree (2 * 3 : ℕ)
    exact Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree,
      Nat.prime_three.squarefree⟩
  have hd : discr K = -24 := by
    simpa using discr_eq_of_sq_eq hK (m := -6) (by simpa using hθ) hs (by decide)
  rw [classNumber_eq_gauss_of_discr_neg hK (by omega), hd]
  decide +kernel

/-- **Class number of $\mathbb Q(\sqrt{-43})$.** A quadratic number field containing a square
root of $-43$ has class number 1.

Source: J. S. Milne, *Algebraic Number Theory*, v3.08, Aside 4.30, p. 83,
<https://www.jmilne.org/math/CourseNotes/ANT.pdf>. -/
public theorem classNumber_of_sq_eq_neg_43 (hK : finrank ℚ K = 2) {θ : K}
    (hθ : θ ^ 2 = -43) : classNumber K = 1 := by
  have hs : Squarefree (-43 : ℤ) := by
    rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 43 by decide).squarefree
  have hd : discr K = -43 := by
    simpa using discr_eq_of_sq_eq hK (m := -43) (by simpa using hθ) hs (by decide)
  rw [classNumber_eq_gauss_of_discr_neg hK (by omega), hd]
  decide +kernel

/-- **Class number of $\mathbb Q(\sqrt{-67})$.** A quadratic number field containing a square
root of $-67$ has class number 1.

Source: J. S. Milne, *Algebraic Number Theory*, v3.08, Aside 4.30, p. 83,
<https://www.jmilne.org/math/CourseNotes/ANT.pdf>. -/
public theorem classNumber_of_sq_eq_neg_67 (hK : finrank ℚ K = 2) {θ : K}
    (hθ : θ ^ 2 = -67) : classNumber K = 1 := by
  have hs : Squarefree (-67 : ℤ) := by
    rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 67 by decide).squarefree
  have hd : discr K = -67 := by
    simpa using discr_eq_of_sq_eq hK (m := -67) (by simpa using hθ) hs (by decide)
  rw [classNumber_eq_gauss_of_discr_neg hK (by omega), hd]
  decide +kernel

set_option maxRecDepth 10000 in
/-- **Class number of $\mathbb Q(\sqrt{-163})$.** A quadratic number field containing a square
root of $-163$ has class number 1.

Source: J. S. Milne, *Algebraic Number Theory*, v3.08, Aside 4.30, p. 83,
<https://www.jmilne.org/math/CourseNotes/ANT.pdf>. -/
public theorem classNumber_of_sq_eq_neg_163 (hK : finrank ℚ K = 2) {θ : K}
    (hθ : θ ^ 2 = -163) : classNumber K = 1 := by
  have hs : Squarefree (-163 : ℤ) := by
    rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 163 by decide).squarefree
  have hd : discr K = -163 := by
    simpa using discr_eq_of_sq_eq hK (m := -163) (by simpa using hθ) hs (by decide)
  rw [classNumber_eq_gauss_of_discr_neg hK (by omega), hd]
  decide +kernel

end NumberField
