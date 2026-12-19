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

open Module MetaMathlibExt

variable {K : Type*} [Field K] [NumberField K]

private theorem classNumber_eq_gauss_of_discr_neg (hK : finrank ℚ K = 2) (hD : discr K < 0) :
    classNumber K = gaussClassNumber (discr K) := by
  obtain ⟨δ, hδ⟩ := exists_sq_eq_discr hK
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let s : ℂ := Complex.I * (Real.sqrt |(discr K : ℝ)| : ℂ)
  have hs : s ^ 2 = (discr K : ℂ) := by
    have hr : (Real.sqrt |(discr K : ℝ)|) ^ 2 = -(discr K : ℝ) := by
      rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg (by exact_mod_cast hD)]
    simp only [s, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr, Complex.ofReal_neg,
      Complex.ofReal_intCast, neg_mul, one_mul, neg_neg]
  have hσ : σ δ ^ 2 = s ^ 2 := by rw [hs, ← map_pow, hδ, map_intCast]
  obtain ⟨γ, hγ, hpos⟩ : ∃ γ : K, γ ^ 2 = discr K ∧ σ γ = s := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hσ with h | h
    · exact ⟨δ, hδ, h⟩
    · exact ⟨-δ, by simpa using hδ, by simp [h]⟩
  rw [classNumber, ← Nat.card_eq_fintype_card]
  exact natCard_classGroup_integralClosure_eq_gaussClassNumber hD σ hγ hpos
    (mem_integralClosure_iff_of_sq_eq_discr hK hγ)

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
