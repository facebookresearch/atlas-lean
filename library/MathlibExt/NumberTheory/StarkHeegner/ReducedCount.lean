/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers

/-!
# Class numbers from a squarefree negative radicand

The discriminant, rather than the radicand, indexes the reduced forms. For example, a square
root of $-5$ in a quadratic field gives discriminant $-20$, not $-5$.
-/

namespace MetaMathlibExt.StarkHeegner

open NumberField

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

private theorem count_at_discriminant (hdeg : Module.finrank ℚ K = 2) (hneg : discr K < 0) :
    classNumber K = gaussClassNumber (discr K) := by
  obtain ⟨z, hz⟩ := exists_sq_eq_discr hdeg
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let w : ℂ := Complex.I * (Real.sqrt |(discr K : ℝ)| : ℂ)
  have hreal : (Real.sqrt |(discr K : ℝ)|) ^ 2 = -(discr K : ℝ) := by
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg (by exact_mod_cast hneg)]
  have hw : w ^ 2 = (discr K : ℂ) := by simp [w, mul_pow, ← Complex.ofReal_pow, hreal]
  have he : σ z ^ 2 = w ^ 2 := by rw [hw, ← map_pow, hz, map_intCast]
  obtain ⟨t, ht, hσ⟩ : ∃ t : K, t ^ 2 = discr K ∧ σ t = w := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h | h
    · exact ⟨z, hz, h⟩
    · exact ⟨-z, by simpa using hz, by simp [h]⟩
  rw [classNumber, ← Nat.card_eq_fintype_card]
  exact natCard_classGroup_integralClosure_eq_gaussClassNumber hneg σ ht hσ
    (mem_integralClosure_iff_of_sq_eq_discr hdeg ht)

/-- **Class number from the radicand.** For squarefree $d>0$, the ideal class number of a
quadratic field containing $\sqrt{-d}$ is the number of primitive reduced forms of discriminant
$-d$ if $d\equiv3\pmod4$, and of discriminant $-4d$ otherwise.

Source: [J. Booher, *Modular curves and the class number one problem* (§1)][booher2014classone]. -/
public theorem classNumber_eq_reduced_count (hd : 0 < d) (hs : Squarefree d)
    (hdeg : Module.finrank ℚ K = 2) {x : K} (hx : x ^ 2 = -(d : K)) :
    classNumber K = gaussClassNumber (if d % 4 = 3 then -(d : ℤ) else -4 * (d : ℤ)) := by
  have hs' : Squarefree (-(d : ℤ)) := Int.squarefree_natAbs.mp (by simpa using hs)
  have hD := discr_eq_of_sq_eq hdeg (m := -(d : ℤ)) (by simpa using hx) hs' (by omega)
  have hdsc : discr K = (if d % 4 = 3 then -(d : ℤ) else -4 * (d : ℤ)) := by
    rw [hD]
    split_ifs <;> omega
  rw [count_at_discriminant hdeg (by rw [hdsc]; split <;> omega), hdsc]

end MetaMathlibExt.StarkHeegner
