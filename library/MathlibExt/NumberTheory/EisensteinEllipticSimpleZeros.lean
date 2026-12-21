/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Tactic

/-!
# Simple Eisenstein zeros at the elliptic points

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31, Example 4.15.
-/

namespace EisensteinSeries
open UpperHalfPlane Derivative ModularForm ModularGroup
open scoped UpperHalfPlane MatrixGroups

private lemma disjoint (z : ℍ) : E₄ z ≠ 0 ∨ E₆ z ≠ 0 := by
  by_contra! e; have hdisc := discriminant_eq_E₄_cube_sub_E₆_sq z
  rw [e.1,e.2] at hdisc; exact discriminant_ne_zero z (by simpa using hdisc)

/-- **Simple zeros of the weight-four and weight-six Eisenstein series at elliptic points.**
The normalized weight-four series vanishes simply at $(1+i\sqrt3)/2$, and the normalized
weight-six series vanishes simply at $i$. Here derivatives are ordinary complex
derivatives in the upper half-plane coordinate; in particular the zeros have order one.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), version 1.31, Example 4.15, p. 54, with the elliptic point convention of Theorem 2.12, p. 32. Milne's unnormalized series differ from these by nonzero constants. -/
public theorem eisenstein_simple_zeros_at_elliptic_points :
    let z : ℍ := ⟨⟨1/2,Real.sqrt 3/2⟩,by positivity⟩
    E₄ z=0 ∧ deriv (E₄ ∘ ofComplex) (z:ℂ) ≠ 0 ∧
      E₆ UpperHalfPlane.I=0 ∧ deriv (E₆ ∘ ofComplex) Complex.I ≠ 0 := by
  intro z
  have zsq : (z:ℂ)^2=(z:ℂ)-1 := by
    dsimp [z]; apply Complex.ext <;> norm_num [pow_two,Complex.mul_re,Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have fix : (T*S) • z=z := by
    apply UpperHalfPlane.ext; rw [mul_smul,modular_T_smul,modular_S_smul]
    change (1:ℂ)+(-(z:ℂ))⁻¹=z; field_simp [z.ne_zero]; linear_combination -zsq
  have d : denom (Matrix.SpecialLinearGroup.mapGL ℝ (T*S)) z=(z:ℂ) := by
    change ((1:ℤ):ℂ)*(z:ℂ)+((0:ℤ):ℂ)=_; simp
  have h4 := SlashInvariantForm.slash_action_eqn'' (Γ := (Matrix.SpecialLinearGroup.mapGL ℝ).range)
    (k := 4) E₄
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ (T*S)) ⟨T*S,rfl⟩ z
  change E₄ ((T*S) • z) = _ at h4
  rw [fix,d] at h4
  have zz : (z:ℂ)^4= -(z:ℂ) := by linear_combination ((z:ℂ)^2+z)*zsq
  have z4 : E₄ z=0 := by
    norm_num only [zpow_natCast, zpow_ofNat] at h4; rw [zz] at h4
    have he : (1+(z:ℂ))*E₄ z=0 := by linear_combination h4
    exact (mul_eq_zero.mp he).resolve_left fun H =>
      z.im_pos.ne' (by simpa using congrArg Complex.im H)
  have h6 := SlashInvariantForm.slash_action_eqn'' (Γ := (Matrix.SpecialLinearGroup.mapGL ℝ).range)
    (k := 6) E₆
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ S) ⟨S,rfl⟩ UpperHalfPlane.I
  change E₆ (S • UpperHalfPlane.I) = _ at h6
  have fixi : S • UpperHalfPlane.I=UpperHalfPlane.I := by
    apply UpperHalfPlane.ext; rw [modular_S_smul]; change (-Complex.I)⁻¹=Complex.I; simp
  rw [fixi,show denom (Matrix.SpecialLinearGroup.mapGL ℝ S) (UpperHalfPlane.I:ℂ)=Complex.I
      from ModularGroup.denom_S _] at h6
  have z6 : E₆ UpperHalfPlane.I=0 := by
    norm_num only [zpow_natCast, zpow_ofNat] at h6
    rw [show (6:ℕ)=2*3 by decide,pow_mul,Complex.I_sq] at h6; linear_combination h6/2
  refine ⟨z4,?_,z6,?_⟩
  · intro van; have H := congrFun serreDerivative_E₄ z
    simp only [serreDerivative_apply,normalizedDerivOfComplex,van,z4,mul_zero,sub_zero,
      Pi.smul_apply,smul_eq_mul] at H
    exact ((disjoint z).resolve_left (not_not.mpr z4)) (by linear_combination 3*H)
  · intro van; have H := congrFun serreDerivative_E₆ UpperHalfPlane.I
    simp only [serreDerivative_apply,normalizedDerivOfComplex,
      show (UpperHalfPlane.I:ℂ)=Complex.I from rfl,
      van,z6,mul_zero,sub_zero,Pi.smul_apply,smul_eq_mul,Pi.pow_apply] at H
    apply ((disjoint UpperHalfPlane.I).resolve_right (not_not.mpr z6))
    by_contra ne; exact pow_ne_zero 2 ne (by linear_combination 2*H)

end EisensteinSeries
