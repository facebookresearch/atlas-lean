/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Majority contrasts with a shared reset chance

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority amplification, pp. 22–23. Vadhan repeats a randomized decision and aggregates a
majority. The named partial resets and their pooled calibration are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.MajorityResetEnergyCalibration

/-- **Signed mean of a majority of three independent binary votes.** The inputs are
sign means, with plus encoded as one and minus as negative one. A fair redraw at a
named coordinate multiplies just its sign mean by the persistence probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority amplification, pp. 22–23. Vadhan uses majority to amplify repeated decisions.
The heterogeneous sign-mean response here is defined for a named-input experiment. -/
noncomputable def vote (a b c : ℝ) := (a+b+c-a*b*c)/2

/-- **One aggregate two-dose energy calibrates three named single-dose contrasts.**
Take three interior sign means, at least one nonzero, and a persistence probability
in $[0,1)$. A dose redraws one named vote from a fair coin when it is not retained;
two doses act independently on that same vote. Record the baseline signed majority
mean, three named first-dose drops and the sum of squared second-dose drops. Their
equality identifies all four parameters. No division by an individual drop is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority amplification, pp. 22–23. Vadhan repeats binary decisions and takes their
majority. The partially reset three-input panel and its pooled energy inverse are proved here. -/
theorem identify (a b c s A B C S : ℝ) (aa : -1 < a ∧ a < 1) (bb : -1 < b ∧ b < 1)
    (cc : -1 < c ∧ c < 1) (live : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (ps : 0 ≤ s ∧ s < 1) (pS : 0 ≤ S ∧ S < 1) :
    let contrasts := fun x y z r ↦ (vote x y z-vote (r*x) y z,vote x y z-vote x (r*y) z,
      vote x y z-vote x y (r*z))
    let energy := fun (v : ℝ × ℝ × ℝ) ↦ v.1^2+v.2.1^2+v.2.2^2
    (vote a b c=vote A B C ∧ contrasts a b c s=contrasts A B C S ∧
      energy (contrasts a b c (s^2))=energy (contrasts A B C (S^2))) ↔ a=A ∧ b=B ∧ c=C ∧ s=S := by
  intro contrasts energy
  have twice x y z r : energy (contrasts x y z (r^2))=(1+r)^2*energy (contrasts x y z r) := by
    dsimp [energy,contrasts,vote]; ring
  constructor
  · rintro ⟨m,d,e⟩; rw [twice,twice,← d] at e
    have prod (x y : ℝ) (hx : -1<x ∧ x<1) (hy : -1<y ∧ y<1) : 0<1-x*y := by
      nlinarith only [mul_pos (sub_pos.mpr hx.2) (by linarith only [hy.1] : 0<1+y),
        mul_pos (sub_pos.mpr hy.2) (by linarith only [hx.1] : 0<1+x)]
    have positive : energy (contrasts a b c s)≠0 := by
      intro zero; let v := contrasts a b c s; change v.1^2+v.2.1^2+v.2.2^2=0 at zero
      have elim (x y z : ℝ) (p : 0<1-y*z) (h : vote x y z-vote (s*x) y z=0) : x=0 := by
        apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ps.2.ne') p.ne')
        dsimp only [vote] at h; linear_combination 2*h
      have z1 : v.1=0 := by nlinarith only [zero,sq_nonneg v.2.1,sq_nonneg v.2.2,sq_nonneg v.1]
      have z2 : v.2.1=0 := by nlinarith only [zero,sq_nonneg v.1,sq_nonneg v.2.2,sq_nonneg v.2.1]
      have z3 : v.2.2=0 := by nlinarith only [zero,sq_nonneg v.1,sq_nonneg v.2.1,sq_nonneg v.2.2]
      rcases live with l|l|l
      · exact l (elim a b c (prod b c bb cc) z1)
      · apply l; apply elim b a c (prod a c aa cc); dsimp [v,contrasts,vote] at z2 ⊢
        linear_combination z2
      · apply l; apply elim c a b (prod a b aa bb); dsimp [v,contrasts,vote] at z3 ⊢
        linear_combination z3
    have eq := mul_right_cancel₀ positive e
    have h₁ : 0≤1+s := by linarith only [ps.1]
    have h₂ : 0≤1+S := by linarith only [pS.1]
    have rate : s=S := add_left_cancel ((pow_left_inj₀ h₁ h₂ (by decide : 2≠0)).mp eq)
    subst S; simp only [contrasts,vote,Prod.mk.injEq] at d; dsimp only [vote] at m
    obtain ⟨u,v,w⟩ := d
    have h : a-a*b*c=A-A*B*C := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ps.2.ne'); linear_combination 2*u
    have j : b-a*b*c=B-A*B*C := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ps.2.ne'); linear_combination 2*v
    have k : c-a*b*c=C-A*B*C := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ps.2.ne'); linear_combination 2*w
    exact ⟨by linarith only [m,h,j,k],by linarith only [m,h,j,k],by linarith only [m,h,j,k],rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

end MathlibExt.Probability.MajorityResetEnergyCalibration
