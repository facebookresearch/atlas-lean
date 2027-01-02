/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-!
# Polynomially changing selector reliability

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial evaluations. We use real words and a
probabilistic switch on the sampled keys, with a privately scaled variance.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.UncalibratedSwitchVarianceWords
open Polynomial

/-- **Midpoint, signed mean contrast and scaled variance of a switched symbol.**
The two symbol words are $m+d$ and $m-d$. Two complementary switch settings
have respective mean words $m+wd$ and $m-wd$, and both have variance
$(1-w^2)d^2$. These are coefficient-word identities over the reals; a switch
probability interpretation requires $|w(x)|\leq 1$ at the keys used. The
instrument multiplies its variance by the real gain $g$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomials as messages evaluated at code positions.
Varying the switch and scaling its variance are features of this real observation model. -/
noncomputable def registers (m d w : ℝ[X]) (g : ℝ) :=
  (m,w*d,C g*(1-w^2)*d^2)

/-- **Polynomially varying reliability distinguishes private variance gains.**
Both fits use real midpoint, half-difference and reliability words. The
reference half-difference is not identically zero, both reliability words
have positive degree, and both variance gains are positive. Equality of all
three coefficient words then determines the midpoint and gain; either both
remaining words agree or both have the opposite sign. Constant reliability
need not allow this calibration: two distinct positive gains and interior
constant reliabilities work with the same reported words, even for a
nonconstant separation between the possible symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes message coefficients by evaluations. A private
variance gain and a hidden switch reliability must be separated in the inverse problem here. -/
theorem calibrate (m d w M D W : ℝ[X]) (g G : ℝ) (live : d ≠ 0)
    (variableSwitch : 0 < w.natDegree ∧ 0 < W.natDegree) (gain : 0 < g ∧ 0 < G) :
    (registers m d w g=registers M D W G ↔ m=M ∧ g=G ∧
      ((w=W ∧ d=D) ∨ (w= -W ∧ d= -D))) ∧
    registers 0 X (C (1/2)) 1=registers 0 (C 2*X) (C (1/4)) (1/5) := by
  constructor
  · constructor
    · intro eq
      have mid : m=M := congrArg Prod.fst eq
      have means : w*d=W*D := congrArg (fun z : ℝ[X] × ℝ[X] × ℝ[X] ↦ z.2.1) eq
      have variances : C g*(1-w^2)*d^2=C G*(1-W^2)*D^2 := congrArg (fun z : ℝ[X] × ℝ[X] × ℝ[X]
          ↦ z.2.2) eq
      have wd : w^2*d^2=W^2*D^2 := by rw [←mul_pow,←mul_pow,means]
      have poly : C g*W^2-C G*w^2=C (g-G)*(W^2*w^2) := by
        apply mul_right_cancel₀ (pow_ne_zero 2 live); rw [map_sub]
        linear_combination W^2*variances-C G*(1-W^2)*wd
      have wn : w≠0 := by intro e; have h := variableSwitch.1; simp [e] at h
      have Wn : W≠0 := by intro e; have h := variableSwitch.2; simp [e] at h
      have same : g=G := by
        by_contra ne; have e := congrArg natDegree poly
        have bound := natDegree_sub_le (C g*W^2) (C G*w^2)
        rw [natDegree_C_mul gain.1.ne',natDegree_C_mul gain.2.ne',natDegree_pow,natDegree_pow]
            at bound
        rw [natDegree_C_mul (sub_ne_zero.mpr ne),natDegree_mul (pow_ne_zero 2 Wn) (pow_ne_zero
            2 wn),natDegree_pow,natDegree_pow] at e
        omega
      subst G; simp only [sub_self,map_zero,zero_mul,sub_eq_zero] at poly
      have sq := mul_left_cancel₀ (C_ne_zero.mpr gain.1.ne') poly
      refine ⟨mid,rfl,?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with p|p
      · left; refine ⟨p.symm,?_⟩; rw [p] at means; exact mul_left_cancel₀ wn means
      · right; refine ⟨by rw [p,neg_neg],?_⟩; rw [p] at means
        apply mul_left_cancel₀ wn; linear_combination means
    · rintro ⟨rfl,rfl,⟨rfl,rfl⟩|⟨e,f⟩⟩
      · rfl
      · simp [registers,e,f]
  · have h1 : (C (1/4):ℝ[X])*C 2=C (1/2) := by rw [←map_mul]; norm_num
    have k1 : (1:ℝ[X])-C (1/2)^2=C (3/4) := by rw [←map_pow,←C_1,←map_sub]; norm_num
    have k2 : (1:ℝ[X])-C (1/4)^2=C (15/16) := by rw [←map_pow,←C_1,←map_sub]; norm_num
    have h2 : (C (1/5):ℝ[X])*C (15/16)*C 2^2=C (3/4) := by rw [←map_pow,←map_mul,←map_mul]; norm_num
    dsimp only [registers]
    rw [←mul_assoc (C (1/4)),h1,k1,k2,mul_pow,←mul_assoc _ (C 2^2),h2,map_one,one_mul]

end MathlibExt.InformationTheory.UncalibratedSwitchVarianceWords
