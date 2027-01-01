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
# Quadratic evaluations with an uncalibrated bypass

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes a polynomial by point evaluations. The feedback
and bypass model and its exact twin ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.QuadraticFeedbackBypassTwins

/-- **Feedback evaluation of a quadratic with a first-pass bypass.** The first pass
uses $f(x)=ax^2+bx+c$. Apply that same map once more and add $k$ times the first
output. The intermediate value is not observed separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan introduces code symbols obtained by evaluation. This
hidden feedback circuit for quadratic symbols is defined here. -/
def feed (a b c k x : ℝ) := let f := fun z ↦ a*z^2+b*z+c; f (f x)+k*f x

/-- **Five final readings identify a quadratic bypass circuit up to one explicit twin.**
The quadratic term is nonzero. Probe at the five consecutive integer sites from
minus two to two. Equal readings force identical quadratic and linear coefficients;
the two possible constant terms and bypass gains are related by the stated reflection.
Both possibilities preserve the entire real response, even when the two coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan gives polynomial evaluation words. The feedback-bypass
reflection and its finite-sample completeness are proved here. -/
theorem twins (a b c k A B C K : ℝ) (active : a ≠ 0) :
    let obs := fun x ↦ feed a b c k x=feed A B C K x
    let twin := A=a ∧ B=b ∧ ((C=c ∧ K=k) ∨ (a*(C-c)=b+k+1 ∧ K= -k-2*(b+1)))
    ((∀ x∈[(-2:ℝ),-1,0,1,2],obs x) ↔ twin) ∧ (twin ↔ ∀ x,obs x) := by
  intro obs twin
  have classify (h : ∀ x∈[(-2:ℝ),-1,0,1,2],obs x) : twin := by
    have t := h 2 (by simp); have s := h (-2) (by simp); have u := h 1 (by simp)
    have v := h (-1) (by simp); have z := h 0 (by simp); dsimp [obs,feed] at t s u v z
    have cube : a^3=A^3 := by linear_combination (t+s-4*u-4*v+6*z)/24
    have eq : a=A := by
      have nz : 0<a^2+a*A+A^2 := by nlinarith only [sq_pos_of_ne_zero active,sq_nonneg (a+2*A)]
      apply mul_right_cancel₀ nz.ne'; linear_combination cube
    subst A
    have bb : b=B := by
      apply mul_right_cancel₀ (pow_ne_zero 2 active); linear_combination (t-s-2*u+2*v)/24
    subst B
    have link : 2*a*c+k=2*a*C+K := by
      apply mul_left_cancel₀ active; linear_combination (u+v-2*z)/2
    have root : (C-c)*(a*(C-c)-(b+k+1))=0 := by linear_combination z-C*link
    refine ⟨rfl,rfl,?_⟩; rcases mul_eq_zero.mp root with f|f
    · left; exact ⟨sub_eq_zero.mp f,by rw [sub_eq_zero.mp f] at link; linarith⟩
    · right; exact ⟨sub_eq_zero.mp f,by linarith only [f,link]⟩
  have all (h : twin) x : obs x := by
    rcases h with ⟨rfl,rfl,⟨rfl,rfl⟩|⟨v,w⟩⟩
    · rfl
    · dsimp [obs,feed]; rw [w]; linear_combination -(2*(A*x^2+B*x)+C+c)*v
  have short (h : ∀ x,obs x) : ∀ x∈[(-2:ℝ),-1,0,1,2],obs x := fun x _ ↦ h x
  exact ⟨⟨classify,fun h ↦ short (all h)⟩,⟨all,fun h ↦ classify (short h)⟩⟩

end MathlibExt.InformationTheory.QuadraticFeedbackBypassTwins
