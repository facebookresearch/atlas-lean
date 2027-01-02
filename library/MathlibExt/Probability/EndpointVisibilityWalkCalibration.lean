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
# Calibration with invisible endpoints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes directed walk transition matrices. The
sign-dependent endpoint losses and joint calibration are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.EndpointVisibilityWalkCalibration

/-- **Raw mass of a visible same-sign endpoint pair.** Here $u$ is the starting
mass of the sign, $p$ is its stationary mass, $s$ is the persistence eigenvalue,
and $a$ is the probability of retaining that sign at either endpoint independently.
The lag counts ordinary transitions, and invisible pairs are not renormalized.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan defines directed transition probabilities. The
sign-dependent censored coincidence observable is defined here. -/
def same (u p s a : ℝ) (n : ℕ) := a^2*u*(p+(1-p)*s^n)

/-- **A directed discordance aligns separately censored diagonal histories.** Assume
initial and stationary positive probabilities are interior, both observation chances
are positive, and persistence is nonzero and below one for each candidate. For a
two-state homogeneous walk, observe positive coincidences at lags $1,2,3$, negative
coincidences at lags $1,2$, and the visible one-step positive-to-negative event.
These determine all five parameters. For physical
walks the transition and visibility probabilities are also at most one and nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan gives the transition-matrix description of a
walk. Calibration from incomplete nonstationary endpoint reports is proved here. -/
theorem identify (u p s a b U P S A B : ℝ) (hu : 0 < u ∧ u < 1) (hU : 0 < U ∧ U < 1)
    (hp : 0 < p ∧ p < 1) (hP : 0 < P ∧ P < 1) (hs : s ≠ 0 ∧ s < 1) (hS : S ≠ 0 ∧ S < 1)
    (pos : 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < B) :
    ((∀ n∈[1,2,3],same u p s a n=same U P S A n) ∧
      (∀ n∈[1,2],same (1-u) (1-p) s b n=same (1-U) (1-P) S B n) ∧
      a*b*u*((1-p)*(1-s))=A*B*U*((1-P)*(1-S))) ↔ u=U ∧ p=P ∧ s=S ∧ a=A ∧ b=B := by
  constructor
  · rintro ⟨hi,lo,discord⟩
    have l := hi 1 (by simp); have m := hi 2 (by simp); have n := hi 3 (by simp)
    have recu u p s a : same u p s a 3-same u p s a 2=s*(same u p s a 2-same u p s a 1) := by
      dsimp [same]; ring
    have nz : same u p s a 2-same u p s a 1≠0 := by
      have e : same u p s a 2-same u p s a 1= -(a^2*u*(1-p)*s*(1-s)) := by dsimp [same]; ring
      rw [e]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ pos.1.ne') hu.1.ne') (sub_ne_zero.mpr hp.2.ne')) hs.1)
        (sub_ne_zero.mpr hs.2.ne'))
    have ss : s=S := by
      apply mul_right_cancel₀ nz; rw [← recu,n,m,l,recu]
    subst S
    have extrap x y e X Y E (l : same x y s e 1=same X Y s E 1)
        (m : same x y s e 2=same X Y s E 2) : e^2*x=E^2*X ∧ e^2*x*y=E^2*X*Y := by
      dsimp only [same,pow_one] at l m; constructor
      · apply mul_left_cancel₀ hs.1; linear_combination (s+1)*l-m
      · apply mul_left_cancel₀ (sub_ne_zero.mpr hs.2.ne'); linear_combination m-s*l
    obtain ⟨f,j⟩ := extrap _ _ _ _ _ _ l m
    obtain ⟨g,_⟩ := extrap _ _ _ _ _ _ (lo 1 (by simp)) (lo 2 (by simp))
    have pp : p=P := by
      rw [← f] at j; exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ pos.1.ne') hu.1.ne') j
    subst P; have cross := mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hp.2.ne')
      (sub_ne_zero.mpr hs.2.ne')) discord
    have c' : a^2*b^2*u^2=A^2*B^2*U^2 := by linear_combination (a*b*u+A*B*U)*cross
    have rel : b^2*u=B^2*U := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 pos.1.ne') hu.1.ne')
      linear_combination c'-B^2*U*f
    have bb : b=B := by
      have e : b^2=B^2 := by linear_combination rel+g
      exact (pow_left_inj₀ pos.2.1.le pos.2.2.2.le (by decide : 2≠0)).mp e
    subst B; have uu := mul_left_cancel₀ (pow_ne_zero 2 pos.2.1.ne') rel; subst U
    have aa := (pow_left_inj₀ pos.1.le pos.2.2.1.le (by decide : 2≠0)).mp
      (mul_right_cancel₀ hu.1.ne' f)
    exact ⟨rfl,rfl,rfl,aa,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩; exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,rfl⟩

end MathlibExt.Probability.EndpointVisibilityWalkCalibration
