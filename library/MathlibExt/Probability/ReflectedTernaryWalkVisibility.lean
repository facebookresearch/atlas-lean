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
# Visibility and reflection in ternary endpoint observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents finite walks through transition
probabilities. The reflected, uniformly contaminated ternary readout and its calibration are
derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReflectedTernaryWalkVisibility

/-- **Five real components of an attenuated and randomly reflected ternary walk.**
Write $a+ib$ for the nonconstant Fourier coefficient of one cyclic increment. For
iid increments and independent reporting coins, the coefficient of the lag-$k$
displacement from the origin before reporting is its $k$th power. Replacing an endpoint
by a uniform draw leaves only a fraction $g$ of its harmonic. Reflecting orientations
attenuates only its imaginary component by the signed fidelity $t$. Keep both
components at lags one and two and just the real component at lag four.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents walks using transition matrices. This
harmonic readout for contaminated and reflected cyclic endpoints is defined here. -/
def readings (a b g t : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (g*a,g*t*b,g*(a^2-b^2),g*t*(2*a*b),g*(a^4-6*a^2*b^2+b^4))

/-- **Visibility and orientation can be separated even at a purely imaginary increment.**
Assume positive visibility in both models and a nonvanishing labeled imaginary reading
in the reference. Equal retained harmonic data identify visibility and the real
increment component; the remaining involution negates both imaginary increment and
orientation fidelity. At zero real component there are physical alternatives invisible
to the first two lags but separated by the fourth. The algebra does not need upper
bounds on gains or require the complex numbers to be probability harmonics.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan treats the evolution of walk distributions. The
reflected ternary endpoint calibration and the fourth-lag example are proved here. -/
theorem classify (a b g t A B G T : ℝ) (pg : 0 < g) (pG : 0 < G) (live : t * b ≠ 0) :
    let low := fun x y h s : ℝ ↦ (h*x,h*s*y,h*(x^2-y^2),h*s*(2*x*y))
    (readings a b g t=readings A B G T ↔ a=A ∧ g=G ∧
      ((b=B ∧ t=T) ∨ (b= -B ∧ t= -T))) ∧
      (low 0 (1/4) (1/2) (1/4)=low 0 (1/2) (1/8) (1/2) ∧
        readings 0 (1/4) (1/2) (1/4)≠readings 0 (1/2) (1/8) (1/2)) := by
  intro low; refine ⟨⟨?_,?_⟩,by norm_num [low,readings]⟩
  · intro e; simp only [readings,Prod.mk.injEq] at e; obtain ⟨h,i,j,k,l⟩ := e
    have bn := right_ne_zero_of_mul live
    have nz : g*t*b≠0 := by rw [mul_assoc]; exact mul_ne_zero pg.ne' live
    have same : a=A := by apply mul_left_cancel₀ nz; linear_combination k/2-A*i
    subst A; have equal : g=G := by
      by_cases z : a=0
      · subst a; ring_nf at j l
        have sq : b^2=B^2 := by
          apply mul_left_cancel₀ (mul_ne_zero pg.ne' (pow_ne_zero 2 bn)); linear_combination l+B^2*j
        exact mul_right_cancel₀ (pow_ne_zero 2 bn) (by linear_combination -j-G*sq)
      · exact mul_right_cancel₀ z h
    subst G; have s := mul_left_cancel₀ pg.ne' j; have tb : t*b=T*B := by
      apply mul_left_cancel₀ pg.ne'; linear_combination i
    have f : (b-B)*(b+B)=0 := by linear_combination -s
    refine ⟨rfl,rfl,?_⟩; rcases mul_eq_zero.mp f with z|z
    · have e := sub_eq_zero.mp z; subst B; exact Or.inl ⟨rfl,mul_right_cancel₀ bn tb⟩
    · have e : b= -B := by linarith only [z]
      exact Or.inr ⟨e,by apply mul_right_cancel₀ bn; linear_combination tb+T*z⟩
  · rintro ⟨rfl,rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ <;> simp only [readings,Prod.mk.injEq]; ring_nf; tauto

end MathlibExt.Probability.ReflectedTernaryWalkVisibility
