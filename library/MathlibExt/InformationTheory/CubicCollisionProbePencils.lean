/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-!
# Two-collision pencils for cubic evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan evaluates polynomial messages in
a field. The anonymous within-pair collision experiment and its precise ambiguity are derived
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CubicCollisionProbePencils

/-- **Evaluation of a cubic message in coefficient order.** A readout need not name
the field element it observes: a probe only certifies that two different arguments give
the same result. Lower degrees are included by allowing zero higher coefficients.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan encodes messages by field
evaluations. This coefficient model is used here to analyze unnamed collision observations. -/
def value {F : Type*} [Semiring F] (a b c d x : F) := a*x^3+b*x^2+c*x+d

/-- **Two distinct unordered collisions determine the pencil of cubic messages.**
For a cubic over an arbitrary field with nonzero leading coefficient, let two unequal
argument pairs be collision witnesses, different even after swapping the pair members.
All degree-at-most-three candidates satisfying those two witnesses are affine output
transforms of the cubic in coefficient space. A single collision permits a monic
quadratic obeying it that is outside this pencil. Neither distinct pair sums nor a
characteristic restriction is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan compares polynomial
evaluations. This recovery of cubic coefficients up to affine output transformations from two
collision witnesses is proved here. -/
theorem pencil {F : Type*} [Field F] (a b c d x y u v : F) (nz : a ≠ 0) (xy : x ≠ y)
    (uv : u ≠ v) (distinct : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))
    (left : value a b c d x = value a b c d y) (right : value a b c d u = value a b c d v) :
    (∀ A B C D : F,(value A B C D x=value A B C D y ∧ value A B C D u=value A B C D v) ↔
      ∃ k t : F,A=k*a ∧ B=k*b ∧ C=k*c ∧ D=k*d+t) ∧
      (value 0 1 (-(x+y)) 0 x=value 0 1 (-(x+y)) 0 y ∧ ¬∃ k : F,0=k*a ∧ 1=k*b) := by
  let s := fun z w : F ↦ z+w; let q := fun z w : F ↦ z^2+z*w+w^2
  have reduce (A B C D z w : F) (ne : z≠w) : value A B C D z=value A B C D w ↔
      A*q z w+B*s z w+C=0 := by
    dsimp [value,q,s]; have id : A*z^3+B*z^2+C*z+D-(A*w^3+B*w^2+C*w+D)=
        (z-w)*(A*(z^2+z*w+w^2)+B*(z+w)+C) := by ring
    rw [← sub_eq_zero,id,mul_eq_zero]; simp [sub_ne_zero.mpr ne]
  have l := (reduce a b c d x y xy).mp left; have r := (reduce a b c d u v uv).mp right
  have sep : s x y ≠ s u v := by
    intro h; have eq : q x y=q u v := by apply mul_left_cancel₀ nz; linear_combination l-r-b*h
    dsimp only [s,q] at h eq; have z : (x-u)*(x-v)=0 := by
      linear_combination eq-(y+v+u)*h
    rcases mul_eq_zero.mp z with z|z <;> apply distinct
    · left; exact ⟨sub_eq_zero.mp z,by linear_combination h-z⟩
    · right; exact ⟨sub_eq_zero.mp z,by linear_combination h-z⟩
  constructor
  · intro A B C D; rw [reduce _ _ _ _ _ _ xy,reduce _ _ _ _ _ _ uv]; constructor
    · rintro ⟨L,R⟩; let k := A/a; have ka : k*a=A := div_mul_cancel₀ _ nz
      have e : B=k*b := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr sep)
        linear_combination L-R-k*l+k*r+(q x y-q u v)*ka
      refine ⟨k,D-k*d,ka.symm,e,?_,by ring⟩; linear_combination L-k*l+q x y*ka-s x y*e
    · rintro ⟨k,t,rfl,rfl,rfl,rfl⟩; exact ⟨by linear_combination k*l,by linear_combination k*r⟩
  · refine ⟨by unfold value; ring,?_⟩; rintro ⟨k,h,e⟩
    have z := (mul_eq_zero.mp h.symm).resolve_right nz; rw [z,zero_mul] at e; exact one_ne_zero e

end MathlibExt.InformationTheory.CubicCollisionProbePencils
