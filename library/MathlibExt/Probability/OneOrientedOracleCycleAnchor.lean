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
# An oriented anchor for score reassignment bills

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan approximates a finite oracle mean. The
access-weight and score reassignment experiment and its inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneOrientedOracleCycleAnchor

/-- **Access-weighted charge for swapping two oracle scores.** Subtract the two-key subtotal with
the scores exchanged from the original two-key subtotal. For finite sums this equals the total
change, since all other keys cancel. The charge is signed but is symmetric in the weight and score
vectors; it cannot by itself assign names to the two axes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle mean. This intervention
reassigns two scores while leaving their access weights at the original keys. -/
def swap {I : Type*} (p x : I → ℝ) (i j : I) := (p i-p j)*(x i-x j)

/-- **One directed cycle resolves the weight–score interchange in a transposition deck.**
Use every two-key charge and the signed difference between the forward and reverse
three-cycle bills on one triple. Relative to the base key $o$, the two anchors
span a nonzero determinant and the first varies on both axes. Equal readings
are equivalent to separate translations and reciprocal nonzero scalings of the
weight and score vectors. Swapping the vectors always preserves the two-key deck
but reverses the nonzero cycle reading.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates sampling through oracle averages.
This identification from score reassignments and one directed anchor is derived here. -/
theorem identify {I : Type*} (p x P X : I → ℝ) (o a b : I)
    (anchor : p a ≠ p o ∧ x a ≠ x o)
    (area : (p a - p o) * (x b - x o) ≠ (p b - p o) * (x a - x o)) :
    let cycle := fun (v w : I → ℝ) ↦ v o*w a+v a*w b+v b*w o-(v o*w b+v b*w a+v a*w o)
    (((∀ i j,swap p x i j=swap P X i j) ∧ cycle p x=cycle P X) ↔
      ∃ k : ℝ,k≠0 ∧ ∃ c d : ℝ,∀ i,P i=k*p i+c ∧ k*X i=x i+d) ∧
      ((∀ i j,swap p x i j=swap x p i j) ∧ cycle p x≠cycle x p) := by
  intro cycle; constructor
  · let u := fun i ↦ p i-p o; let v := fun i ↦ x i-x o
    let U := fun i ↦ P i-P o; let V := fun i ↦ X i-X o
    have ua : u a≠0 := sub_ne_zero.mpr anchor.1
    have va : v a≠0 := sub_ne_zero.mpr anchor.2
    have det : u a*v b-u b*v a≠0 := sub_ne_zero.mpr area
    constructor
    · rintro ⟨same,rot⟩; have diag i : u i*v i=U i*V i := same i o
      have symm i j : u i*v j+u j*v i=U i*V j+U j*V i := by
        have s := same i j; have l := diag i; have r := diag j
        dsimp only [swap,u,v,U,V] at *; linear_combination l+r-s
      have skew : u a*v b-u b*v a=U a*V b-U b*V a := by
        dsimp only [u,v,U,V,cycle] at *; linear_combination rot
      have left : u a*v b=U a*V b := by linear_combination (symm a b+skew)/2
      have right : u b*v a=U b*V a := by linear_combination (symm a b-skew)/2
      have un : U a≠0 := fun h ↦ mul_ne_zero ua va (by rw [diag a,h,zero_mul])
      let k := U a/u a; have nk : k≠0 := div_ne_zero un ua
      have base : k*u a=U a := div_mul_cancel₀ _ ua
      have aV : k*V a=v a := by
        apply mul_left_cancel₀ ua; linear_combination -(diag a)+V a*base
      have bV : k*V b=v b := by
        apply mul_left_cancel₀ ua; linear_combination -left+V b*base
      have bU : k*u b=U b := by
        apply mul_right_cancel₀ va; linear_combination k*right+U b*aV
      have aligned i : U i=k*u i ∧ k*V i=v i := by
        have row j (hu : k*u j=U j) (hv : k*V j=v j) :
            (U i-k*u i)*v j+k*u j*(k*V i-v i)=0 := by
          linear_combination -k*(symm i j)+k*V i*hu-U i*hv
        have z := row a base aV; have w := row b bU bV
        constructor
        · apply mul_right_cancel₀ det; linear_combination u a*w-u b*z
        · apply mul_left_cancel₀ (mul_ne_zero nk det); linear_combination v b*z-v a*w
      refine ⟨k,nk,P o-k*p o,k*X o-x o,?_⟩; intro i; obtain ⟨s,t⟩ := aligned i
      dsimp only [u,v,U,V] at s t; exact ⟨by linear_combination s,by linear_combination t⟩
    · rintro ⟨k,nz,c,d,rel⟩; have diff i j : k*(X i-X j)=x i-x j := by
        linear_combination (rel i).2-(rel j).2
      constructor
      · intro i j; dsimp [swap]; rw [(rel i).1,(rel j).1]; linear_combination -(p i-p j)*(diff i j)
      · dsimp only [cycle]; rw [(rel o).1,(rel a).1,(rel b).1]
        linear_combination -(p o)*(diff a b)-(p a)*(diff b o)-(p b)*(diff o a)
  · refine ⟨fun i j ↦ by dsimp [swap]; ring,?_⟩; intro bad; apply area
    dsimp only [cycle] at bad; linear_combination bad/2

end MathlibExt.Probability.OneOrientedOracleCycleAnchor
