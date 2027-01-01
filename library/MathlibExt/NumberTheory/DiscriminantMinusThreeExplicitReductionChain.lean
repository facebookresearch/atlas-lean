/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.RootLattice

/-! # An explicit three-step reduction at discriminant minus three -/

namespace MetaMathlibExt
open BinaryQuadraticForm
open scoped MatrixGroups

/-- **The form $(3,9,7)$ reduces to $(1,1,1)$ in three specified substitutions.**
Write $(a,b,c)$ for the form $ax^2+bxy+cy^2$, and for an integer $t$ let the shear by $t$ be
the substitution $(x,y)\mapsto(x+ty,y)$. The shear by $-2$, the determinant-one swap
$(x,y)\mapsto(-y,x)$, and the shear by $-1$ give successively $(3,-3,1)$, $(1,3,3)$ and
$(1,1,1)$, which is Gauss-reduced. The initial form $(3,9,7)$ has discriminant $-3$ and is
properly equivalent to $(1,1,1)$.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf),
Chapter 4, §4.2, example following Proposition 4.6, p. 63. -/
public theorem discriminant_minus_three_explicit_reduction_chain :
    let S (t : ℤ) : SL(2, ℤ) := ⟨!![1,t;0,1], by simp [Matrix.det_fin_two_of]⟩
    let J : SL(2, ℤ) := ⟨!![0,-1;1,0], by decide⟩
    substitute (3,9,7) (S (-2)) = (3,-3,1) ∧
      substitute (3,-3,1) J = (1,3,3) ∧ substitute (1,3,3) (S (-1)) = (1,1,1) ∧
      discrim 3 9 7 = -3 ∧ IsGaussReduced 1 1 1 ∧ ProperlyEquivalent (3,9,7) (1,1,1) := by
  dsimp only; refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · norm_num [IsGaussReduced,discrim]
  · refine ⟨⟨!![-2,1;1,-1],by decide⟩,?_⟩; decide +kernel

end MetaMathlibExt
