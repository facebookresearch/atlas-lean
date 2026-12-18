/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductActionInvisibleMiddleCoefficients
public import MathlibExtTest.Algebra.Homology.RegularMatrixTwoActionKernelQuotient

/-!
# The noncommutative two-action invisible coefficient has a detected native middle factor

The published original coefficient2E12 is twice its selected defect.
It induces zero on both original boundary objects, but its actual
native middle factor remains nonzero and retains both monoid actions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NoncommMatrixInvisible

open CategoryTheory CategoryTheory.Limits MathlibExt.BoundaryInvisible
open MathlibExt.ProductActionScalar MathlibExtTest.RegularMatrixTwoAction

local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)
local notation "d" => firstLoopActionDefect (R := S) g (fun m => mul_comm _ _) X

/-- **The original coefficient2E12 is twice the actual selected defect.**
Use the published original noncommutative ring \(S=M_2(\mathbb Z/4)\),
its right-regular product action \(X\), selected first defect \(d=E_{12}\),
and original coefficient \(f=2E_{12}\). Both monoid actions retain their native meaning.

For the original \(X\) and native defect \(d(x)=xE_{12}\), the published
\(f(x)=x(2E_{12})\) satisfies \(f=d+d\). The noncommutative factor order is retained.

Source: derived here.
-/
theorem coefficient_eq_twice_defect : coefficient = 2 • d := by
  rw [two_nsmul]
  apply Action.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x * p = d.hom x + d.hom x
  rw [X_defect_hom]
  change x * p = x * e + x * e
  rw [p, two_mul, mul_add]

/-- **The original nonzero two-action coefficient is an actual invisible subgroup element.**
Use the published original noncommutative ring \(S=M_2(\mathbb Z/4)\),
its right-regular product action \(X\), selected first defect \(d=E_{12}\),
and original coefficient \(f=2E_{12}\). Both monoid actions retain their native meaning.

Since \(f=d+d\), original kernel and cokernel conditions give
\(\iota_{\ker d}f=f\pi_{\mathrm{coker}\,d}=0\).
The existing selected-defect intertwining retains both original monoid actions.

Source: derived here.
-/
def invisibleMatrixCoefficient : invisibleCoefficients d d := ⟨coefficient, by
  refine ⟨firstLoopActionDefect_coefficient_square g (fun m => mul_comm _ _) coefficient,
    ?_, ?_⟩
  · rw [coefficient_eq_twice_defect, two_nsmul, Preadditive.comp_add,
      kernel.condition, zero_add]
  · rw [coefficient_eq_twice_defect, two_nsmul, Preadditive.add_comp,
      cokernel.condition, zero_add]⟩

/-- **Both original native matrix boundary coefficients vanish.**
Use the published original noncommutative ring \(S=M_2(\mathbb Z/4)\),
its right-regular product action \(X\), selected first defect \(d=E_{12}\),
and original coefficient \(f=2E_{12}\). Both monoid actions retain their native meaning.

The actual \(K(f),Q(f)\) of the published nonzero \(f=2E_{12}\)
are zero, with the original action coefficient and intertwining witness retained.

Source: derived here.
-/
theorem original_matrix_boundary_zero :
    kernel.map d d coefficient coefficient
      (firstLoopActionDefect_coefficient_square g (fun m => mul_comm _ _) coefficient) = 0 ∧
    cokernel.map d d coefficient coefficient
      (firstLoopActionDefect_coefficient_square g (fun m => mul_comm _ _) coefficient) = 0 :=
  (mem_invisibleCoefficients_iff d d coefficient
    (firstLoopActionDefect_coefficient_square g (fun m => mul_comm _ _) coefficient)).mp
      invisibleMatrixCoefficient.property

/-- **The original noncommutative coefficient has its actual native action middle factor.**
Use the published original noncommutative ring \(S=M_2(\mathbb Z/4)\),
its right-regular product action \(X\), selected first defect \(d=E_{12}\),
and original coefficient \(f=2E_{12}\). Both monoid actions retain their native meaning.

Let \(m_f=\Phi(f):\mathrm{coim}\,d\to\mathrm{im}\,d\) in the original
two-action category. Its native action morphism retains both original monoid loops.

Source: derived here.
-/
def matrixMiddle : Abelian.coimage d ⟶ Abelian.image d :=
  invisibleMiddleAddMonoidHom d d invisibleMatrixCoefficient

/-- **The native middle factor recovers the original matrix coefficient.**
Use the published original noncommutative ring \(S=M_2(\mathbb Z/4)\),
its right-regular product action \(X\), selected first defect \(d=E_{12}\),
and original coefficient \(f=2E_{12}\). Both monoid actions retain their native meaning.

The actual original equation is \(\pi_dm_f\iota_d=f\), with native
coimage projection, image inclusion and the published coefficient2E12 unchanged.

Source: derived here.
-/
theorem matrixMiddle_fac : Abelian.coimage.π d ≫ matrixMiddle ≫ Abelian.image.ι d =
    coefficient := invisibleMiddleAddMonoidHom_fac d d invisibleMatrixCoefficient

/-- **The original matrix middle factor is nonzero.**
Use the published original noncommutative ring \(S=M_2(\mathbb Z/4)\),
its right-regular product action \(X\), selected first defect \(d=E_{12}\),
and original coefficient \(f=2E_{12}\). Both monoid actions retain their native meaning.

The native original factorization recovers the published \(f\ne0\),
so \(m_f\ne0\) even though the actual native kernel and quotient coefficients both vanish.

Source: derived here.
-/
theorem matrixMiddle_nonzero : matrixMiddle ≠ 0 := by
  intro h
  have hf := matrixMiddle_fac
  rw [h, comp_zero, zero_comp] at hf
  exact coefficient_nonzero hf.symm

/-- **The actual middle coefficient retains the original independent second action.**
Use the published original noncommutative ring \(S=M_2(\mathbb Z/4)\),
its right-regular product action \(X\), selected first defect \(d=E_{12}\),
and original coefficient \(f=2E_{12}\). Both monoid actions retain their native meaning.

For original \(q\in(\mathrm{coim}\,d).V\), the native map satisfies
\(m_f(\rho(1,g)q)=\rho(1,g)m_f(q)\), with the original scalar-three second loop retained.

Source: derived here.
-/
theorem matrixMiddle_second_value (q : (Abelian.coimage d).V) :
    matrixMiddle.hom (((Abelian.coimage d).ρ (1, g)).asHom q) =
      ((Abelian.image d).ρ (1, g)).asHom (matrixMiddle.hom q) :=
  productActionMiddle_second_value g (fun m => mul_comm _ _) matrixMiddle g q

/-- **The native classification recovers the original invisible matrix coefficient.**
Use the published original noncommutative ring \(S=M_2(\mathbb Z/4)\),
its right-regular product action \(X\), selected first defect \(d=E_{12}\),
and original coefficient \(f=2E_{12}\). Both monoid actions retain their native meaning.

The actual inverse applied to the classified \(f\) returns the same original
coefficient2E12, retaining its two action structures and original zero-boundary equations.

Source: derived here.
-/
theorem original_matrix_classification :
    (invisibleCoefficientClassification d d).symm
      ((invisibleCoefficientClassification d d) invisibleMatrixCoefficient) =
      invisibleMatrixCoefficient :=
  (invisibleCoefficientClassification d d).symm_apply_apply invisibleMatrixCoefficient

end MathlibExtTest.NoncommMatrixInvisible
