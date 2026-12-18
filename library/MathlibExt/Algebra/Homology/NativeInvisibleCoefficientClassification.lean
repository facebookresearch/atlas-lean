/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeMiddleInducedOperators
public import MathlibExt.Algebra.Homology.NativeInvisibleMiddleAdditive

/-!
# Original invisible coefficients are additively classified by actual middle intertwiners

The original projection and inclusion inflate an actual middle
intertwiner to an invisible ambient coefficient. The constructed
middle assignment and this inflation are inverse additive maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryInvisible

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]
variable {X Y : C}

/-- **An actual middle intertwiner inflates to an original invisible coefficient.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For \(a\) with \(d_ca=ae_i\), define \(f_a=\pi_da\iota_e\).
Its original intertwining follows from the middle square, while its two boundary-zero
equations follow from the original native coimage and image conditions.

Source: derived here.
-/
def inflateMiddleCoefficient (d : X ⟶ X) (e : Y ⟶ Y)
    (a : middleOperatorCoefficients d e) : invisibleCoefficients d e :=
  ⟨Abelian.coimage.π d ≫ a.val ≫ Abelian.image.ι e, by
    refine ⟨(middleOperator_square_iff d e a.val).mp a.property, ?_, ?_⟩
    · change kernel.ι d ≫ cokernel.π (kernel.ι d) ≫ a.val ≫ Abelian.image.ι e = 0
      simp [cokernel.condition_assoc]
    · change (Abelian.coimage.π d ≫ a.val ≫ kernel.ι (cokernel.π e)) ≫ cokernel.π e = 0
      simp [Category.assoc]⟩

/-- **The original middle assignment lands in actual middle intertwiners.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For original invisible \(f\), its recovered ambient factorization and
original \(df=fe\) give \(d_c\Phi(f)=\Phi(f)e_i\).
No action, quotient, coefficient or scalar world is changed.

Source: derived here.
-/
def classifiedMiddleCoefficient (d : X ⟶ X) (e : Y ⟶ Y)
    (f : invisibleCoefficients d e) : middleOperatorCoefficients d e :=
  ⟨invisibleMiddleAddMonoidHom d e f, by
    apply (middleOperator_square_iff d e _).mpr
    rw [invisibleMiddleAddMonoidHom_fac]
    exact f.property.1⟩

/-- **The actual middle intertwiners classify original invisible coefficients additively.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

The earned native equivalence sends \(f\mapsto m_f\) and
\(a\mapsto\pi_da\iota_e\). Both inverse laws retain the original native maps,
and addition uses the constructed additive middle homomorphism.

Source: derived here.
-/
def invisibleCoefficientClassification (d : X ⟶ X) (e : Y ⟶ Y) :
    invisibleCoefficients d e ≃+ middleOperatorCoefficients d e where
  toFun := classifiedMiddleCoefficient d e
  invFun := inflateMiddleCoefficient d e
  left_inv f := by
    apply Subtype.ext
    exact invisibleMiddleAddMonoidHom_fac d e f
  right_inv a := by
    apply Subtype.ext
    exact (invisibleMiddle_unique d e
      (Abelian.coimage.π d ≫ a.val ≫ Abelian.image.ι e)
      (inflateMiddleCoefficient d e a).property.2.1
      (inflateMiddleCoefficient d e a).property.2.2 a.val (by rfl)).symm
  map_add' f g := by
    apply Subtype.ext
    exact (invisibleMiddleAddMonoidHom d e).map_add f g

/-- **Classification retains the original coefficient through its actual inverse.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For original \(f\), inflation of its classified middle value is exactly
\(f\). This is the recovered original ambient coefficient, not a chosen equivalent representative.

Source: derived here.
-/
theorem classification_inverse_original (d : X ⟶ X) (e : Y ⟶ Y)
    (f : invisibleCoefficients d e) :
    (invisibleCoefficientClassification d e).symm
      ((invisibleCoefficientClassification d e) f) = f :=
  (invisibleCoefficientClassification d e).symm_apply_apply f

end MathlibExt.BoundaryInvisible
