/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeInvisibleCoimageImageFactor

/-!
# The actual middle-factor assignment is additive and retains original coefficients faithfully

Uniqueness of the actual coimage-image factor proves its zero and
addition laws. The constructed native additive homomorphism is
injective because every original ambient coefficient is recovered.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryInvisible

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]
variable {X Y : C}

/-- **The original invisible-coefficient assignment is an actual additive homomorphism.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For the original subgroup of \(df=fe\), \(\iota_{\ker d}f=0\),
\(f\pi_{\mathrm{coker}\,e}=0\), the constructed map sends \(f\) to \(m_f\).
Its zero and addition laws follow from native factorization uniqueness.

Source: derived here.
-/
def invisibleMiddleAddMonoidHom (d : X ⟶ X) (e : Y ⟶ Y) :
    invisibleCoefficients d e →+ (Abelian.coimage d ⟶ Abelian.image e) where
  toFun f := invisibleMiddle d e f.val f.property.2.1 f.property.2.2
  map_zero' := by
    exact (invisibleMiddle_unique d e 0 (by simp) (by simp) 0 (by simp)).symm
  map_add' f g := by
    exact (invisibleMiddle_unique d e (f.val + g.val)
      (f + g).property.2.1 (f + g).property.2.2
      (invisibleMiddle d e f.val f.property.2.1 f.property.2.2 +
        invisibleMiddle d e g.val g.property.2.1 g.property.2.2)
      (by simp [Preadditive.comp_add, Preadditive.add_comp, invisibleMiddle_fac])).symm

/-- **The constructed additive assignment retains the original ambient coefficient.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For an actual subgroup element \(f\), the native equation is
\(\pi_d\Phi(f)\iota_e=f\), where \(\Phi\) is the constructed additive homomorphism.

Source: derived here.
-/
theorem invisibleMiddleAddMonoidHom_fac (d : X ⟶ X) (e : Y ⟶ Y)
    (f : invisibleCoefficients d e) :
    Abelian.coimage.π d ≫ invisibleMiddleAddMonoidHom d e f ≫ Abelian.image.ι e = f.val :=
  invisibleMiddle_fac d e f.val f.property.2.1 f.property.2.2

/-- **Actual middle coefficients detect equality of original invisible coefficients.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

If \(\Phi(f)=\Phi(g)\), then \(f=g\), since the native original
projection and inclusion recover both ambient coefficients. This is an earned faithful probe.

Source: derived here.
-/
theorem invisibleMiddleAddMonoidHom_injective (d : X ⟶ X) (e : Y ⟶ Y) :
    Function.Injective (invisibleMiddleAddMonoidHom d e) := by
  intro f g h
  apply Subtype.ext
  calc
    f.val = Abelian.coimage.π d ≫ invisibleMiddleAddMonoidHom d e f ≫
        Abelian.image.ι e := (invisibleMiddleAddMonoidHom_fac d e f).symm
    _ = Abelian.coimage.π d ≫ invisibleMiddleAddMonoidHom d e g ≫
        Abelian.image.ι e := by rw [h]
    _ = g.val := invisibleMiddleAddMonoidHom_fac d e g

end MathlibExt.BoundaryInvisible
