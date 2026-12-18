/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NaturalInvisibleIdealMiddleMultiplication

/-!
# Actual invisible square-zero coefficients are detected by their original middle transition

The faithful original ideal probe and its multiplication equation
give a native square-zero criterion. It uses the actual original
middle factor and image-to-coimage transition, without a nilpotence outcome premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryObservation

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]

/-- **The original invisible square is detected by its actual middle transition.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f\in I_D\), write \(m_f=\Phi_I(f)\) and
\(\delta_d=\iota_d\pi_d\). Then \(f^2=0\) exactly when \(m_f\delta_dm_f=0\),
by the actual multiplication equation and faithful original ideal probe.

Source: derived here.
-/
theorem invisibleIdeal_square_zero_iff_middle (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (f : boundaryInvisibleIdeal D X) :
    f.val ^ 2 = 0 ↔ invisibleIdealMiddleProbe D X f ≫
      (Abelian.image.ι (D.app X) ≫ Abelian.coimage.π (D.app X)) ≫
        invisibleIdealMiddleProbe D X f = 0 := by
  rw [pow_two]
  let ff : boundaryInvisibleIdeal D X :=
    ⟨f.val * f.val, invisibleIdeal_product_mem D X f f⟩
  have hm : invisibleIdealMiddleProbe D X ff = invisibleIdealMiddleProbe D X f ≫
      (Abelian.image.ι (D.app X) ≫ Abelian.coimage.π (D.app X)) ≫
        invisibleIdealMiddleProbe D X f := invisibleIdealMiddleProbe_mul D X f f
  constructor
  · intro h
    have hz : ff = 0 := by apply Subtype.ext; exact h
    rw [← hm, hz]
    exact (invisibleIdealMiddleProbe D X).map_zero
  · intro h
    have hz : invisibleIdealMiddleProbe D X ff = 0 := by rw [hm]; exact h
    have hf := (invisibleIdealMiddleProbe_zero_iff D X ff).mp hz
    exact congrArg Subtype.val hf

/-- **The original invisible square-zero criterion retains its actual coefficient factor.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For the same original \(f\), the product factorization is
\(\pi_d(m_f\delta_dm_f)\iota_d=(f^2).\mathrm{asHom}\),
with native image and coimage maps and the original coefficient square retained.

Source: derived here.
-/
theorem invisibleIdeal_square_middle_fac (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (f : boundaryInvisibleIdeal D X) :
    Abelian.coimage.π (D.app X) ≫ (invisibleIdealMiddleProbe D X f ≫
      (Abelian.image.ι (D.app X) ≫ Abelian.coimage.π (D.app X)) ≫
        invisibleIdealMiddleProbe D X f) ≫ Abelian.image.ι (D.app X) = (f.val ^ 2).asHom := by
  rw [pow_two, ← invisibleIdealMiddleProbe_mul]
  exact invisibleIdealMiddleProbe_fac D X
    ⟨f.val * f.val, invisibleIdeal_product_mem D X f f⟩

end MathlibExt.BoundaryObservation
