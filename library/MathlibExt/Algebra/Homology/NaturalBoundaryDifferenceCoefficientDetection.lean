/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NaturalInvisibleIdealMiddleMultiplication

/-!
# Original boundary observation and its residual native middle factor detect coefficient equality

Equal actual boundary observations put the original coefficient
difference in the native invisible ideal. Its faithful middle probe
then detects equality, retaining the original endomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryObservation

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]

/-- **Equal actual boundary observations have their original invisible difference.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f,g\) with \(\Omega_D(f)=\Omega_D(g)\), define
\(r=f-g\in I_D\), retaining the original ambient endomorphism difference.

Source: derived here.
-/
def originalInvisibleDifference (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f g : End X)
    (h : boundaryEndRepresentation D X f = boundaryEndRepresentation D X g) :
    boundaryInvisibleIdeal D X :=
  ⟨f - g, (boundary_observation_eq_iff_difference D X f g).mp h⟩

/-- **The actual residual middle factor detects equality of original coefficients.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f,g\) with equal actual boundary observations, one has
\(f=g\) if and only if \(\Phi_I(f-g)=0\). The residual map is the actual native coimage-image
factor of the original difference, not an assumed expected result.

Source: derived here.
-/
theorem originalCoefficient_eq_iff_middleDifference_zero (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (f g : End X) (h : boundaryEndRepresentation D X f = boundaryEndRepresentation D X g) :
    f = g ↔ invisibleIdealMiddleProbe D X (originalInvisibleDifference D X f g h) = 0 := by
  rw [invisibleIdealMiddleProbe_zero_iff]
  constructor
  · rintro rfl
    apply Subtype.ext
    exact sub_self _
  · intro hz
    have hd := congrArg Subtype.val hz
    change f - g = 0 at hd
    exact sub_eq_zero.mp hd

/-- **The original residual difference retains its actual coimage-image factorization.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For the same original data, the exact native equation is
\(\pi_d\Phi_I(f-g)\iota_d=(f-g).\mathrm{asHom}\), retaining the original coefficient order.

Source: derived here.
-/
theorem originalInvisibleDifference_fac (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f g : End X)
    (h : boundaryEndRepresentation D X f = boundaryEndRepresentation D X g) :
    Abelian.coimage.π (D.app X) ≫
      invisibleIdealMiddleProbe D X (originalInvisibleDifference D X f g h) ≫
        Abelian.image.ι (D.app X) = (f - g).asHom :=
  invisibleIdealMiddleProbe_fac D X (originalInvisibleDifference D X f g h)

end MathlibExt.BoundaryObservation
