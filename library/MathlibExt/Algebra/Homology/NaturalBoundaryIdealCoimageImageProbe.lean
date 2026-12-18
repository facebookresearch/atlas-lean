/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NaturalBoundaryObservationRingIdeal
public import MathlibExt.Algebra.Homology.NativeInvisibleMiddleAdditive

/-!
# The actual invisible ideal has a faithful original coimage-image coefficient probe

Native boundary-endomorphism invisibility gives the original ambient
zero equations. The existing unique coimage-image classification
then gives an additive probe that recovers each original ideal element.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryObservation

open CategoryTheory CategoryTheory.Limits MathlibExt.BoundaryInvisible

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]

/-- **A native invisible endomorphism is the original invisible coefficient.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f\in\mathrm{End}(X)\), ideal membership is equivalent to
membership of \(f.\mathrm{asHom}\) in the original invisible coefficient subgroup for \(d,d\).
The given family's naturality is the unchanged original intertwining witness.

Source: derived here.
-/
theorem boundaryInvisibleIdeal_original_iff (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f : End X) :
    f ∈ boundaryInvisibleIdeal D X ↔ f.asHom ∈ invisibleCoefficients (D.app X) (D.app X) := by
  rw [mem_boundaryInvisibleIdeal_iff,
    mem_invisibleCoefficients_iff _ _ f.asHom (naturalDefectCommute D X f)]
  constructor
  · rintro ⟨hk, hq⟩
    refine ⟨?_, ?_⟩
    · have h := congrArg End.asHom hk
      change kernel.map (D.app X) (D.app X) f.asHom f.asHom
        (naturalDefectCommute D X f) = End.addEquiv (X := kernel (D.app X)) 0 at h
      simpa only [map_zero] using h
    · have h := congrArg End.asHom hq
      change cokernel.map (D.app X) (D.app X) f.asHom f.asHom
        (naturalDefectCommute D X f) = End.addEquiv (X := cokernel (D.app X)) 0 at h
      simpa only [map_zero] using h
  · rintro ⟨hk, hq⟩
    refine ⟨?_, ?_⟩
    · apply (End.homEquiv).injective
      change kernel.map (D.app X) (D.app X) f.asHom f.asHom
        (naturalDefectCommute D X f) = End.addEquiv (X := kernel (D.app X)) 0
      simpa only [map_zero] using hk
    · apply (End.homEquiv).injective
      change cokernel.map (D.app X) (D.app X) f.asHom f.asHom
        (naturalDefectCommute D X f) = End.addEquiv (X := cokernel (D.app X)) 0
      simpa only [map_zero] using hq

/-- **The native ideal retains its original coefficient as an additive subgroup element.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

The actual additive map sends \(f\in I_D\) to its original
\(f.\mathrm{asHom}\), with both zero boundary equations and original naturality retained.

Source: derived here.
-/
def invisibleIdealOriginalCoefficient (D : 𝟭 C ⟶ 𝟭 C) (X : C) :
    boundaryInvisibleIdeal D X →+ invisibleCoefficients (D.app X) (D.app X) where
  toFun f := ⟨f.val.asHom, (boundaryInvisibleIdeal_original_iff D X f.val).mp f.property⟩
  map_zero' := by
    apply Subtype.ext
    exact (End.addEquiv (X := X)).map_zero
  map_add' f g := by
    apply Subtype.ext
    exact (End.addEquiv (X := X)).map_add f.val g.val

/-- **The actual ideal has its original additive middle-factor probe.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f\in I_D\), define \(\Phi_I(f):\mathrm{coim}\,d\to\mathrm{im}\,d\)
by the existing actual invisible-coefficient additive homomorphism.
The construction reuses the unique native factor, with no duplicate quotient or image factory.

Source: derived here.
-/
def invisibleIdealMiddleProbe (D : 𝟭 C ⟶ 𝟭 C) (X : C) :
    boundaryInvisibleIdeal D X →+ (Abelian.coimage (D.app X) ⟶ Abelian.image (D.app X)) :=
  (invisibleMiddleAddMonoidHom (D.app X) (D.app X)).comp
    (invisibleIdealOriginalCoefficient D X)

/-- **The actual ideal probe recovers the original endomorphism.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

The original native maps satisfy \(\pi_d\Phi_I(f)\iota_d=f.\mathrm{asHom}\).
Every original coefficient and its two-action structure are retained.

Source: derived here.
-/
theorem invisibleIdealMiddleProbe_fac (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (f : boundaryInvisibleIdeal D X) :
    Abelian.coimage.π (D.app X) ≫ invisibleIdealMiddleProbe D X f ≫
      Abelian.image.ι (D.app X) = f.val.asHom :=
  invisibleMiddleAddMonoidHom_fac _ _ (invisibleIdealOriginalCoefficient D X f)

/-- **The native ideal middle probe faithfully detects original invisible endomorphisms.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

If \(\Phi_I(f)=\Phi_I(g)\), then the original factorization gives
\(f.\mathrm{asHom}=g.\mathrm{asHom}\), hence \(f=g\) in the actual invisible ideal.

Source: derived here.
-/
theorem invisibleIdealMiddleProbe_injective (D : 𝟭 C ⟶ 𝟭 C) (X : C) :
    Function.Injective (invisibleIdealMiddleProbe D X) := by
  intro f g h
  apply Subtype.ext
  apply (End.homEquiv).injective
  calc
    f.val.asHom = Abelian.coimage.π (D.app X) ≫ invisibleIdealMiddleProbe D X f ≫
        Abelian.image.ι (D.app X) := (invisibleIdealMiddleProbe_fac D X f).symm
    _ = Abelian.coimage.π (D.app X) ≫ invisibleIdealMiddleProbe D X g ≫
        Abelian.image.ι (D.app X) := by rw [h]
    _ = g.val.asHom := invisibleIdealMiddleProbe_fac D X g

/-- **An actual invisible middle factor is zero exactly for the original zero endomorphism.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For \(f\in I_D\), \(\Phi_I(f)=0\) if and only if \(f=0\),
by the constructed additive probe's actual injectivity and map-zero law.

Source: derived here.
-/
theorem invisibleIdealMiddleProbe_zero_iff (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (f : boundaryInvisibleIdeal D X) : invisibleIdealMiddleProbe D X f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply invisibleIdealMiddleProbe_injective D X
    simpa only [map_zero] using h
  · rintro rfl
    exact (invisibleIdealMiddleProbe D X).map_zero

end MathlibExt.BoundaryObservation
