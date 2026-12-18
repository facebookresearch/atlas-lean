/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NaturalKernelBoundaryEndRepresentation

/-!
# The original natural coefficient acts on its actual native cokernel endomorphism ring

Native cokernel.map uses the earned original endomorphism square.
Original quotient projection cancellation proves ring multiplication
and addition, retaining the actual End composition convention.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryObservation

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]

/-- **The original endomorphism acts on its actual native quotient object.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For the actual \(f\in\mathrm{End}(X)\), define \(Q(f)\) by native
cokernel.map and the given family's original naturality square.

Source: derived here.
-/
def cokernelBoundaryEnd (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f : End X) :
    End (cokernel (D.app X)) :=
  End.of (cokernel.map (D.app X) (D.app X) f.asHom f.asHom (naturalDefectCommute D X f))

/-- **The actual quotient endomorphism retains its original projection equation.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f\), the native maps satisfy \(\pi_dQ(f)=f\pi_d\).
The original quotient projection and coefficient are unchanged.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem cokernelBoundaryEnd_π (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f : End X) :
    cokernel.π (D.app X) ≫ (cokernelBoundaryEnd D X f).asHom =
      f.asHom ≫ cokernel.π (D.app X) := cokernel.π_desc _ _ _

/-- **The actual quotient observation preserves the original endomorphism ring.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

The native ring homomorphism sends \(f\mapsto Q(f)\), with actual
End multiplication \((fg).\mathrm{asHom}=g\gg f\). Addition follows from
original quotient epimorphic cancellation and preadditivity.

Source: derived here.
-/
def cokernelBoundaryEndRepresentation (D : 𝟭 C ⟶ 𝟭 C) (X : C) :
    End X →+* End (cokernel (D.app X)) where
  toFun := cokernelBoundaryEnd D X
  map_one' := by
    apply (End.homEquiv).injective
    apply (cancel_epi (cokernel.π (D.app X))).mp
    rw [cokernelBoundaryEnd_π]
    simp only [End.one_asHom, Category.comp_id, Category.id_comp]
  map_mul' f g := by
    apply (End.homEquiv).injective
    apply (cancel_epi (cokernel.π (D.app X))).mp
    change cokernel.π (D.app X) ≫ (cokernelBoundaryEnd D X (f * g)).asHom =
      cokernel.π (D.app X) ≫
        ((cokernelBoundaryEnd D X g).asHom ≫ (cokernelBoundaryEnd D X f).asHom)
    simp only [Category.assoc, cokernelBoundaryEnd_π, cokernelBoundaryEnd_π_assoc,
      End.mul_asHom]
  map_zero' := by
    apply (End.homEquiv).injective
    apply (cancel_epi (cokernel.π (D.app X))).mp
    rw [cokernelBoundaryEnd_π]
    change (End.addEquiv (X := X) 0) ≫ cokernel.π (D.app X) =
      cokernel.π (D.app X) ≫ (End.addEquiv (X := cokernel (D.app X)) 0)
    rw [map_zero, map_zero, zero_comp, comp_zero]
  map_add' f g := by
    apply (End.homEquiv).injective
    apply (cancel_epi (cokernel.π (D.app X))).mp
    change cokernel.π (D.app X) ≫ (cokernelBoundaryEnd D X (f + g)).asHom =
      cokernel.π (D.app X) ≫
        (End.addEquiv (X := cokernel (D.app X))
          (cokernelBoundaryEnd D X f + cokernelBoundaryEnd D X g))
    rw [cokernelBoundaryEnd_π, (End.addEquiv (X := X)).map_add,
      (End.addEquiv (X := cokernel (D.app X))).map_add,
      Preadditive.add_comp, Preadditive.comp_add, cokernelBoundaryEnd_π, cokernelBoundaryEnd_π]

/-- **The quotient ring representation keeps its actual native coefficient map.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f\), the represented underlying morphism is exactly the
native \(\mathrm{cokernel.map}(d,d,f,f)\), with its earned naturality witness.

Source: derived here.
-/
theorem cokernelBoundaryEndRepresentation_asHom (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f : End X) :
    (cokernelBoundaryEndRepresentation D X f).asHom =
      cokernel.map (D.app X) (D.app X) f.asHom f.asHom (naturalDefectCommute D X f) := rfl

end MathlibExt.BoundaryObservation
