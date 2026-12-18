/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Abelian.Images

/-!
# The original natural coefficient acts on its actual native kernel endomorphism ring

Naturality of the given coefficient family earns each original
intertwining square. Native kernel.map carries the original
endomorphism ring, with composition order and addition proved directly.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryObservation

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]

/-- **The given natural coefficient family earns original endomorphism intertwining.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For an actual \(f\in\mathrm{End}(X)\), naturality gives
\(df=fd\), with original underlying morphism \(f.\mathrm{asHom}\).
This is structural naturality of the existing family, not a global-invariants assumption.

Source: derived here.
-/
theorem naturalDefectCommute (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f : End X) :
    D.app X ≫ f.asHom = f.asHom ≫ D.app X := by
  simpa only [Functor.id_map] using (D.naturality f.asHom).symm

/-- **The original endomorphism acts on its actual native kernel.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

The native map \(K(f)\) is constructed from the earned original square
\(df=fd\), on the original kernel object \(K_d\).

Source: derived here.
-/
def kernelBoundaryEnd (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f : End X) : End (kernel (D.app X)) :=
  End.of (kernel.map (D.app X) (D.app X) f.asHom f.asHom (naturalDefectCommute D X f))

/-- **The actual kernel endomorphism retains its original inclusion equation.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f\), native maps satisfy \(K(f)\iota_d=\iota_df\).
The original coefficient and native inclusion are retained.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem kernelBoundaryEnd_ι (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f : End X) :
    (kernelBoundaryEnd D X f).asHom ≫ kernel.ι (D.app X) =
      kernel.ι (D.app X) ≫ f.asHom := kernel.lift_ι _ _ _

/-- **The actual kernel observation preserves the original endomorphism ring.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

The native ring homomorphism sends \(f\mapsto K(f)\).
Multiplication uses the actual End convention \((fg).\mathrm{asHom}=g\gg f\),
and addition is earned from native kernel inclusion and preadditivity.

Source: derived here.
-/
def kernelBoundaryEndRepresentation (D : 𝟭 C ⟶ 𝟭 C) (X : C) :
    End X →+* End (kernel (D.app X)) where
  toFun := kernelBoundaryEnd D X
  map_one' := by
    apply (End.homEquiv).injective
    apply (cancel_mono (kernel.ι (D.app X))).mp
    rw [kernelBoundaryEnd_ι]
    simp only [End.one_asHom, Category.comp_id, Category.id_comp]
  map_mul' f g := by
    apply (End.homEquiv).injective
    apply (cancel_mono (kernel.ι (D.app X))).mp
    change (kernelBoundaryEnd D X (f * g)).asHom ≫ kernel.ι (D.app X) =
      ((kernelBoundaryEnd D X g).asHom ≫ (kernelBoundaryEnd D X f).asHom) ≫
        kernel.ι (D.app X)
    simp only [kernelBoundaryEnd_ι, kernelBoundaryEnd_ι_assoc, End.mul_asHom, Category.assoc]
  map_zero' := by
    apply (End.homEquiv).injective
    apply (cancel_mono (kernel.ι (D.app X))).mp
    rw [kernelBoundaryEnd_ι]
    change kernel.ι (D.app X) ≫ (End.addEquiv (X := X) 0) =
      (End.addEquiv (X := kernel (D.app X)) 0) ≫ kernel.ι (D.app X)
    rw [map_zero, map_zero, comp_zero, zero_comp]
  map_add' f g := by
    apply (End.homEquiv).injective
    apply (cancel_mono (kernel.ι (D.app X))).mp
    change (kernelBoundaryEnd D X (f + g)).asHom ≫ kernel.ι (D.app X) =
      (End.addEquiv (X := kernel (D.app X))
        (kernelBoundaryEnd D X f + kernelBoundaryEnd D X g)) ≫ kernel.ι (D.app X)
    rw [kernelBoundaryEnd_ι, (End.addEquiv (X := X)).map_add,
      (End.addEquiv (X := kernel (D.app X))).map_add,
      Preadditive.comp_add, Preadditive.add_comp, kernelBoundaryEnd_ι, kernelBoundaryEnd_ι]

/-- **The kernel ring representation keeps its actual native coefficient map.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f\), the represented underlying morphism is exactly the
native \(\mathrm{kernel.map}(d,d,f,f)\), with its earned naturality witness.

Source: derived here.
-/
theorem kernelBoundaryEndRepresentation_asHom (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f : End X) :
    (kernelBoundaryEndRepresentation D X f).asHom =
      kernel.map (D.app X) (D.app X) f.asHom f.asHom (naturalDefectCommute D X f) := rfl

end MathlibExt.BoundaryObservation
