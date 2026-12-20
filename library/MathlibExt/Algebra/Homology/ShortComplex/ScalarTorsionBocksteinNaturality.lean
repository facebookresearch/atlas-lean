/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionBockstein

/-!
# Naturality on the component kernels and scalar quotients

An original row morphism gives maps of the kernels and cokernels of its component
scalar endomorphisms. The component charts intertwine these maps with the scalar
kernel and quotient rows. Consequently the Bockstein square commutes on the
actual component kernels and cokernels. Its arrows use the original first and
third components, even when the middle component is not invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.ScalarTorsion

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Every original morphism commutes with integer scalar multiplication. -/
theorem component_scalar_square {A B : C} (n : ℤ) (f : A ⟶ B) :
    (n • 𝟙 A) ≫ f = f ≫ (n • 𝟙 B) := by
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

/-- The scalar kernel map is induced by the original component morphism. -/
def scalarKernelMap {A B : C} (n : ℤ) (f : A ⟶ B) :
    kernel (n • 𝟙 A) ⟶ kernel (n • 𝟙 B) :=
  kernel.map _ _ f f (component_scalar_square n f)

/-- The scalar cokernel map is induced by the same original component morphism. -/
def scalarCokernelMap {A B : C} (n : ℤ) (f : A ⟶ B) :
    cokernel (n • 𝟙 A) ⟶ cokernel (n • 𝟙 B) :=
  cokernel.map _ _ f f (component_scalar_square n f)

/-- The scalar kernel map preserves the inclusion square. -/
@[reassoc]
theorem scalarKernelMap_ι {A B : C} (n : ℤ) (f : A ⟶ B) :
    scalarKernelMap n f ≫ kernel.ι (n • 𝟙 B) = kernel.ι (n • 𝟙 A) ≫ f :=
  kernel.lift_ι _ _ _

/-- The scalar cokernel map preserves the projection square. -/
@[reassoc]
theorem scalarCokernelMap_π {A B : C} (n : ℤ) (f : A ⟶ B) :
    cokernel.π (n • 𝟙 A) ≫ scalarCokernelMap n f = f ≫ cokernel.π (n • 𝟙 B) :=
  cokernel.π_desc _ _ _

variable {R T U : ShortComplex C} (hR : R.ShortExact) (hT : T.ShortExact) (n : ℤ)

/-- The inverse final torsion chart intertwines the original third component map. -/
@[reassoc]
theorem torsionX₃Iso_inv_naturality (α : R ⟶ T) :
    scalarKernelMap n α.τ₃ ≫ (torsionX₃Iso T n).inv =
      (torsionX₃Iso R n).inv ≫ (torsionRowMap n α).τ₃ := by
  exact kernel_map_comp_preserves_kernel_iso_inv
    (G := (ShortComplex.π₃ : ShortComplex C ⥤ C))
    (scalarHom R n) (scalarHom T n) α α (scalarHom_naturality n α)

/-- The forward first quotient chart intertwines the original first component map. -/
@[reassoc]
theorem quotientX₁Iso_hom_naturality (α : R ⟶ T) :
    (quotientX₁Iso R n).hom ≫ scalarCokernelMap n α.τ₁ =
      (quotientRowMap n α).τ₁ ≫ (quotientX₁Iso T n).hom := by
  exact preserves_cokernel_iso_comp_cokernel_map
    (G := (ShortComplex.π₁ : ShortComplex C ⥤ C))
    (scalarHom R n) (scalarHom T n) α α (scalarHom_naturality n α)

/-- The Bockstein is natural for original-row morphisms on both endpoints. -/
@[reassoc]
theorem bockstein_naturality (α : R ⟶ T) :
    scalarKernelMap n α.τ₃ ≫ bockstein T hT n =
      bockstein R hR n ≫ scalarCokernelMap n α.τ₁ := by
  calc
    _ = (scalarKernelMap n α.τ₃ ≫ (torsionX₃Iso T n).inv) ≫
        boundary T hT n ≫ (quotientX₁Iso T n).hom := by
      simp only [bockstein, Category.assoc]
    _ = (torsionX₃Iso R n).inv ≫
        ((torsionRowMap n α).τ₃ ≫ boundary T hT n) ≫
          (quotientX₁Iso T n).hom := by
      rw [torsionX₃Iso_inv_naturality]
      simp only [Category.assoc]
    _ = (torsionX₃Iso R n).inv ≫ boundary R hR n ≫
        ((quotientRowMap n α).τ₁ ≫ (quotientX₁Iso T n).hom) := by
      rw [boundary_naturality hR hT]
      simp only [Category.assoc]
    _ = _ := by
      rw [← quotientX₁Iso_hom_naturality]
      simp only [bockstein, Category.assoc]

/-- A zero Bockstein value stays zero after an original row morphism. -/
theorem bockstein_zero_value_map {A : C} (α : R ⟶ T)
    (x : A ⟶ kernel (n • 𝟙 R.X₃)) (hx : x ≫ bockstein R hR n = 0) :
    (x ≫ scalarKernelMap n α.τ₃) ≫ bockstein T hT n = 0 := by
  rw [Category.assoc, bockstein_naturality hR hT, ← Category.assoc,
    hx, Limits.zero_comp]

/-- If the original first component is an isomorphism, a nonzero Bockstein value
cannot disappear under the corresponding original-row morphism. -/
theorem bockstein_nonzero_value_map {A : C} (α : R ⟶ T) [IsIso α.τ₁]
    (x : A ⟶ kernel (n • 𝟙 R.X₃)) (hx : x ≫ bockstein R hR n ≠ 0) :
    (x ≫ scalarKernelMap n α.τ₃) ≫ bockstein T hT n ≠ 0 := by
  intro h
  apply hx
  apply (cancel_mono (scalarCokernelMap n α.τ₁)).1
  rw [Limits.zero_comp]
  simpa only [Category.assoc, bockstein_naturality hR hT] using h

end CategoryTheory.ShortComplex.ScalarTorsion
