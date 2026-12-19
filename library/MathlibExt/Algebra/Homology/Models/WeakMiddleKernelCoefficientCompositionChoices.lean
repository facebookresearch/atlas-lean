/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakMiddleKernelSourceCoefficientMaps

/-!
# Coefficient composition and original reverse-choice coherence on native kernels

The actual native kernel-class coefficient map is functorial in arbitrary
coefficient transformations. Identity and successive transformations retain
the original homology components and order. Original reverse cochain maps that
are homotopic give the same actual linear kernel lift.

These laws concern native kernel restrictions of original maps. No expected
comparison Iso, exact coefficient or preferred class-lift choice is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uR vM

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {R : Type uR} [Ring R]
  (S : ShortComplex (HomologicalComplex C c))
  (F G : C ⥤ ModuleCat.{vM} R) [F.Additive] [G.Additive] (i : ι)

/-- The identity coefficient transformation gives the identity on the actual
native kernel-class module. The original complex and homology functors retain
the same underlying kernel classes, with no family-comparison premise. -/
theorem nativeKernelCoefficientMap_identity :
    nativeKernelCoefficientMap S F i F (𝟙 F) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change homologyMap (((𝟙 F).mapHomologicalComplex c).app S.X₂) i x.1 = x.1
  simp only [NatTrans.mapHomologicalComplex_id, NatTrans.id_app, homologyMap_id]
  rfl

/-- Two successive arbitrary coefficient transformations compose on actual
kernel classes in their stated order. Native mapped-complex transformation
composition and homology functoriality prove the equality, without an exact
coefficient-composition comparison or expected kernel Iso. -/
theorem nativeKernelCoefficientMap_comp
    (H : C ⥤ ModuleCat.{vM} R) [H.Additive] (τ : F ⟶ G) (υ : G ⟶ H) :
    (nativeKernelCoefficientMap S G i H υ).comp (nativeKernelCoefficientMap S F i G τ) =
      nativeKernelCoefficientMap S F i H (τ ≫ υ) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change homologyMap ((υ.mapHomologicalComplex c).app S.X₂) i
      (homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x.1) =
    homologyMap (((τ ≫ υ).mapHomologicalComplex c).app S.X₂) i x.1
  rw [NatTrans.mapHomologicalComplex_comp]
  simp only [NatTrans.comp_app, homologyMap_comp]
  rfl

/-- Original forward homotopies of two reverse cochain choices identify
their actual linear native kernel-class lifts. The supplied homotopy is of
original maps, and native coefficient homology earns the lift equality;
neither a preferred reverse map nor equality of desired class outputs is assumed. -/
theorem nativeKernelClassLift_reverse_choice (r r' : S.X₂ ⟶ S.X₁)
    (choice : Homotopy r r') :
    nativeKernelClassLift S r F i = nativeKernelClassLift S r' F i := by
  ext x
  exact ConcreteCategory.congr_hom ((F.mapHomotopy choice).homologyMap_eq i) x.1

/-- The coefficient square of the actual kernel-class lift is independent
of an original homotopic reverse-map choice. Native homology identifies both
choices and retains the original coefficient components, without a faithful
or invertible transformation assumption. -/
theorem nativeKernelClassLift_coefficient_choice (r r' : S.X₂ ⟶ S.X₁)
    (choice : Homotopy r r') (τ : F ⟶ G) :
    (nativeKernelClassLift S r' G i).comp (nativeKernelCoefficientMap S F i G τ) =
      (homologyMap ((τ.mapHomologicalComplex c).app S.X₁) i).hom.comp
        (nativeKernelClassLift S r F i) := by
  rw [← nativeKernelClassLift_reverse_choice S G i r r' choice]
  exact nativeKernelClassLift_coefficient_square S F i G r τ

/-- An actual native kernel-class lift transports through two arbitrary
coefficient transformations in the original order. The equality is the two
coefficient-lift squares, not an additional composition-Iso or class-choice premise. -/
theorem nativeKernelClassLift_two_coefficients
    (H : C ⥤ ModuleCat.{vM} R) [H.Additive] (r : S.X₂ ⟶ S.X₁)
    (τ : F ⟶ G) (υ : G ⟶ H) :
    (nativeKernelClassLift S r H i).comp
      ((nativeKernelCoefficientMap S G i H υ).comp (nativeKernelCoefficientMap S F i G τ)) =
    (homologyMap ((υ.mapHomologicalComplex c).app S.X₁) i).hom.comp
      ((homologyMap ((τ.mapHomologicalComplex c).app S.X₁) i).hom.comp
        (nativeKernelClassLift S r F i)) := by
  ext x
  exact reverse_class_successive_coefficients S r F i G H τ υ x.1

end HomologicalComplex.NativeHomotopyModels
