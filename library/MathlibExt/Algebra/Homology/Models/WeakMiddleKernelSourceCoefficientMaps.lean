/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakMiddleNativeKernelSections
public import MathlibExt.Algebra.Homology.Models.WeakReverseMixedCoefficientClassLifts

/-!
# Actual native kernel-class maps and weak reverse-map sections

Original source morphisms and arbitrary coefficient transformations induce
native linear maps on the actual second-homology-map kernels. Their defining
membership proofs use only the original source square and coefficient naturality.
The original reverse cochain maps give natural linear class lifts whenever their
source square is supplied up to an original chain homotopy.

No kernel comparison Iso, exact coefficient or preferred class witness is an
input. The source and coefficient kernel maps commute in their original order.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uR vM

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {R : Type uR} [Ring R]
  (S T : ShortComplex (HomologicalComplex C c))
  (F : C ⥤ ModuleCat.{vM} R) [F.Additive] (i : ι)

/-- An original source morphism induces an actual linear map on the native
second-map kernel classes. Its underlying map is the original middle-component
homology image, and the original row square proves kernel membership; no
coefficient exactness or expected kernel comparison is assumed. -/
def nativeKernelSourceMap (a : S ⟶ T) :
    imageKernelClassModule S F i →ₗ[R] imageKernelClassModule T F i :=
  ((homologyMap ((F.mapHomologicalComplex c).map a.τ₂) i).hom.comp
    (imageKernelClassModule S F i).subtype).codRestrict
      (imageKernelClassModule T F i)
      (by intro x; exact original_source_kernel_class_zero S T a F i x.1 x.2)

/-- The original source kernel map evaluates to the actual middle-component
native homology map on the original underlying kernel class. This keeps its
cochain producer explicit, rather than choosing a kernel lift or reader. -/
theorem nativeKernelSourceMap_apply (a : S ⟶ T) (x : imageKernelClassModule S F i) :
    (nativeKernelSourceMap S T F i a x).1 =
      homologyMap ((F.mapHomologicalComplex c).map a.τ₂) i x.1 := rfl

/-- Identity source morphisms act by the identity on the actual native
kernel-class module. Native complex and homology functoriality retain the
original kernel classes, without an assumed family identification. -/
theorem nativeKernelSourceMap_identity :
    nativeKernelSourceMap S S F i (𝟙 S) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [nativeKernelSourceMap_apply, Functor.map_id, homologyMap_id]
  rfl

/-- Successive original source morphisms retain their stated order on native
kernel classes. The formula is actual complex/homology functoriality and kernel
restriction, without an expected source-composition comparison. -/
theorem nativeKernelSourceMap_comp
    (U : ShortComplex (HomologicalComplex C c)) (a : S ⟶ T) (b : T ⟶ U) :
    (nativeKernelSourceMap T U F i b).comp (nativeKernelSourceMap S T F i a) =
      nativeKernelSourceMap S U F i (a ≫ b) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change homologyMap ((F.mapHomologicalComplex c).map b.τ₂) i
      (homologyMap ((F.mapHomologicalComplex c).map a.τ₂) i x.1) =
    homologyMap ((F.mapHomologicalComplex c).map (a.τ₂ ≫ b.τ₂)) i x.1
  rw [Functor.map_comp, homologyMap_comp]
  rfl

/-- A weak original reverse source square makes the actual linear kernel
lift natural under the original source kernel map. The supplied homotopy is
of original cochain maps; native homology earns the section-map equation without
a strict reverse square or chosen natural class-lift family. -/
theorem nativeKernelClassLift_source_square
    (rS : S.X₂ ⟶ S.X₁) (rT : T.X₂ ⟶ T.X₁) (a : S ⟶ T)
    (q : Homotopy (a.τ₂ ≫ rT) (rS ≫ a.τ₁)) :
    (nativeKernelClassLift T rT F i).comp (nativeKernelSourceMap S T F i a) =
      (homologyMap ((F.mapHomologicalComplex c).map a.τ₁) i).hom.comp
        (nativeKernelClassLift S rS F i) := by
  ext x
  exact weak_reverse_source_class_square S T rS rT a q F i x.1

section Coefficient

variable (G : C ⥤ ModuleCat.{vM} R) [G.Additive]

/-- An arbitrary coefficient transformation gives an actual native linear
kernel-class map. Its original middle-component homology image carries the
kernel condition by coefficient naturality, without exactness, faithfulness
or invertibility assumptions on the transformation. -/
def nativeKernelCoefficientMap (τ : F ⟶ G) :
    imageKernelClassModule S F i →ₗ[R] imageKernelClassModule S G i :=
  ((homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i).hom.comp
    (imageKernelClassModule S F i).subtype).codRestrict
      (imageKernelClassModule S G i)
      (by intro x; exact kernel_class_coefficient_zero S F i G τ x.1 x.2)

/-- The coefficient kernel map retains the original underlying coefficient
homology class map. This is the actual native restriction, without a separately
supplied kernel comparison or preferred class representative. -/
theorem nativeKernelCoefficientMap_apply (τ : F ⟶ G) (x : imageKernelClassModule S F i) :
    (nativeKernelCoefficientMap S F i G τ x).1 =
      homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i x.1 := rfl

/-- The actual original reverse-map linear kernel lift commutes with an
arbitrary coefficient transformation. Native original-map naturality gives
the section equation, with no coefficient-exactness or expected comparison
Iso included in the hypotheses. -/
theorem nativeKernelClassLift_coefficient_square (rS : S.X₂ ⟶ S.X₁) (τ : F ⟶ G) :
    (nativeKernelClassLift S rS G i).comp (nativeKernelCoefficientMap S F i G τ) =
      (homologyMap ((τ.mapHomologicalComplex c).app S.X₁) i).hom.comp
        (nativeKernelClassLift S rS F i) := by
  ext x
  exact reverse_class_coefficient_naturality S rS F i G τ x.1

/-- Original source and coefficient kernel-class maps commute in their
stated order. Naturality on the original middle cochain component earns the
linear-map equality, without an assumed kernel interchange or exact coefficient. -/
theorem nativeKernelSourceCoefficient_square (a : S ⟶ T) (τ : F ⟶ G) :
    (nativeKernelSourceMap S T G i a).comp (nativeKernelCoefficientMap S F i G τ) =
      (nativeKernelCoefficientMap T F i G τ).comp (nativeKernelSourceMap S T F i a) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hh := congrArg (fun q => homologyMap q i)
    ((τ.mapHomologicalComplex c).naturality a.τ₂)
  have square : homologyMap ((F.mapHomologicalComplex c).map a.τ₂) i ≫
      homologyMap ((τ.mapHomologicalComplex c).app T.X₂) i =
    homologyMap ((τ.mapHomologicalComplex c).app S.X₂) i ≫
      homologyMap ((G.mapHomologicalComplex c).map a.τ₂) i := by
    simpa only [homologyMap_comp] using hh
  exact (ConcreteCategory.congr_hom square x.1).symm

end Coefficient

end HomologicalComplex.NativeHomotopyModels
