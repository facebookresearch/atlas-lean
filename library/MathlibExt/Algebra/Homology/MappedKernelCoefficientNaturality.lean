/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MappedKernelHomologyFunctor
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Natural changes of coefficient functor

A natural transformation between zero-preserving coefficient functors
maps the original mapped-kernel rows. The derived homology charts turn
this into the native map of kernel-comparison cokernels. These maps are
natural in original commuting squares and retain the quotient-projection
formula, so arbitrary coefficient natural transformations can be used
without assuming that they are isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe vC uC vD uD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F F' : C ⥤ D) [F.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms]
  (η : F ⟶ F')

/-- A coefficient natural transformation maps all three objects of the original kernel row. -/
def mappedKernelCoefficientMap {X Y : C} (f : X ⟶ Y) [HasKernel f] :
    F.mappedKernelShortComplex f ⟶ F'.mappedKernelShortComplex f where
  τ₁ := η.app (kernel f)
  τ₂ := η.app X
  τ₃ := η.app Y
  comm₁₂ := (η.naturality (kernel.ι f)).symm
  comm₂₃ := (η.naturality f).symm

/-- The coefficient map agrees with the native map of comparison cokernels under homology. -/
theorem mappedKernelHomologyIso_target_naturality {X Y : C} (f : X ⟶ Y) [HasKernel f] :
    ShortComplex.homologyMap (F.mappedKernelCoefficientMap F' η f) ≫
        (F'.mappedKernelHomologyIso f).hom =
      (F.mappedKernelHomologyIso f).hom ≫
        cokernel.map (kernelComparison f F) (kernelComparison f F') (η.app (kernel f))
          (kernel.map (F.map f) (F'.map f) (η.app X) (η.app Y) (η.naturality f))
          (kernelComparison_target_naturality f F F' η).symm :=
  ShortComplex.homologyIsoCokernelLift_naturality (F.mappedKernelCoefficientMap F' η f)

variable [HasKernels C]

/-- Coefficient natural transformations act naturally on the mapped-kernel-row functor. -/
def mappedKernelShortComplexCoefficientNatTrans :
    F.mappedKernelShortComplexFunctor ⟶ F'.mappedKernelShortComplexFunctor where
  app a := F.mappedKernelCoefficientMap F' η a.hom
  naturality {a b} s := by
    apply ShortComplex.hom_ext
    · exact η.naturality (kernel.map a.hom b.hom s.left s.right s.w.symm)
    · exact η.naturality s.left
    · exact η.naturality s.right

/-- Applying native homology gives the natural change of mapped-kernel homology. -/
def mappedKernelHomologyCoefficientNatTrans :
    F.mappedKernelHomologyFunctor ⟶ F'.mappedKernelHomologyFunctor :=
  Functor.whiskerRight (F.mappedKernelShortComplexCoefficientNatTrans F' η)
    (ShortComplex.homologyFunctor D)

/-- Transporting homology gives the natural change of comparison-cokernel functor. -/
def kernelComparisonCokernelCoefficientNatTrans :
    F.kernelComparisonCokernelFunctor ⟶ F'.kernelComparisonCokernelFunctor :=
  F.mappedKernelHomologyNatIso.inv ≫ F.mappedKernelHomologyCoefficientNatTrans F' η ≫
    F'.mappedKernelHomologyNatIso.hom

/-- Its component is the native cokernel map of the coefficient comparison square. -/
theorem kernelComparisonCokernelCoefficientNatTrans_app (a : Arrow C) :
    (F.kernelComparisonCokernelCoefficientNatTrans F' η).app a =
      cokernel.map (kernelComparison a.hom F) (kernelComparison a.hom F')
        (η.app (kernel a.hom))
        (kernel.map (F.map a.hom) (F'.map a.hom)
          (η.app a.left) (η.app a.right) (η.naturality a.hom))
        (kernelComparison_target_naturality a.hom F F' η).symm := by
  apply (cancel_epi (F.mappedKernelHomologyIso a.hom).hom).1
  change (F.mappedKernelHomologyIso a.hom).hom ≫
      ((F.mappedKernelHomologyIso a.hom).inv ≫
        ShortComplex.homologyMap (F.mappedKernelCoefficientMap F' η a.hom) ≫
        (F'.mappedKernelHomologyIso a.hom).hom) = _
  rw [Iso.hom_inv_id_assoc]
  exact F.mappedKernelHomologyIso_target_naturality F' η a.hom

/-- The coefficient map retains the original quotient projection formula. -/
@[reassoc]
theorem kernelComparisonCokernelCoefficientNatTrans_app_π (a : Arrow C) :
    cokernel.π (kernelComparison a.hom F) ≫
        (F.kernelComparisonCokernelCoefficientNatTrans F' η).app a =
      kernel.map (F.map a.hom) (F'.map a.hom)
          (η.app a.left) (η.app a.right) (η.naturality a.hom) ≫
        cokernel.π (kernelComparison a.hom F') := by
  rw [F.kernelComparisonCokernelCoefficientNatTrans_app]
  simp only [cokernel.map, cokernel.π_desc]

omit F' [F'.PreservesZeroMorphisms] η in
/-- The identity coefficient transformation gives the identity mapped-row transformation. -/
theorem mappedKernelShortComplexCoefficientNatTrans_id :
    F.mappedKernelShortComplexCoefficientNatTrans F (𝟙 F) = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  apply ShortComplex.hom_ext <;> rfl

/-- Composition of coefficient transformations gives composition of mapped-row transformations. -/
theorem mappedKernelShortComplexCoefficientNatTrans_comp
    (F'' : C ⥤ D) [F''.PreservesZeroMorphisms] (θ : F' ⟶ F'') :
    F.mappedKernelShortComplexCoefficientNatTrans F'' (η ≫ θ) =
      F.mappedKernelShortComplexCoefficientNatTrans F' η ≫
        F'.mappedKernelShortComplexCoefficientNatTrans F'' θ := by
  apply NatTrans.ext
  funext a
  apply ShortComplex.hom_ext <;> rfl

omit F' [F'.PreservesZeroMorphisms] η in
/-- Identity coefficients give the identity comparison-cokernel transformation. -/
theorem kernelComparisonCokernelCoefficientNatTrans_id :
    F.kernelComparisonCokernelCoefficientNatTrans F (𝟙 F) = 𝟙 _ := by
  let W := (Functor.whiskeringRight (Arrow C) (ShortComplex D) D).obj
    (ShortComplex.homologyFunctor D)
  have h : F.mappedKernelHomologyCoefficientNatTrans F (𝟙 F) = 𝟙 _ := by
    change W.map (F.mappedKernelShortComplexCoefficientNatTrans F (𝟙 F)) = 𝟙 _
    rw [mappedKernelShortComplexCoefficientNatTrans_id, W.map_id]
  simp only [kernelComparisonCokernelCoefficientNatTrans,
    h, Category.id_comp, Iso.inv_hom_id]

/-- Composition of coefficient changes is retained on comparison cokernels. -/
theorem kernelComparisonCokernelCoefficientNatTrans_comp
    (F'' : C ⥤ D) [F''.PreservesZeroMorphisms] (θ : F' ⟶ F'') :
    F.kernelComparisonCokernelCoefficientNatTrans F'' (η ≫ θ) =
      F.kernelComparisonCokernelCoefficientNatTrans F' η ≫
        F'.kernelComparisonCokernelCoefficientNatTrans F'' θ := by
  let W := (Functor.whiskeringRight (Arrow C) (ShortComplex D) D).obj
    (ShortComplex.homologyFunctor D)
  have h : F.mappedKernelHomologyCoefficientNatTrans F'' (η ≫ θ) =
      F.mappedKernelHomologyCoefficientNatTrans F' η ≫
        F'.mappedKernelHomologyCoefficientNatTrans F'' θ := by
    change W.map (F.mappedKernelShortComplexCoefficientNatTrans F'' (η ≫ θ)) =
      W.map (F.mappedKernelShortComplexCoefficientNatTrans F' η) ≫
        W.map (F'.mappedKernelShortComplexCoefficientNatTrans F'' θ)
    rw [mappedKernelShortComplexCoefficientNatTrans_comp, W.map_comp]
  simp only [kernelComparisonCokernelCoefficientNatTrans,
    h, Category.assoc, Iso.hom_inv_id_assoc]

omit F' [F'.PreservesZeroMorphisms] η in
/-- Zero coefficient transformations give zero mapped-row transformations. -/
theorem mappedKernelShortComplexCoefficientNatTrans_zero :
    F.mappedKernelShortComplexCoefficientNatTrans F (0 : F ⟶ F) = 0 := by
  apply NatTrans.ext
  funext a
  apply ShortComplex.hom_ext <;> rfl

omit F' [F'.PreservesZeroMorphisms] η in
/-- Addition of coefficient transformations is retained on mapped rows. -/
theorem mappedKernelShortComplexCoefficientNatTrans_add (η₁ η₂ : F ⟶ F) :
    F.mappedKernelShortComplexCoefficientNatTrans F (η₁ + η₂) =
      F.mappedKernelShortComplexCoefficientNatTrans F η₁ +
        F.mappedKernelShortComplexCoefficientNatTrans F η₂ := by
  apply NatTrans.ext
  funext a
  apply ShortComplex.hom_ext <;> rfl

omit F' [F'.PreservesZeroMorphisms] η in
/-- Zero coefficients induce zero on comparison cokernels. -/
theorem kernelComparisonCokernelCoefficientNatTrans_zero :
    F.kernelComparisonCokernelCoefficientNatTrans F (0 : F ⟶ F) = 0 := by
  let W := (Functor.whiskeringRight (Arrow C) (ShortComplex D) D).obj
    (ShortComplex.homologyFunctor D)
  have h : F.mappedKernelHomologyCoefficientNatTrans F (0 : F ⟶ F) = 0 := by
    change W.map (F.mappedKernelShortComplexCoefficientNatTrans F (0 : F ⟶ F)) = 0
    rw [mappedKernelShortComplexCoefficientNatTrans_zero, W.map_zero]
  simp only [kernelComparisonCokernelCoefficientNatTrans, h, zero_comp, comp_zero]

omit F' [F'.PreservesZeroMorphisms] η in
/-- Addition of coefficients induces addition on comparison cokernels. -/
theorem kernelComparisonCokernelCoefficientNatTrans_add (η₁ η₂ : F ⟶ F) :
    F.kernelComparisonCokernelCoefficientNatTrans F (η₁ + η₂) =
      F.kernelComparisonCokernelCoefficientNatTrans F η₁ +
        F.kernelComparisonCokernelCoefficientNatTrans F η₂ := by
  let W := (Functor.whiskeringRight (Arrow C) (ShortComplex D) D).obj
    (ShortComplex.homologyFunctor D)
  have h : F.mappedKernelHomologyCoefficientNatTrans F (η₁ + η₂) =
      F.mappedKernelHomologyCoefficientNatTrans F η₁ +
        F.mappedKernelHomologyCoefficientNatTrans F η₂ := by
    change W.map (F.mappedKernelShortComplexCoefficientNatTrans F (η₁ + η₂)) =
      W.map (F.mappedKernelShortComplexCoefficientNatTrans F η₁) +
        W.map (F.mappedKernelShortComplexCoefficientNatTrans F η₂)
    rw [mappedKernelShortComplexCoefficientNatTrans_add, W.map_add]
  simp only [kernelComparisonCokernelCoefficientNatTrans, h,
    Preadditive.comp_add, Preadditive.add_comp]

omit η in
/-- A coefficient-functor isomorphism induces an isomorphism
of comparison-error functors. -/
def kernelComparisonCokernelCoefficientNatIso (e : F ≅ F') :
    F.kernelComparisonCokernelFunctor ≅ F'.kernelComparisonCokernelFunctor where
  hom := F.kernelComparisonCokernelCoefficientNatTrans F' e.hom
  inv := F'.kernelComparisonCokernelCoefficientNatTrans F e.inv
  hom_inv_id := by
    rw [← kernelComparisonCokernelCoefficientNatTrans_comp,
      e.hom_inv_id, kernelComparisonCokernelCoefficientNatTrans_id]
  inv_hom_id := by
    rw [← kernelComparisonCokernelCoefficientNatTrans_comp,
      e.inv_hom_id, kernelComparisonCokernelCoefficientNatTrans_id]

end CategoryTheory.Functor
