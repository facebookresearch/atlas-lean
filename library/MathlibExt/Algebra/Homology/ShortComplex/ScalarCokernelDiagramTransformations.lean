/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarCokernelFamilies

/-!
# Natural transformations of scalar cokernel-row diagrams

The scalar-row construction on the identity diagram gives a single additive
functor from objects to native cokernel rows. Every arbitrary scalar-row diagram
is its precomposition. Original natural transformations therefore induce row
transformations by native whiskering, and their identities, ordered composition
and quotient components retain the original diagram maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v uJ vJ

variable {C : Type u} [Category.{v} C] [Abelian C] (n : ℤ)

/-- The scalar cokernel-row construction is the existing identity-diagram functor. -/
abbrev scalarCokernelFunctor : C ⥤ ShortComplex C := scalarCokernelRowFunctor (𝟭 C) n

/-- The scalar row functor is additive on every original morphism. -/
instance scalarCokernelFunctor_additive : (scalarCokernelFunctor (C := C) n).Additive where
  map_add {M N u v} := by
    apply ShortComplex.Hom.ext
    · rfl
    · rfl
    · apply (cancel_epi (cokernel.π (n • 𝟙 M))).1
      simp only [scalarCokernelFunctor, scalarCokernelRowFunctor,
        scalarCokernelDiagramMap, ShortComplex.add_τ₃, cokernel.map,
        cokernel.π_desc, Preadditive.comp_add, Preadditive.add_comp]

variable {J : Type uJ} [Category.{vJ} J] (F G H : J ⥤ C)

/-- Arbitrary scalar-row diagrams are exact precompositions of the single scalar functor. -/
theorem scalarCokernelRowFunctor_eq_comp :
    scalarCokernelRowFunctor F n = F ⋙ scalarCokernelFunctor (C := C) n := rfl

/-- Original natural transformations induce scalar-row transformations by native whiskering. -/
def scalarCokernelDiagramTransformation (η : F ⟶ G) :
    F ⋙ scalarCokernelFunctor (C := C) n ⟶ G ⋙ scalarCokernelFunctor (C := C) n :=
  whiskerRight η (scalarCokernelFunctor (C := C) n)

/-- Identity transformations act identically on every scalar row. -/
@[simp] theorem scalarCokernelDiagramTransformation_id :
    scalarCokernelDiagramTransformation n F F (𝟙 F) = 𝟙 _ := by
  apply NatTrans.ext
  funext j
  exact (scalarCokernelFunctor (C := C) n).map_id (F.obj j)

/-- Ordered original transformations retain their composition on the entire scalar row. -/
@[simp] theorem scalarCokernelDiagramTransformation_comp (η : F ⟶ G) (θ : G ⟶ H) :
    scalarCokernelDiagramTransformation n F H (η ≫ θ) =
      scalarCokernelDiagramTransformation n F G η ≫
        scalarCokernelDiagramTransformation n G H θ := by
  apply NatTrans.ext
  funext j
  exact (scalarCokernelFunctor (C := C) n).map_comp (η.app j) (θ.app j)

/-- The first row component is the original natural transformation component. -/
@[simp] theorem scalarCokernelDiagramTransformation_first (η : F ⟶ G) (j : J) :
    (scalarCokernelDiagramTransformation n F G η).app j |>.τ₁ = η.app j := rfl

/-- The middle row component is the original natural transformation component. -/
@[simp] theorem scalarCokernelDiagramTransformation_middle (η : F ⟶ G) (j : J) :
    (scalarCokernelDiagramTransformation n F G η).app j |>.τ₂ = η.app j := rfl

/-- The quotient component retains the original transformation's native projection square. -/
@[reassoc] theorem scalarCokernelDiagramTransformation_quotient (η : F ⟶ G) (j : J) :
    cokernel.π (n • 𝟙 (F.obj j)) ≫
        ((scalarCokernelDiagramTransformation n F G η).app j).τ₃ =
      η.app j ≫ cokernel.π (n • 𝟙 (G.obj j)) := by
  simp only [scalarCokernelDiagramTransformation, scalarCokernelFunctor,
    scalarCokernelRowFunctor, scalarCokernelDiagramMap, cokernel.map, cokernel.π_desc]

end CategoryTheory.ShortComplex
