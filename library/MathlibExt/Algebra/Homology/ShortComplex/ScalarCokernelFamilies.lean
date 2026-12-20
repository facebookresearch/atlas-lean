/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarCokernelActions
public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeFamily

/-!
# Scalar cokernel rows from arbitrary object diagrams

An arbitrary diagram of objects supplies the row maps of the native cokernel
sequences of n·id. The cokernel rows and their self-actions are therefore
functorial without a supplied comparison or boundary. Where the scalar maps are
monic, these rows are short exact and their ordinary-row Snake boundaries form
an actual natural transformation on the original indexing category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v uJ vJ

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type uJ} [Category.{vJ} J] (F : J ⥤ C) (n : ℤ)

/-- Scalar maps commute with every original diagram arrow. -/
theorem scalarDiagram_square {j k : J} (a : j ⟶ k) :
    (n • 𝟙 (F.obj j)) ≫ F.map a = F.map a ≫ (n • 𝟙 (F.obj k)) := by
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

/-- The original diagram arrow induces a map of its native scalar cokernel rows. -/
def scalarCokernelDiagramMap {j k : J} (a : j ⟶ k) :
    cokernelSequence (n • 𝟙 (F.obj j)) ⟶ cokernelSequence (n • 𝟙 (F.obj k)) where
  τ₁ := F.map a
  τ₂ := F.map a
  τ₃ := cokernel.map (n • 𝟙 (F.obj j)) (n • 𝟙 (F.obj k))
    (F.map a) (F.map a) (scalarDiagram_square F n a)
  comm₁₂ := (scalarDiagram_square F n a).symm
  comm₂₃ := by simp only [cokernel.map, cokernel.π_desc]

/-- The actual quotient component has the original diagram projection characteristic. -/
@[reassoc] theorem scalarCokernelDiagramMap_π {j k : J} (a : j ⟶ k) :
    cokernel.π (n • 𝟙 (F.obj j)) ≫ (scalarCokernelDiagramMap F n a).τ₃ =
      F.map a ≫ cokernel.π (n • 𝟙 (F.obj k)) := by
  simp only [scalarCokernelDiagramMap, cokernel.map, cokernel.π_desc]

/-- Native scalar cokernel rows form a functor on every original indexing category. -/
def scalarCokernelRowFunctor : J ⥤ ShortComplex C where
  obj j := cokernelSequence (n • 𝟙 (F.obj j))
  map a := scalarCokernelDiagramMap F n a
  map_id j := by
    apply ShortComplex.Hom.ext
    · simp only [scalarCokernelDiagramMap, Functor.map_id, ShortComplex.id_τ₁]
    · simp only [scalarCokernelDiagramMap, Functor.map_id, ShortComplex.id_τ₂]
    · simp only [scalarCokernelDiagramMap, Functor.map_id,
        ShortComplex.id_τ₃, cokernel.map_id]
  map_comp {j k l} a b := by
    apply ShortComplex.Hom.ext
    · simp only [scalarCokernelDiagramMap, Functor.map_comp, ShortComplex.comp_τ₁]
    · simp only [scalarCokernelDiagramMap, Functor.map_comp, ShortComplex.comp_τ₂]
    · apply (cancel_epi (cokernel.π (n • 𝟙 (F.obj j)))).1
      simp only [scalarCokernelDiagramMap, Functor.map_comp, ShortComplex.comp_τ₃,
        Category.assoc, cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]

/-- The right endpoint of the scalar row is the functorial native cokernel diagram. -/
def scalarCokernelQuotientFunctor : J ⥤ C := scalarCokernelRowFunctor F n ⋙ π₃

/-- Scalar-row self-actions commute with every original diagram map. -/
theorem scalarCokernelSelfAction_square {j k : J} (a : j ⟶ k) :
    cokernelSelfSnakeMorphism (n • 𝟙 (F.obj j)) ≫ scalarCokernelDiagramMap F n a =
      scalarCokernelDiagramMap F n a ≫ cokernelSelfSnakeMorphism (n • 𝟙 (F.obj k)) := by
  apply ShortComplex.Hom.ext
  · exact scalarDiagram_square F n a
  · exact scalarDiagram_square F n a
  · simp only [ShortComplex.comp_τ₃, cokernelSelfSnakeMorphism,
      Limits.zero_comp, Limits.comp_zero]

/-- The original scalar-row self-actions form an ordinary arrow-valued diagram. -/
def scalarCokernelSelfArrowFunctor : J ⥤ Arrow (ShortComplex C) where
  obj j := Arrow.mk (cokernelSelfSnakeMorphism (n • 𝟙 (F.obj j)))
  map a := Arrow.homMk (scalarCokernelDiagramMap F n a)
    (scalarCokernelDiagramMap F n a) ((scalarCokernelSelfAction_square F n a).symm)
  map_id j := by
    apply Arrow.hom_ext
    · exact (scalarCokernelRowFunctor F n).map_id j
    · exact (scalarCokernelRowFunctor F n).map_id j
  map_comp {j k l} a b := by
    apply Arrow.hom_ext
    · exact (scalarCokernelRowFunctor F n).map_comp a b
    · exact (scalarCokernelRowFunctor F n).map_comp a b

/-- Every scalar cokernel row is exact, even without monicity of the scalar map. -/
theorem scalarCokernelRowFunctor_exact (j : J) :
    ((scalarCokernelRowFunctor F n).obj j).Exact :=
  cokernelSequence_exact (n • 𝟙 (F.obj j))

variable [∀ j : J, Mono (n • 𝟙 (F.obj j))]

/-- Pointwise monicity of the original scalar gives short exact rows. -/
theorem scalarCokernelRowFunctor_shortExact (j : J) :
    ((scalarCokernelRowFunctor F n).obj j).ShortExact :=
  cokernelEndomorphismRow_shortExact (n • 𝟙 (F.obj j))

/-- The actual positive boundary commutes with the original diagram quotient maps. -/
@[reassoc] theorem scalarCokernelBoundary_diagram {j k : J} (a : j ⟶ k) :
    cokernelSelfSnakeBoundary (n • 𝟙 (F.obj j)) ≫
        (scalarCokernelDiagramMap F n a).τ₃ =
      kernel.map ((cokernelSelfSnakeMorphism (n • 𝟙 (F.obj j))).τ₃)
        ((cokernelSelfSnakeMorphism (n • 𝟙 (F.obj k))).τ₃)
        ((scalarCokernelDiagramMap F n a).τ₃) ((scalarCokernelDiagramMap F n a).τ₃)
        (by simp) ≫ cokernelSelfSnakeBoundary (n • 𝟙 (F.obj k)) :=
  cokernelSelfSnakeBoundary_naturality (n • 𝟙 (F.obj j)) (n • 𝟙 (F.obj k))
    (F.map a) (scalarDiagram_square F n a)

end CategoryTheory.ShortComplex
