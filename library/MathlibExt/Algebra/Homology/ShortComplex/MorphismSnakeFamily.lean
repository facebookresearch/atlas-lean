/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeNaturality

/-!
# Arbitrary diagrams of exact row morphisms and their defects

A diagram of row morphisms has a functorial native Snake input whenever its
source and target rows are exact and its source projections and target
inclusions satisfy the intrinsic endpoint conditions. Composing with the native
Snake sequence functor gives an exact six-term sequence at every object. The
indexing category is arbitrary and has independent object and morphism universes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v uJ vJ

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type uJ} [Category.{vJ} J]
variable (F : J ⥤ Arrow (ShortComplex C))
variable (hS : ∀ j, (F.obj j).left.Exact) (hT : ∀ j, (F.obj j).right.Exact)
variable (hE : ∀ j, Epi ((F.obj j).left.g)) (hM : ∀ j, Mono ((F.obj j).right.f))

/-- The canonical Snake input at one object of an arbitrary row-morphism diagram. -/
def morphismSnakeFamilyInput (j : J) : SnakeInput C := by
  letI := hE j
  letI := hM j
  exact morphismSnakeInput ((F.obj j).hom) (hS j) (hT j)

/-- An arrow in the indexing category induces the native Snake map of its row square. -/
def morphismSnakeFamilyMap {j k : J} (a : j ⟶ k) :
    morphismSnakeFamilyInput F hS hT hE hM j ⟶
      morphismSnakeFamilyInput F hS hT hE hM k := by
  letI := hE j
  letI := hM j
  letI := hE k
  letI := hM k
  exact morphismSnakeMap ((F.obj j).hom) ((F.obj k).hom)
    (hS j) (hT j) (hS k) (hT k) ((F.map a).left) ((F.map a).right) ((F.map a).w.symm)

/-- The family construction respects the identity arrow. -/
@[simp] theorem morphismSnakeFamilyMap_id (j : J) :
    morphismSnakeFamilyMap F hS hT hE hM (𝟙 j) =
      𝟙 (morphismSnakeFamilyInput F hS hT hE hM j) := by
  apply SnakeInput.Hom.ext
  · simp only [morphismSnakeFamilyMap, morphismSnakeMap, Functor.map_id,
      Arrow.id_left, Arrow.id_right, SnakeInput.id_f₀, kernel.map_id]
  · simp only [morphismSnakeFamilyMap, morphismSnakeMap, Functor.map_id,
      Arrow.id_left, SnakeInput.id_f₁]
  · simp only [morphismSnakeFamilyMap, morphismSnakeMap, Functor.map_id,
      Arrow.id_right, SnakeInput.id_f₂]
  · simp only [morphismSnakeFamilyMap, morphismSnakeMap, Functor.map_id,
      Arrow.id_left, Arrow.id_right, SnakeInput.id_f₃, cokernel.map_id]

/-- The family construction respects the ordered composition of indexing arrows. -/
@[simp] theorem morphismSnakeFamilyMap_comp {j k l : J} (a : j ⟶ k) (b : k ⟶ l) :
    morphismSnakeFamilyMap F hS hT hE hM (a ≫ b) =
      morphismSnakeFamilyMap F hS hT hE hM a ≫
        morphismSnakeFamilyMap F hS hT hE hM b := by
  apply SnakeInput.Hom.ext
  · apply (cancel_mono (kernel.ι ((F.obj l).hom))).1
    simp only [morphismSnakeFamilyMap, morphismSnakeMap, SnakeInput.comp_f₀,
      Functor.map_comp, Arrow.comp_left, Arrow.comp_right, Category.assoc,
      kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
  · simp only [morphismSnakeFamilyMap, morphismSnakeMap, SnakeInput.comp_f₁,
      Functor.map_comp, Arrow.comp_left]
  · simp only [morphismSnakeFamilyMap, morphismSnakeMap, SnakeInput.comp_f₂,
      Functor.map_comp, Arrow.comp_right]
  · apply (cancel_epi (cokernel.π ((F.obj j).hom))).1
    simp only [morphismSnakeFamilyMap, morphismSnakeMap, SnakeInput.comp_f₃,
      Functor.map_comp, Arrow.comp_left, Arrow.comp_right, Category.assoc,
      cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]

/-- Arbitrary exact row-morphism diagrams give a functor to native Snake diagrams. -/
def morphismSnakeFamilyFunctor : J ⥤ SnakeInput C where
  obj := morphismSnakeFamilyInput F hS hT hE hM
  map := morphismSnakeFamilyMap F hS hT hE hM
  map_id := morphismSnakeFamilyMap_id F hS hT hE hM
  map_comp := morphismSnakeFamilyMap_comp F hS hT hE hM

/-- The resulting six-term defect-sequence diagram uses the native Snake sequence functor. -/
def morphismSnakeFamilySequenceFunctor : J ⥤ ComposableArrows C 5 :=
  morphismSnakeFamilyFunctor F hS hT hE hM ⋙ SnakeInput.composableArrowsFunctor

/-- Every six-term defect sequence in the arbitrary diagram is exact. -/
theorem morphismSnakeFamilySequenceFunctor_exact (j : J) :
    ((morphismSnakeFamilySequenceFunctor F hS hT hE hM).obj j).Exact :=
  (morphismSnakeFamilyInput F hS hT hE hM j).snake_lemma

/-- The first kernel row is a functorial diagram of short complexes. -/
def morphismSnakeFamilyKernelFunctor : J ⥤ ShortComplex C :=
  morphismSnakeFamilyFunctor F hS hT hE hM ⋙ SnakeInput.functorL₀

/-- The last cokernel row is a functorial diagram of short complexes. -/
def morphismSnakeFamilyCokernelFunctor : J ⥤ ShortComplex C :=
  morphismSnakeFamilyFunctor F hS hT hE hM ⋙ SnakeInput.functorL₃

/-- The connecting maps form a natural transformation between the actual defect diagrams. -/
def morphismSnakeFamilyδ :
    morphismSnakeFamilyKernelFunctor F hS hT hE hM ⋙ π₃ ⟶
      morphismSnakeFamilyCokernelFunctor F hS hT hE hM ⋙ π₁ where
  app j := (morphismSnakeFamilyInput F hS hT hE hM j).δ
  naturality j k a :=
    (SnakeInput.naturality_δ (morphismSnakeFamilyMap F hS hT hE hM a)).symm

end CategoryTheory.ShortComplex
