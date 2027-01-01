/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Normalization and homology of augmented presentations

In an abelian category E, an augmented simplicial object has a map X → const(A). Dold–Kan
normalization maps it to N(X) → N(const(A)); degree-n homology then maps both sides of this
augmentation. A coaugmented cosimplicial object const(A) → X similarly gives a map of
alternating-coface cochain complexes and of their degree-n cohomology. The cosimplicial side
needs only a preadditive category E (with homology, for cohomology); the abelian case is a
special case.

Families use the native Functor.isoWhiskerRight API to transport these four functors along
natural isomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace CategoryTheory.SimplicialObject.Augmented

variable {E : Type*} [Category* E] [Abelian E]

/-- Dold–Kan normalization of an augmented simplicial object.

For an abelian category E, apply normalization to the simplicial object and its augmentation
X → const(A), obtaining
N(X) → N(const(A)). -/
def normalizedAugmentationFunctor : Augmented E ⥤
    Comma (𝟭 (ChainComplex E ℕ))
      (SimplicialObject.const E ⋙ CategoryTheory.Abelian.DoldKan.N (A := E)) :=
  Comma.map (F₁ := CategoryTheory.Abelian.DoldKan.N (A := E)) (F₂ := 𝟭 E)
    (F := CategoryTheory.Abelian.DoldKan.N (A := E)) (Iso.refl _).hom (Iso.refl _).hom

/-- The source complex of a normalized augmentation.

The left object of the normalized augmentation is the Dold–Kan normalized complex of X.left. -/
theorem normalizedAugmentationFunctor_obj_left (X : Augmented E) :
    (normalizedAugmentationFunctor.obj X).left =
      CategoryTheory.Abelian.DoldKan.N.obj X.left := rfl

/-- The map of a normalized augmentation.

The normalized augmentation morphism is N applied to the simplicial augmentation X.hom. -/
theorem normalizedAugmentationFunctor_obj_hom (X : Augmented E) :
    (normalizedAugmentationFunctor.obj X).hom =
      CategoryTheory.Abelian.DoldKan.N.map X.hom := by
  simp [normalizedAugmentationFunctor]

/-- Degreewise homology of a normalized augmentation.

For an abelian category E, apply degree-n homology to both sides of N(X) → N(const(A)),
retaining the resulting morphism
in the augmented comma-category presentation. -/
def homologyAugmentationFunctor (n : ℕ) : Augmented E ⥤
    Comma (𝟭 E) (SimplicialObject.const E ⋙ CategoryTheory.Abelian.DoldKan.N (A := E) ⋙
      HomologicalComplex.homologyFunctor E (ComplexShape.down ℕ) n) :=
  let H := CategoryTheory.Abelian.DoldKan.N (A := E) ⋙
    HomologicalComplex.homologyFunctor E (ComplexShape.down ℕ) n
  Comma.map (F₁ := H) (F₂ := 𝟭 E) (F := H) (Iso.refl _).hom (Iso.refl _).hom

end CategoryTheory.SimplicialObject.Augmented

namespace CategoryTheory.CosimplicialObject.Augmented

variable {E : Type*} [Category* E] [Preadditive E]

/-- The alternating-coface complex of a coaugmented presentation.

For a preadditive category E, apply the alternating-coface complex functor to const(A) → X,
obtaining a map from the
constant-object cochain complex to that of X. The abelian case is a special case. -/
def cochainCoaugmentationFunctor : Augmented E ⥤
    Comma (CosimplicialObject.const E ⋙ AlgebraicTopology.alternatingCofaceMapComplex E)
      (𝟭 (CochainComplex E ℕ)) :=
  Comma.map (F₁ := 𝟭 E) (F₂ := AlgebraicTopology.alternatingCofaceMapComplex E)
    (F := AlgebraicTopology.alternatingCofaceMapComplex E) (Iso.refl _).hom (Iso.refl _).hom

/-- Degreewise cohomology of a coaugmented presentation.

For a preadditive category E with homology, apply degree-n cohomology to both sides of the
alternating-coface complex map determined by
the coaugmentation. The abelian case is a special case. -/
def cohomologyCoaugmentationFunctor [CategoryWithHomology E] (n : ℕ) : Augmented E ⥤
    Comma (CosimplicialObject.const E ⋙ AlgebraicTopology.alternatingCofaceMapComplex E ⋙
      HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n) (𝟭 E) :=
  let H := AlgebraicTopology.alternatingCofaceMapComplex E ⋙
    HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n
  Comma.map (F₁ := 𝟭 E) (F₂ := H) (F := H) (Iso.refl _).hom (Iso.refl _).hom

end CategoryTheory.CosimplicialObject.Augmented
