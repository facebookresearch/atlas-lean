/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarDivisibilityMaps
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Coefficient diagrams with varying scalar support

An original coefficient diagram and scalar divisibility along its arrows give
actual torsion and coinvariant diagrams. Torsion uses increasing divisibility;
coinvariants use decreasing divisibility. These directions are explicit rather
than hidden in a purported preservation or convergence condition. Original
coefficient transformations act through the native scalar kernel and cokernel maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v w w'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type w} [Category.{w'} J]

/-- Increasing scalar divisibility gives the actual torsion coefficient diagram. -/
def scalarTorsionDiagram (F : J ⥤ C) (n : J → ℤ)
    (h : ∀ {i j : J}, (i ⟶ j) → n i ∣ n j) : J ⥤ C where
  obj i := kernel (n i • 𝟙 (F.obj i))
  map {i j} u := scalarTorsionInclusion (F.obj i) (h u) ≫
    scalarTorsionMap (n j) (F.map u)
  map_id i := by
    apply (cancel_mono (kernel.ι (n i • 𝟙 (F.obj i)))).1
    simp [Category.assoc]
  map_comp u v := by
    apply (cancel_mono (kernel.ι (_ • 𝟙 (F.obj _)))).1
    simp [Category.assoc, F.map_comp]

/-- Decreasing scalar divisibility gives the actual coinvariant coefficient diagram. -/
def scalarCoinvariantDiagram (F : J ⥤ C) (n : J → ℤ)
    (h : ∀ {i j : J}, (i ⟶ j) → n j ∣ n i) : J ⥤ C where
  obj i := cokernel (n i • 𝟙 (F.obj i))
  map {i j} u := scalarCoinvariantReduction (F.obj i) (h u) ≫
    scalarCoinvariantMap (n j) (F.map u)
  map_id i := by
    apply (cancel_epi (cokernel.π (n i • 𝟙 (F.obj i)))).1
    simp [Category.assoc]
  map_comp u v := by
    apply (cancel_epi (cokernel.π (_ • 𝟙 (F.obj _)))).1
    simp [Category.assoc, F.map_comp]

/-- The varying torsion diagram map retains the original coefficient map. -/
@[reassoc (attr := simp)] theorem scalarTorsionDiagram_map_ι
    (F : J ⥤ C) (n : J → ℤ) (h : ∀ {i j : J}, (i ⟶ j) → n i ∣ n j)
    {i j : J} (u : i ⟶ j) :
    (scalarTorsionDiagram F n h).map u ≫ kernel.ι (n j • 𝟙 (F.obj j)) =
      kernel.ι (n i • 𝟙 (F.obj i)) ≫ F.map u := by
  simp [scalarTorsionDiagram, Category.assoc]

/-- The varying quotient diagram map retains the original coefficient map. -/
@[reassoc (attr := simp)] theorem scalarCoinvariantDiagram_π_map
    (F : J ⥤ C) (n : J → ℤ) (h : ∀ {i j : J}, (i ⟶ j) → n j ∣ n i)
    {i j : J} (u : i ⟶ j) :
    cokernel.π (n i • 𝟙 (F.obj i)) ≫ (scalarCoinvariantDiagram F n h).map u =
      F.map u ≫ cokernel.π (n j • 𝟙 (F.obj j)) := by
  simp [scalarCoinvariantDiagram, Category.assoc]

/-- An original natural coefficient transformation restricts to varying scalar torsion. -/
def scalarTorsionDiagramMap {F G : J ⥤ C} (n : J → ℤ)
    (h : ∀ {i j : J}, (i ⟶ j) → n i ∣ n j) (η : F ⟶ G) :
    scalarTorsionDiagram F n h ⟶ scalarTorsionDiagram G n h where
  app i := scalarTorsionMap (n i) (η.app i)
  naturality u := by
    apply (cancel_mono (kernel.ι (_ • 𝟙 (G.obj _)))).1
    simp [Category.assoc, η.naturality]

/-- An original natural coefficient transformation descends to varying coinvariants. -/
def scalarCoinvariantDiagramMap {F G : J ⥤ C} (n : J → ℤ)
    (h : ∀ {i j : J}, (i ⟶ j) → n j ∣ n i) (η : F ⟶ G) :
    scalarCoinvariantDiagram F n h ⟶ scalarCoinvariantDiagram G n h where
  app i := scalarCoinvariantMap (n i) (η.app i)
  naturality u := by
    apply (cancel_epi (cokernel.π (_ • 𝟙 (F.obj _)))).1
    simp [Category.assoc, η.naturality]

/-- Identity coefficient transformations restrict identically at all scalar supports. -/
@[simp] theorem scalarTorsionDiagramMap_id (F : J ⥤ C) (n : J → ℤ)
    (h : ∀ {i j : J}, (i ⟶ j) → n i ∣ n j) :
    scalarTorsionDiagramMap n h (𝟙 F) = 𝟙 _ := by
  apply NatTrans.ext
  funext i
  exact scalarTorsionMap_id (n i) (F.obj i)

/-- Identity coefficient transformations descend identically at all scalar supports. -/
@[simp] theorem scalarCoinvariantDiagramMap_id (F : J ⥤ C) (n : J → ℤ)
    (h : ∀ {i j : J}, (i ⟶ j) → n j ∣ n i) :
    scalarCoinvariantDiagramMap n h (𝟙 F) = 𝟙 _ := by
  apply NatTrans.ext
  funext i
  exact scalarCoinvariantMap_id (n i) (F.obj i)

/-- Composition of original coefficient transformations retains its order on torsion. -/
@[simp] theorem scalarTorsionDiagramMap_comp {F G H : J ⥤ C}
    (n : J → ℤ) (h : ∀ {i j : J}, (i ⟶ j) → n i ∣ n j)
    (η : F ⟶ G) (θ : G ⟶ H) :
    scalarTorsionDiagramMap n h (η ≫ θ) =
      scalarTorsionDiagramMap n h η ≫ scalarTorsionDiagramMap n h θ := by
  apply NatTrans.ext
  funext i
  exact scalarTorsionMap_comp (n i) (η.app i) (θ.app i)

/-- Composition of original coefficient transformations retains its order on quotients. -/
@[simp] theorem scalarCoinvariantDiagramMap_comp {F G H : J ⥤ C}
    (n : J → ℤ) (h : ∀ {i j : J}, (i ⟶ j) → n j ∣ n i)
    (η : F ⟶ G) (θ : G ⟶ H) :
    scalarCoinvariantDiagramMap n h (η ≫ θ) =
      scalarCoinvariantDiagramMap n h η ≫ scalarCoinvariantDiagramMap n h θ := by
  apply NatTrans.ext
  funext i
  exact scalarCoinvariantMap_comp (n i) (η.app i) (θ.app i)

/-- Original integer coefficient sums restrict pointwise to torsion diagrams. -/
@[simp] theorem scalarTorsionDiagramMap_add {F G : J ⥤ C}
    (n : J → ℤ) (h : ∀ {i j : J}, (i ⟶ j) → n i ∣ n j) (η θ : F ⟶ G) :
    scalarTorsionDiagramMap n h (η + θ) =
      scalarTorsionDiagramMap n h η + scalarTorsionDiagramMap n h θ := by
  apply NatTrans.ext
  funext i
  exact scalarTorsionMap_add (n i) (η.app i) (θ.app i)

/-- Original integer coefficient sums descend pointwise to quotient diagrams. -/
@[simp] theorem scalarCoinvariantDiagramMap_add {F G : J ⥤ C}
    (n : J → ℤ) (h : ∀ {i j : J}, (i ⟶ j) → n j ∣ n i) (η θ : F ⟶ G) :
    scalarCoinvariantDiagramMap n h (η + θ) =
      scalarCoinvariantDiagramMap n h η + scalarCoinvariantDiagramMap n h θ := by
  apply NatTrans.ext
  funext i
  exact scalarCoinvariantMap_add (n i) (η.app i) (θ.app i)

end CategoryTheory.ShortComplex
