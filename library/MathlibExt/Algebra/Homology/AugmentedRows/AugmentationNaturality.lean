/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.Morphisms
public import MathlibExt.Algebra.Homology.HomotopyCofiberReindex

/-!
# Naturality of the total augmentation

A compatible augmentation square gives a commuting square between the
unaugmented total complexes and the targets. The general total-augmentation
square applies after the row-zero compatibility calculation. The induced cofiber map is the map
of homotopy cofibers of arrows; its identity and composition laws are
those of that construction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {P Q T : ChainComplex (ChainComplex C ℤ) ℕ}
  {A B D : ChainComplex C ℤ}
  {ε : P.X 0 ⟶ A} {δ : Q.X 0 ⟶ B} {ζ : T.X 0 ⟶ D}
  {hε : P.d 1 0 ≫ ε = 0} {hδ : Q.d 1 0 ≫ δ = 0} {hζ : T.d 1 0 ≫ ζ = 0}
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [(originalBicomplex Q).HasTotal (ComplexShape.down ℤ)]
  [(originalBicomplex T).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal Q).X (n - 1)) (B.X n)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal T).X (n - 1)) (D.X n)]

/-- The unaugmented total map has the bicomplex-map value on each diagonal summand. -/
@[reassoc]
theorem originalTotalMap_ι (u : P ⟶ Q) (p q n : ℤ) (hpq : p + q = n) :
    (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p q n hpq ≫
        (originalTotalMap u).f n =
      ((originalBicomplexMap u).f p).f q ≫
        (originalBicomplex Q).ιTotal (ComplexShape.down ℤ) p q n hpq := by
  exact HomologicalComplex₂.ιTotal_map (K := originalBicomplex P) (L := originalBicomplex Q)
    (φ := originalBicomplexMap u) (c₁₂ := ComplexShape.down ℤ) p q n hpq

/-- Row-zero augmentation components respect the unaugmented augmentation square. -/
theorem rowZeroAugmentation_component_naturality
    (u : P ⟶ Q) (v : A ⟶ B) (w : u.f 0 ≫ δ = ε ≫ v) (p : ℤ) :
    ((originalBicomplexMap u).f p).f 0 ≫ (rowZeroAugmentation Q B δ).f p =
      (rowZeroAugmentation P A ε).f p ≫ v.f p := by
  let source := originalPointIso P p 0
  let target := originalPointIso Q p 0
  let component := ((originalBicomplexMap u).f p).f (0 : ℤ)
  have pointSquare : component ≫ target.hom = source.hom ≫ (u.f 0).f p :=
    originalPointIso_naturality u p 0
  have rowSquare : (u.f 0).f p ≫ δ.f p = ε.f p ≫ v.f p := by
    change (u.f 0 ≫ δ).f p = (ε ≫ v).f p
    exact congrArg (fun f : P.X 0 ⟶ B => f.f p) w
  change component ≫ (target.hom ≫ δ.f p) = (source.hom ≫ ε.f p) ≫ v.f p
  calc
    _ = (component ≫ target.hom) ≫ δ.f p :=
      (Category.assoc component target.hom (δ.f p)).symm
    _ = (source.hom ≫ (u.f 0).f p) ≫ δ.f p :=
      congrArg (fun f => f ≫ δ.f p) pointSquare
    _ = source.hom ≫ ((u.f 0).f p ≫ δ.f p) :=
      Category.assoc source.hom ((u.f 0).f p) (δ.f p)
    _ = source.hom ≫ (ε.f p ≫ v.f p) :=
      congrArg (fun f => source.hom ≫ f) rowSquare
    _ = _ := (Category.assoc source.hom (ε.f p) (v.f p)).symm

/-- The total augmentation is natural under a compatible augmentation square. -/
theorem totalAugmentation_naturality
    (u : P ⟶ Q) (v : A ⟶ B) (w : u.f 0 ≫ δ = ε ≫ v) :
    originalTotalMap u ≫ totalAugmentation Q B δ hδ =
      totalAugmentation P A ε hε ≫ v := by
  exact HomologicalComplex₂.totalAugmentationDownInt_naturality
    (K := originalBicomplex P) (A := A) (α := rowZeroAugmentation P A ε)
    (L := originalBicomplex Q) (B := B) (rowZeroAugmentation Q B δ)
    (by
      intro p
      exact congrArg (fun f : (originalBicomplex P).flip.X 1 ⟶ A => f.f p)
        (rowZeroAugmentation_boundary P A ε hε))
    (by
      intro p
      exact congrArg (fun f : (originalBicomplex Q).flip.X 1 ⟶ B => f.f p)
        (rowZeroAugmentation_boundary Q B δ hδ))
    (originalBicomplexMap u) v (by
      apply HomologicalComplex.hom_ext
      intro p
      change ((originalBicomplexMap u).f p).f 0 ≫ (rowZeroAugmentation Q B δ).f p =
        (rowZeroAugmentation P A ε).f p ≫ v.f p
      exact rowZeroAugmentation_component_naturality u v w p)

/-- The total map of an unaugmented row identity is the identity. -/
@[simp] theorem originalTotalMap_id : originalTotalMap (𝟙 P) = 𝟙 (originalTotal P) := by
  simp only [originalTotalMap, originalBicomplexMap, HomologicalComplex.extendMap_id]
  let shape := ComplexShape.down ℤ
  let flipRows := HomologicalComplex₂.flipFunctor C shape shape
  let extended := P.extend ComplexShape.embeddingDownNatToInt
  letI : (flipRows.obj extended).HasTotal shape :=
    (inferInstance : (originalBicomplex P).HasTotal (ComplexShape.down ℤ))
  have flippedIdentity : flipRows.map (𝟙 extended) = 𝟙 (originalBicomplex P) :=
    flipRows.map_id extended
  change HomologicalComplex₂.total.map (flipRows.map (𝟙 extended)) shape =
    𝟙 (originalTotal P)
  exact (congrArg (fun f => HomologicalComplex₂.total.map f shape) flippedIdentity).trans
    (HomologicalComplex₂.total.map_id (K := originalBicomplex P) (c₁₂ := shape))

/-- Maps of unaugmented totals compose in the row-map order. -/
theorem originalTotalMap_comp (u : P ⟶ Q) (u' : Q ⟶ T) :
    originalTotalMap (u ≫ u') = originalTotalMap u ≫ originalTotalMap u' := by
  let shape := ComplexShape.down ℤ
  let firstMap := originalBicomplexMap u
  let secondMap := originalBicomplexMap u'
  change HomologicalComplex₂.total.map (originalBicomplexMap (u ≫ u')) shape =
    HomologicalComplex₂.total.map firstMap shape ≫ HomologicalComplex₂.total.map secondMap shape
  have composed : originalBicomplexMap (u ≫ u') = firstMap ≫ secondMap :=
    originalBicomplexMap_comp u u'
  exact (congrArg (fun f => HomologicalComplex₂.total.map f shape) composed).trans
    (HomologicalComplex₂.total.map_comp (φ := firstMap) (ψ := secondMap) (c₁₂ := shape))

/-- The identity augmentation square gives the identity augmented total map. -/
@[simp]
theorem augmentedTotalMap_id :
    augmentedTotalMap (hε := hε) (hδ := hε) (𝟙 P) (𝟙 A)
        (by simp only [HomologicalComplex.id_f, Category.id_comp, Category.comp_id]) =
      𝟙 (augmentedTotal P A ε hε) := by
  simp only [augmentedTotalMap, augmentedBicomplexMap, rowsMap_id,
    HomologicalComplex.extendMap_id]
  let shape := ComplexShape.down ℤ
  let flipRows := HomologicalComplex₂.flipFunctor C shape shape
  let extended := (rows P A ε hε).extend ComplexShape.embeddingDownNatToInt
  letI : (flipRows.obj extended).HasTotal shape := augmentedHasTotal P A ε hε
  have flippedIdentity : flipRows.map (𝟙 extended) = 𝟙 (augmentedBicomplex P A ε hε) :=
    flipRows.map_id extended
  change HomologicalComplex₂.total.map (flipRows.map (𝟙 extended)) shape =
    𝟙 (augmentedTotal P A ε hε)
  exact (congrArg (fun f => HomologicalComplex₂.total.map f shape) flippedIdentity).trans
    (HomologicalComplex₂.total.map_id (K := augmentedBicomplex P A ε hε) (c₁₂ := shape))

/-- Augmented total maps compose in the augmentation-square order. -/
theorem augmentedTotalMap_comp (u : P ⟶ Q) (u' : Q ⟶ T)
    (v : A ⟶ B) (v' : B ⟶ D)
    (w : u.f 0 ≫ δ = ε ≫ v) (w' : u'.f 0 ≫ ζ = δ ≫ v') :
    augmentedTotalMap (hε := hε) (hδ := hζ) (u ≫ u') (v ≫ v')
        (augmentationSquare_comp u u' v v' w w') =
      augmentedTotalMap (hε := hε) (hδ := hδ) u v w ≫
        augmentedTotalMap (hε := hδ) (hδ := hζ) u' v' w' := by
  let shape := ComplexShape.down ℤ
  let firstMap := augmentedBicomplexMap (hε := hε) (hδ := hδ) u v w
  let secondMap := augmentedBicomplexMap (hε := hδ) (hδ := hζ) u' v' w'
  let compositeMap := augmentedBicomplexMap (hε := hε) (hδ := hζ) (u ≫ u') (v ≫ v')
    (augmentationSquare_comp u u' v v' w w')
  have composed : compositeMap = firstMap ≫ secondMap :=
    augmentedBicomplexMap_comp (hε := hε) (hδ := hδ) (hζ := hζ) u u' v v' w w'
  change HomologicalComplex₂.total.map compositeMap shape =
    HomologicalComplex₂.total.map firstMap shape ≫ HomologicalComplex₂.total.map secondMap shape
  exact (congrArg (fun f => HomologicalComplex₂.total.map f shape) composed).trans
    (HomologicalComplex₂.total.map_comp (φ := firstMap) (ψ := secondMap) (c₁₂ := shape))

/-- The integer-chain predecessor property, specialized from the cofiber reindexing API. -/
theorem downInt_predecessor (n : ℤ) : ∃ m, (ComplexShape.down ℤ).Rel m n :=
  HomologicalComplex.homotopyCofiber.chainToCochainDownHasPrev n

/-- The augmentation square is a morphism of arrows of chain complexes. -/
def augmentationArrowMap (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    Arrow.mk (totalAugmentation P A ε hε) ⟶ Arrow.mk (totalAugmentation Q B δ hδ) :=
  Arrow.homMk (originalTotalMap u) v
    (totalAugmentation_naturality (hε := hε) (hδ := hδ) u v w)

/-- The corresponding cofiber map is the map on homotopy cofibers of arrows. -/
def cofiberMap (u : P ⟶ Q) (v : A ⟶ B) (w : u.f 0 ≫ δ = ε ≫ v) :
    totalCofiber P A ε hε ⟶ totalCofiber Q B δ hδ :=
  HomologicalComplex.homotopyCofiber.mapArrowHom
    (totalAugmentation P A ε hε) (totalAugmentation Q B δ hδ)
    downInt_predecessor (augmentationArrowMap (hε := hε) (hδ := hδ) u v w)

/-- The identity augmentation square gives the identity arrow map. -/
@[simp] theorem augmentationArrowMap_id :
    augmentationArrowMap (hε := hε) (hδ := hε) (𝟙 P) (𝟙 A)
      (by simp only [HomologicalComplex.id_f, Category.id_comp, Category.comp_id]) =
      𝟙 (Arrow.mk (totalAugmentation P A ε hε)) := by
  apply Arrow.hom_ext
  · change originalTotalMap (𝟙 P) = 𝟙 (originalTotal P)
    exact originalTotalMap_id
  · change (𝟙 A : A ⟶ A) = 𝟙 A
    rfl

/-- The identity augmentation square gives the identity cofiber map. -/
@[simp] theorem cofiberMap_id :
    cofiberMap (hε := hε) (hδ := hε) (𝟙 P) (𝟙 A)
      (by simp only [HomologicalComplex.id_f, Category.id_comp, Category.comp_id]) =
      𝟙 (totalCofiber P A ε hε) := by
  rw [cofiberMap, augmentationArrowMap_id,
    HomologicalComplex.homotopyCofiber.mapArrowHom_id]

/-- Compatible augmentation-square composition gives composition of total-arrow maps. -/
theorem augmentationArrowMap_comp (u : P ⟶ Q) (u' : Q ⟶ T)
    (v : A ⟶ B) (v' : B ⟶ D)
    (w : u.f 0 ≫ δ = ε ≫ v) (w' : u'.f 0 ≫ ζ = δ ≫ v') :
    augmentationArrowMap (hε := hε) (hδ := hζ) (u ≫ u') (v ≫ v')
        (augmentationSquare_comp u u' v v' w w') =
      augmentationArrowMap (hε := hε) (hδ := hδ) u v w ≫
        augmentationArrowMap (hε := hδ) (hδ := hζ) u' v' w' := by
  apply Arrow.hom_ext
  · change originalTotalMap (u ≫ u') = originalTotalMap u ≫ originalTotalMap u'
    exact originalTotalMap_comp u u'
  · change v ≫ v' = v ≫ v'
    rfl

/-- The cofiber maps of compatible augmentation squares compose in the same order. -/
theorem cofiberMap_comp (u : P ⟶ Q) (u' : Q ⟶ T)
    (v : A ⟶ B) (v' : B ⟶ D)
    (w : u.f 0 ≫ δ = ε ≫ v) (w' : u'.f 0 ≫ ζ = δ ≫ v') :
    cofiberMap (hε := hε) (hδ := hζ) (u ≫ u') (v ≫ v')
        (augmentationSquare_comp u u' v v' w w') =
      cofiberMap (hε := hε) (hδ := hδ) u v w ≫
        cofiberMap (hε := hδ) (hδ := hζ) u' v' w' := by
  rw [cofiberMap, augmentationArrowMap_comp,
    HomologicalComplex.homotopyCofiber.mapArrowHom_comp]
  rfl

end HomologicalComplex₂.NatRowAugmentation
