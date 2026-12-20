/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.Morphisms

/-!
# Naturality of the total augmentation

A compatible augmentation square gives a commuting square between the
unaugmented total complexes and the targets. The proof uses the row-zero
total-map characteristics. The induced cofiber map is the map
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
  exact HomologicalComplex₂.ιTotal_map (φ := originalBicomplexMap u)
    (c₁₂ := ComplexShape.down ℤ) p q n hpq

/-- Row-zero augmentation components respect the unaugmented augmentation square. -/
theorem rowZeroAugmentation_component_naturality
    (u : P ⟶ Q) (v : A ⟶ B) (w : u.f 0 ≫ δ = ε ≫ v) (p : ℤ) :
    ((originalBicomplexMap u).f p).f 0 ≫ (rowZeroAugmentation Q B δ).f p =
      (rowZeroAugmentation P A ε).f p ≫ v.f p := by
  change ((originalBicomplexMap u).f p).f 0 ≫
      ((originalPointIso Q p 0).hom ≫ δ.f p) =
    ((originalPointIso P p 0).hom ≫ ε.f p) ≫ v.f p
  rw [← Category.assoc, originalPointIso_naturality]
  have h := congrArg (fun f : P.X 0 ⟶ B => f.f p) w
  simpa only [Category.assoc, HomologicalComplex.comp_f] using
    congrArg (fun f => (originalPointIso P p 0).hom ≫ f) h

/-- The total augmentation is natural under a compatible augmentation square. -/
theorem totalAugmentation_naturality
    (u : P ⟶ Q) (v : A ⟶ B) (w : u.f 0 ≫ δ = ε ≫ v) :
    originalTotalMap u ≫ totalAugmentation Q B δ hδ =
      totalAugmentation P A ε hε ≫ v := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext (K := originalBicomplex P)
    (c₁₂ := ComplexShape.down ℤ)
  intro p q hpq
  change p + q = n at hpq
  subst n
  by_cases hq : q = 0
  · subst q
    simp only [add_zero, HomologicalComplex.comp_f, Category.assoc,
      originalTotalMap_ι_assoc, original_zero_totalAugmentation,
      original_zero_totalAugmentation_assoc]
    simpa only [Category.assoc] using rowZeroAugmentation_component_naturality u v w p
  · simp only [HomologicalComplex.comp_f, Category.assoc, originalTotalMap_ι_assoc,
      original_nonzero_totalAugmentation P A ε hε p q hq,
      original_nonzero_totalAugmentation Q B δ hδ p q hq,
      original_nonzero_totalAugmentation_assoc P A ε hε p q hq, comp_zero, zero_comp]

/-- The total map of an unaugmented row identity is the identity. -/
@[simp] theorem originalTotalMap_id : originalTotalMap (𝟙 P) = 𝟙 (originalTotal P) := by
  simp only [originalTotalMap, originalBicomplexMap, HomologicalComplex.extendMap_id,
    Functor.map_id, HomologicalComplex₂.total.map_id]

/-- Maps of unaugmented totals compose in the row-map order. -/
theorem originalTotalMap_comp (u : P ⟶ Q) (u' : Q ⟶ T) :
    originalTotalMap (u ≫ u') = originalTotalMap u ≫ originalTotalMap u' := by
  simp only [originalTotalMap, originalBicomplexMap, HomologicalComplex.extendMap_comp,
    Functor.map_comp, HomologicalComplex₂.total.map_comp]

/-- The identity augmentation square gives the identity augmented total map. -/
@[simp]
theorem augmentedTotalMap_id :
    augmentedTotalMap (hε := hε) (hδ := hε) (𝟙 P) (𝟙 A)
        (by simp only [HomologicalComplex.id_f, Category.id_comp, Category.comp_id]) =
      𝟙 (augmentedTotal P A ε hε) := by
  simp only [augmentedTotalMap, augmentedBicomplexMap, rowsMap_id,
    HomologicalComplex.extendMap_id, Functor.map_id, HomologicalComplex₂.total.map_id]

/-- Augmented total maps compose in the augmentation-square order. -/
theorem augmentedTotalMap_comp (u : P ⟶ Q) (u' : Q ⟶ T)
    (v : A ⟶ B) (v' : B ⟶ D)
    (w : u.f 0 ≫ δ = ε ≫ v) (w' : u'.f 0 ≫ ζ = δ ≫ v') :
    augmentedTotalMap (hε := hε) (hδ := hζ) (u ≫ u') (v ≫ v')
        (augmentationSquare_comp u u' v v' w w') =
      augmentedTotalMap (hε := hε) (hδ := hδ) u v w ≫
        augmentedTotalMap (hε := hδ) (hδ := hζ) u' v' w' := by
  simp only [augmentedTotalMap, augmentedBicomplexMap_comp,
    HomologicalComplex₂.total.map_comp]

/-- Each integer degree has its preceding degree in the down complex shape. -/
theorem downInt_predecessor (n : ℤ) : ∃ m, (ComplexShape.down ℤ).Rel m n :=
  ⟨n + 1, by change n + 1 = n + 1; rfl⟩

/-- The augmentation square is a morphism of arrows of chain complexes. -/
def augmentationArrowMap (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    Arrow.mk (totalAugmentation P A ε hε) ⟶ Arrow.mk (totalAugmentation Q B δ hδ) :=
  Arrow.homMk (originalTotalMap u) v (totalAugmentation_naturality u v w)

/-- The corresponding cofiber map is the map on homotopy cofibers of arrows. -/
def cofiberMap (u : P ⟶ Q) (v : A ⟶ B) (w : u.f 0 ≫ δ = ε ≫ v) :
    totalCofiber P A ε hε ⟶ totalCofiber Q B δ hδ :=
  HomologicalComplex.homotopyCofiber.mapArrowHom
    (totalAugmentation P A ε hε) (totalAugmentation Q B δ hδ)
    downInt_predecessor (augmentationArrowMap u v w)

/-- The identity augmentation square gives the identity arrow map. -/
@[simp] theorem augmentationArrowMap_id :
    augmentationArrowMap (hε := hε) (hδ := hε) (𝟙 P) (𝟙 A)
      (by simp only [HomologicalComplex.id_f, Category.id_comp, Category.comp_id]) =
      𝟙 (Arrow.mk (totalAugmentation P A ε hε)) := by
  apply Arrow.hom_ext <;> simp only [augmentationArrowMap, Arrow.homMk_left,
    Arrow.homMk_right, originalTotalMap_id, Arrow.id_left, Arrow.id_right]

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
  apply Arrow.hom_ext <;> simp only [augmentationArrowMap, Arrow.homMk_left,
    Arrow.homMk_right, Arrow.comp_left, Arrow.comp_right, originalTotalMap_comp]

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
