/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerCoefficientComposition

/-!
# Associativity of row-layer coefficient class maps

The native comparison from two successive coefficient complexes gives the two-functor
class law. For three functors the same law identifies the iterated class map with the
class map for the composite, using the actual functor associator. The intermediate and
final row-layer homology maps are the existing transports of these native comparisons.

\(\Phi_{(FG)J}\,a_{F,G,J}^{-1}
  = T_{F,GJ,a^{-1}}T_{G,J}\Phi_J\,J(\chi_G)J G(\chi_F)\).

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {E : Type u₃} [Category.{v₃} E] [Abelian E]
variable {B : Type u₄} [Category.{v₄} B] [Abelian B]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable (J : E ⥤ B) [J.Additive]
variable (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
variable [(rowLayerBicomplex (mapBicomplex G (mapBicomplex F Q)) k).HasTotal
  (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (mapBicomplex (F ⋙ G) Q) k).HasTotal
  (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (mapBicomplex J (mapBicomplex G (mapBicomplex F Q))) k).HasTotal
  (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (mapBicomplex (G ⋙ J) (mapBicomplex F Q)) k).HasTotal
  (ComplexShape.down ℤ)]
variable [(rowLayerBicomplex (mapBicomplex ((F ⋙ G) ⋙ J) Q) k).HasTotal
  (ComplexShape.down ℤ)]

/-- Two successive coefficient class maps give the composite class map through the native
coefficient-complex comparison.

\(\Phi_{FG}=T_{F,G}\Phi_G G(\chi_F)\).

Source: derived here. -/
theorem rowLayerCoefficientClassMap_comp (p : ℤ) :
    rowLayerCoefficientClassMap (F ⋙ G) Q k p =
      G.map (cycleCoefficientComparison F (Q.X k) p) ≫
        rowLayerCoefficientClassMap G (mapBicomplex F Q) k p ≫
          rowLayerHomologyTransport
            (Q := mapBicomplex G (mapBicomplex F Q))
            (R := mapBicomplex (F ⋙ G) Q) (k := k)
            (coefficientComplexCompositionIso F G (Q.X k)).hom p := by
  have h := rowLayerCoefficientClassMap_comp_iso
    (F := F) (G := G) (H := F ⋙ G) (Q := Q) (k := k) (Iso.refl (F ⋙ G)) p
  simpa only [Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    coefficientComplexCompositionIso] using h

/-- The three-functor class map agrees with successive coefficient actions through the
actual functor associator and the two native cochain-complex comparisons.

\(\Phi_{(FG)J}\,a^{-1}_{F,G,J}
  =T_{F,GJ,a^{-1}}T_{G,J}\Phi_J J(\chi_G)JG(\chi_F)\).

Source: derived here. -/
theorem rowLayerCoefficientClassMap_assoc (p : ℤ) :
    (Functor.associator F G J).inv.app ((Q.X k).cycles p) ≫
      rowLayerCoefficientClassMap ((F ⋙ G) ⋙ J) Q k p =
    J.map (G.map (cycleCoefficientComparison F (Q.X k) p)) ≫
      J.map (cycleCoefficientComparison G
        ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (Q.X k)) p) ≫
      rowLayerCoefficientClassMap J (mapBicomplex G (mapBicomplex F Q)) k p ≫
      rowLayerHomologyTransport
        (Q := mapBicomplex J (mapBicomplex G (mapBicomplex F Q)))
        (R := mapBicomplex (G ⋙ J) (mapBicomplex F Q)) (k := k)
        (coefficientComplexCompositionIso G J
          ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (Q.X k))).hom p ≫
      rowLayerHomologyTransport
        (Q := mapBicomplex (G ⋙ J) (mapBicomplex F Q))
        (R := mapBicomplex ((F ⋙ G) ⋙ J) Q) (k := k)
        ((Functor.mapHomologicalComplexCompIso
          (Functor.associator F G J).symm (ComplexShape.down ℤ)).app (Q.X k)).hom p := by
  have houter := rowLayerCoefficientClassMap_comp_iso
    (F := F) (G := G ⋙ J) (H := (F ⋙ G) ⋙ J) (Q := Q) (k := k)
    (Functor.associator F G J).symm p
  rw [rowLayerCoefficientClassMap_comp G J (mapBicomplex F Q) k p] at houter
  simpa only [Iso.symm_hom, Functor.comp_map, Category.assoc] using houter

end ChainComplex
