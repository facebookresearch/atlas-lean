/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.CycleCoefficientComposition
public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerFunctorialCoefficientClass

/-!
# Composite coefficient functors on row-layer classes

The original cycle coefficient comparison composes with the actual row-layer
class map. A natural isomorphism from a composite coefficient functor to a
third functor is transported by the native complex comparison. The formula
uses the existing cycle composition and actual row-homology transport.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe uC uD uE vC vD vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  (H : C ⥤ E) [H.Additive]
  (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
  [(rowLayerBicomplex (mapBicomplex G (mapBicomplex F Q)) k).HasTotal
    (ComplexShape.down ℤ)]
  [(rowLayerBicomplex (mapBicomplex H Q) k).HasTotal (ComplexShape.down ℤ)]

/-- A composite-functor isomorphism preserves the actual coefficient class map. -/
theorem rowLayerCoefficientClassMap_comp_iso (e : F ⋙ G ≅ H) (p : ℤ) :
    e.hom.app ((Q.X k).cycles p) ≫ rowLayerCoefficientClassMap H Q k p =
      G.map (cycleCoefficientComparison F (Q.X k) p) ≫
        rowLayerCoefficientClassMap G (mapBicomplex F Q) k p ≫
          rowLayerHomologyTransport
            (Q := mapBicomplex G (mapBicomplex F Q))
            (R := mapBicomplex H Q) (k := k)
            ((Functor.mapHomologicalComplexCompIso e (ComplexShape.down ℤ)).app
              (Q.X k)).hom p := by
  let K := Q.X k
  let QGF := mapBicomplex G (mapBicomplex F Q)
  let QH := mapBicomplex H Q
  let f := ((Functor.mapHomologicalComplexCompIso e (ComplexShape.down ℤ)).app K).hom
  let CGF := rowLayerCycleMap QGF k p ≫
    ((rowLayerBicomplex QGF k).total (ComplexShape.down ℤ)).homologyπ (p + k)
  let CH := rowLayerCycleMap QH k p ≫
    ((rowLayerBicomplex QH k).total (ComplexShape.down ℤ)).homologyπ (p + k)
  have hc : e.hom.app (K.cycles p) ≫ cycleCoefficientComparison H K p =
      G.map (cycleCoefficientComparison F K p) ≫
        cycleCoefficientComparison G ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K) p ≫
          HomologicalComplex.cyclesMap f p :=
    HomologicalComplex.cycleCoefficientComparison_comp_iso
      (F := F) (G := G) (H := H) (K := K) (i := p) e
  have hs : CGF ≫ rowLayerHomologyTransport (Q := QGF) (R := QH) (k := k) f p =
      HomologicalComplex.cyclesMap f p ≫ CH :=
    rowLayerCycleClass_naturality (Q := QGF) (R := QH) (k := k) f p
  dsimp only [rowLayerCoefficientClassMap]
  change e.hom.app (K.cycles p) ≫ (cycleCoefficientComparison H K p ≫ CH) =
    G.map (cycleCoefficientComparison F K p) ≫
      ((cycleCoefficientComparison G
        ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K) p ≫ CGF) ≫
          rowLayerHomologyTransport (Q := QGF) (R := QH) (k := k) f p)
  calc
    _ = (e.hom.app (K.cycles p) ≫ cycleCoefficientComparison H K p) ≫ CH := by
      simp only [Category.assoc]
    _ = (G.map (cycleCoefficientComparison F K p) ≫
        cycleCoefficientComparison G ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K) p ≫
          HomologicalComplex.cyclesMap f p) ≫ CH := by rw [hc]
    _ = G.map (cycleCoefficientComparison F K p) ≫
        cycleCoefficientComparison G ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K) p ≫
          (HomologicalComplex.cyclesMap f p ≫ CH) := by simp only [Category.assoc]
    _ = G.map (cycleCoefficientComparison F K p) ≫
        cycleCoefficientComparison G ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K) p ≫
          (CGF ≫ rowLayerHomologyTransport (Q := QGF) (R := QH) (k := k) f p) := by
      rw [← hs]
    _ = _ := by simp only [Category.assoc]

end ChainComplex
