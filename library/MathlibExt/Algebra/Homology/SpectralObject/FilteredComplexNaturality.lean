/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Naturality of spectral objects from monomorphic complex diagrams

A natural transformation between diagrams in a category with zero morphisms and cokernels
induces canonical maps on all interval quotients. For monomorphic cochain diagrams, these
quotient maps commute with the connecting homology morphisms and therefore give a morphism
of the constructed spectral objects. The construction preserves identities and
composition; category, morphism and index universes are independent. No connecting-map
compatibility is an input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v uI vI

namespace CategoryTheory.Abelian.SpectralObject

section Cokernels

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]
  {ι : Type uI} [Category.{vI} ι]
  {F G H : ι ⥤ C}

/-- A natural transformation of diagrams induces the canonical map of each interval quotient. -/
def intervalQuotientNatTrans (η : F ⟶ G) : intervalQuotientFunctor F ⟶
    intervalQuotientFunctor G where
  app S := cokernel.map (F.map S.hom) (G.map S.hom)
    (η.app (S.obj' 0)) (η.app (S.obj' 1)) (η.naturality S.hom)
  naturality S T φ := by
    apply (cancel_epi (cokernel.π (F.map S.hom))).1
    simp only [intervalQuotientFunctor, Category.assoc, cokernel.map,
      cokernel.π_desc_assoc, cokernel.π_desc]
    have h := η.naturality (ComposableArrows.app' φ 1)
    simpa only [Category.assoc] using congrArg
      (fun f : F.obj (S.obj' 1) ⟶ G.obj (T.obj' 1) =>
        f ≫ cokernel.π (G.map T.hom)) h

/-- The interval quotient map retains the actual upper-endpoint map after its projection. -/
@[reassoc (attr := simp)]
theorem intervalQuotientNatTrans_π (η : F ⟶ G) (S : ComposableArrows ι 1) :
    cokernel.π (F.map S.hom) ≫ (intervalQuotientNatTrans η).app S =
      η.app (S.obj' 1) ≫ cokernel.π (G.map S.hom) :=
  cokernel.π_desc _ _ _

/-- Interval quotient transport preserves identity transformations. -/
@[simp]
theorem intervalQuotientNatTrans_id (F : ι ⥤ C) :
    intervalQuotientNatTrans (𝟙 F) = 𝟙 (intervalQuotientFunctor F) := by
  ext S
  apply (cancel_epi (cokernel.π (F.map S.hom))).1
  change cokernel.π (F.map S.hom) ≫
      cokernel.map (F.map S.hom) (F.map S.hom)
        (𝟙 (F.obj (S.obj' 0))) (𝟙 (F.obj (S.obj' 1)))
        ((Category.comp_id (F.map S.hom)).trans (Category.id_comp (F.map S.hom)).symm) =
    cokernel.π (F.map S.hom) ≫ 𝟙 (cokernel (F.map S.hom))
  simp only [cokernel.map, cokernel.π_desc, Category.id_comp, Category.comp_id]

/-- Interval quotient transport preserves composition of actual diagram transformations. -/
@[simp]
theorem intervalQuotientNatTrans_comp (η : F ⟶ G) (θ : G ⟶ H) :
    intervalQuotientNatTrans (η ≫ θ) = intervalQuotientNatTrans η ≫ intervalQuotientNatTrans θ := by
  ext S
  apply (cancel_epi (cokernel.π (F.map S.hom))).1
  change cokernel.π (F.map S.hom) ≫
      cokernel.map (F.map S.hom) (H.map S.hom)
        ((η ≫ θ).app (S.obj' 0)) ((η ≫ θ).app (S.obj' 1)) ((η ≫ θ).naturality S.hom) =
    cokernel.π (F.map S.hom) ≫
      (cokernel.map (F.map S.hom) (G.map S.hom)
          (η.app (S.obj' 0)) (η.app (S.obj' 1)) (η.naturality S.hom) ≫
        cokernel.map (G.map S.hom) (H.map S.hom)
          (θ.app (S.obj' 0)) (θ.app (S.obj' 1)) (θ.naturality S.hom))
  simp only [cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc,
    NatTrans.comp_app, Category.assoc]

/-- A diagram transformation induces the corresponding morphism of interval quotient sequences. -/
def intervalQuotientSequenceNatMap (η : F ⟶ G) (S : ComposableArrows ι 2) :
    intervalQuotientSequence F S ⟶ intervalQuotientSequence G S where
  τ₁ := (intervalQuotientNatTrans η).app ((functorArrows ι 0 1 2).obj S)
  τ₂ := (intervalQuotientNatTrans η).app ((functorArrows ι 0 2 2).obj S)
  τ₃ := (intervalQuotientNatTrans η).app ((functorArrows ι 1 2 2).obj S)
  comm₁₂ := by
    rw [← intervalQuotientSequence_f, ← intervalQuotientSequence_f]
    exact ((intervalQuotientNatTrans η).naturality
      ((mapFunctorArrows ι 0 1 0 2 2).app S)).symm
  comm₂₃ := by
    rw [← intervalQuotientSequence_g, ← intervalQuotientSequence_g]
    exact ((intervalQuotientNatTrans η).naturality
      ((mapFunctorArrows ι 0 2 1 2 2).app S)).symm

end Cokernels

section Cochain

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type uI} [Category.{vI} ι]

variable {F G H : ι ⥤ CochainComplex C ℤ}

/-- Actual maps of monomorphic cochain diagrams induce spectral-object maps. Boundary
compatibility is derived from the naturality of their quotient short exact sequences. -/
def ofMonicComplexDiagramMap
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : ι} (f : i ⟶ j), Mono (G.map f)) (η : F ⟶ G) :
    ofMonicComplexDiagram F hF ⟶ ofMonicComplexDiagram G hG where
  hom n := Functor.whiskerRight (intervalQuotientNatTrans η)
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
  comm n₀ n₁ hn _ _ _ f g := by
    let S := mk₂ f g
    have h := HomologicalComplex.HomologySequence.δ_naturality
      (intervalQuotientSequenceNatMap η S)
      (intervalQuotientSequence_shortExact F hF S)
      (intervalQuotientSequence_shortExact G hG S) n₀ n₁ hn
    exact h

/-- The interval cohomology component of the constructed map is the homology map of its
canonical quotient-chain map. -/
@[simp]
theorem ofMonicComplexDiagramMap_hom_app
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : ι} (f : i ⟶ j), Mono (G.map f)) (η : F ⟶ G)
    (n : ℤ) (S : ComposableArrows ι 1) :
    ((ofMonicComplexDiagramMap hF hG η).hom n).app S =
      HomologicalComplex.homologyMap ((intervalQuotientNatTrans η).app S) n := rfl

/-- The constructed spectral-object map preserves identities. -/
@[simp]
theorem ofMonicComplexDiagramMap_id (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f)) :
    ofMonicComplexDiagramMap hF hF (𝟙 F) = 𝟙 (ofMonicComplexDiagram F hF) := by
  apply CategoryTheory.Abelian.SpectralObject.Hom.ext
  funext n
  ext S
  change (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map
      ((intervalQuotientNatTrans (𝟙 F)).app S) =
    𝟙 ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).obj
      ((intervalQuotientFunctor F).obj S))
  rw [intervalQuotientNatTrans_id, NatTrans.id_app]
  exact (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map_id _

/-- The constructed spectral-object maps preserve composition. -/
@[simp]
theorem ofMonicComplexDiagramMap_comp
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : ι} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : ι} (f : i ⟶ j), Mono (H.map f)) (η : F ⟶ G) (θ : G ⟶ H) :
    ofMonicComplexDiagramMap hF hH (η ≫ θ) =
      ofMonicComplexDiagramMap hF hG η ≫ ofMonicComplexDiagramMap hG hH θ := by
  apply CategoryTheory.Abelian.SpectralObject.Hom.ext
  funext n
  ext S
  change (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map
      ((intervalQuotientNatTrans (η ≫ θ)).app S) =
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map
      ((intervalQuotientNatTrans η).app S) ≫
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map
      ((intervalQuotientNatTrans θ).app S)
  rw [intervalQuotientNatTrans_comp, NatTrans.comp_app]
  exact (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map_comp _ _

end Cochain

end CategoryTheory.Abelian.SpectralObject
