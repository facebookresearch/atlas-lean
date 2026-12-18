/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.CochainReaderTargetTransport
public import MathlibExt.CategoryTheory.Abelian.RightDerived.PostcompositionCoefficientNaturality

/-!
# Source coefficients and exact target transport of cochain readers

A specified reader square may vary the cochain complex, the source object,
and the additive coefficient functor simultaneously. The canonical target
comparisons transport that square through any additive functor preserving
homology. The cochain degree and the ordinary derived degree are independent.

An arbitrary target coefficient transformation can then be composed with the
source coefficient transformation. The resulting square uses the same
cochain and derived maps on both sides of the existing coefficient interchange.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE uI

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type uI} (c : ComplexShape I) (i : I)
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  (U : D ⥤ E) [U.Additive] [U.PreservesHomology]
  (α : F ⟶ G) (K L : HomologicalComplex C c) (n : ℕ) (X Y : C)
  (r : ((F.mapHomologicalComplex c).obj K).homology i ⟶ (F.rightDerived n).obj X)
  (s : ((G.mapHomologicalComplex c).obj L).homology i ⟶ (G.rightDerived n).obj Y)

/-- Transport a supplied reader square with cochain, object and source-coefficient maps. -/
@[reassoc]
theorem cochainDerivedReaderTargetTransport_coefficient_square
    (f : K ⟶ L) (g : X ⟶ Y)
    (h : HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex c).map f ≫
          (NatTrans.mapHomologicalComplex α c).app L) i ≫ s =
      r ≫ ((F.rightDerived n).map g ≫ (NatTrans.rightDerived α n).app Y)) :
    HomologicalComplex.homologyMap
        (((F ⋙ U).mapHomologicalComplex c).map f ≫
          (NatTrans.mapHomologicalComplex (whiskerRight α U) c).app L) i ≫
        cochainDerivedReaderTargetTransport c i G U L n Y s =
      cochainDerivedReaderTargetTransport c i F U K n X r ≫
        (((F ⋙ U).rightDerived n).map g ≫
          (NatTrans.rightDerived (whiskerRight α U) n).app Y) := by
  let δ := (F.mapHomologicalComplex c).map f ≫
    (NatTrans.mapHomologicalComplex α c).app L
  let d := (F.rightDerived n).map g ≫ (NatTrans.rightDerived α n).app Y
  let dU := ((F ⋙ U).rightDerived n).map g ≫
    (NatTrans.rightDerived (whiskerRight α U) n).app Y
  let bF := (HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
    ((F.mapHomologicalComplex c).obj K)
  let bG := (HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
    ((G.mapHomologicalComplex c).obj L)
  let cF := (F.rightDerivedCompIso U n).app X
  let cG := (G.rightDerivedCompIso U n).app Y
  have hδ : ((F ⋙ U).mapHomologicalComplex c).map f ≫
      (NatTrans.mapHomologicalComplex (whiskerRight α U) c).app L =
      (U.mapHomologicalComplex c).map δ := by
    ext j
    change U.map (F.map (f.f j)) ≫ U.map (α.app (L.X j)) =
      U.map (F.map (f.f j) ≫ α.app (L.X j))
    exact (U.map_comp _ _).symm
  have hb : HomologicalComplex.homologyMap ((U.mapHomologicalComplex c).map δ) i ≫
      bG.hom = bF.hom ≫ U.map (HomologicalComplex.homologyMap δ i) :=
    (HomologicalComplex.mapHomologyFunctorIso (c := c) i U).hom.naturality δ
  have hr : U.map (HomologicalComplex.homologyMap δ i) ≫ U.map s =
      U.map r ≫ U.map d := by
    simpa only [← U.map_comp] using U.congr_map h
  have hd : dU ≫ cG.hom = cF.hom ≫ U.map d := by
    have h₁ := (F.rightDerivedCompIso U n).hom.naturality g
    have h₂ := rightDerivedCompIso_hom_naturality_coefficient_app F G α U n Y
    simpa only [← U.map_comp] using ((CommSq.mk h₁).horiz_comp (CommSq.mk h₂)).w
  have hi : U.map d ≫ cG.inv = cF.inv ≫ dU := by
    apply (cancel_epi cF.hom).mp
    calc
      cF.hom ≫ (U.map d ≫ cG.inv) = (cF.hom ≫ U.map d) ≫ cG.inv :=
        (Category.assoc _ _ _).symm
      _ = (dU ≫ cG.hom) ≫ cG.inv := by rw [← hd]
      _ = dU := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = cF.hom ≫ (cF.inv ≫ dU) := by
        simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [hδ]
  change HomologicalComplex.homologyMap ((U.mapHomologicalComplex c).map δ) i ≫
      (bG.hom ≫ U.map s ≫ cG.inv) = (bF.hom ≫ U.map r ≫ cF.inv) ≫ dU
  exact (CommSq.mk hb).vert_comp ((CommSq.mk hr).vert_comp (CommSq.mk hi)) |>.w

/-- A source coefficient square transports at the same cochain model and source object. -/
@[reassoc]
theorem cochainDerivedReaderTargetTransport_source_naturality
    (s : ((G.mapHomologicalComplex c).obj K).homology i ⟶ (G.rightDerived n).obj X)
    (h : HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex α c).app K) i ≫
        s = r ≫ (NatTrans.rightDerived α n).app X) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (whiskerRight α U) c).app K) i ≫
        cochainDerivedReaderTargetTransport c i G U K n X s =
      cochainDerivedReaderTargetTransport c i F U K n X r ≫
        (NatTrans.rightDerived (whiskerRight α U) n).app X := by
  simpa only [Functor.map_id, Category.id_comp] using
    cochainDerivedReaderTargetTransport_coefficient_square c i F G U α K K n X X r s
      (𝟙 K) (𝟙 X) (by simpa only [Functor.map_id, Category.id_comp] using h)

/-- Mixed source and target coefficients retain a supplied original reader square. -/
@[reassoc]
theorem cochainDerivedReaderTargetTransport_mixed_naturality
    (V : D ⥤ E) [V.Additive] [V.PreservesHomology] (τ : U ⟶ V)
    (s : ((G.mapHomologicalComplex c).obj K).homology i ⟶ (G.rightDerived n).obj X)
    (h : HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α c).app K) i ≫ s =
      r ≫ (NatTrans.rightDerived α n).app X) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (whiskerRight α U ≫ whiskerLeft G τ) c).app K) i ≫
        cochainDerivedReaderTargetTransport c i G V K n X s =
      cochainDerivedReaderTargetTransport c i F U K n X r ≫
        (NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft G τ) n).app X := by
  have hF := cochainDerivedReaderTargetTransport_source_naturality c i F G U α K n X r s h
  have hG := cochainDerivedReaderTargetTransport_target_naturality c i G U K n X s V τ
  have ht : (NatTrans.mapHomologicalComplex (whiskerLeft G τ) c).app K =
      (NatTrans.mapHomologicalComplex τ c).app ((G.mapHomologicalComplex c).obj K) := by
    ext j
    rfl
  simpa only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app,
    HomologicalComplex.homologyMap_comp, ht, NatTrans.rightDerived_comp] using
      ((CommSq.mk hF).horiz_comp (CommSq.mk hG)).w

end CategoryTheory.Functor
