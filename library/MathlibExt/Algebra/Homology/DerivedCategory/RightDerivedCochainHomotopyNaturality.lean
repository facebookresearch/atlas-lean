/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedCochainHomotopyComparison
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# Coefficients and the cochain/homotopy derived comparison

A natural transformation of additive functors respects the native
termwise factorization through the homotopy category. Consequently, the
actual derived map on homotopy models respects their transported cochain
units. The universal property of the original cochain models then gives
the coefficient square for their canonical comparisons.

Both coefficient maps use native `rightDerivedNatTrans` and the original
units of the same models. On a Grothendieck abelian source, this applies
to the canonical cochain and homotopy total right-derived functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uD vD wC wD wG

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Additive coefficient maps commute with the original cochain-to-homotopy factors. -/
theorem cochainSourceFactor_naturality (α : F ⟶ G) :
    whiskerRight (α.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q ≫
        G.mapHomotopyDerivedCategoryFactors.hom =
      F.mapHomotopyDerivedCategoryFactors.hom ≫
        whiskerLeft (HomotopyCategory.quotient C (.up ℤ))
          (whiskerRight (α.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh) := by
  apply NatTrans.ext
  funext K
  have hα : (α.mapHomotopyCategory (.up ℤ)).app
        ((HomotopyCategory.quotient C (.up ℤ)).obj K) =
      (HomotopyCategory.quotient D (.up ℤ)).map
        ((α.mapHomologicalComplex (.up ℤ)).app K) := by
    simp only [NatTrans.mapHomotopyCategory, Quotient.natTransLift_app, whiskerRight_app]
  have hF : (F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K = 𝟙 _ := by
    simp only [Functor.mapHomotopyCategoryFactors, Quotient.lift.isLift_inv]
  have hG : (G.mapHomotopyCategoryFactors (.up ℤ)).inv.app K = 𝟙 _ := by
    simp only [Functor.mapHomotopyCategoryFactors, Quotient.lift.isLift_inv]
  have hm :
      (HomotopyCategory.quotient D (.up ℤ)).map
          ((α.mapHomologicalComplex (.up ℤ)).app K) ≫
          (G.mapHomotopyCategoryFactors (.up ℤ)).inv.app K =
        (F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K ≫
          (α.mapHomotopyCategory (.up ℤ)).app
            ((HomotopyCategory.quotient C (.up ℤ)).obj K) := by
    rw [hF, hG, hα]
    simp only [Category.id_comp, Category.comp_id]
  have hQ := (DerivedCategory.quotientCompQhIso D).inv.naturality
    ((α.mapHomologicalComplex (.up ℤ)).app K)
  simp only [Functor.mapHomotopyDerivedCategoryFactors, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id]
  calc
    DerivedCategory.Q.map ((α.mapHomologicalComplex (.up ℤ)).app K) ≫
        ((DerivedCategory.quotientCompQhIso D).inv.app
          ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫
          DerivedCategory.Qh.map ((G.mapHomotopyCategoryFactors (.up ℤ)).inv.app K)) =
        (DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
            ((α.mapHomologicalComplex (.up ℤ)).app K)) ≫
          DerivedCategory.Qh.map ((G.mapHomotopyCategoryFactors (.up ℤ)).inv.app K) := by
            rw [← Category.assoc, hQ, Functor.comp_map, Category.assoc]
    _ = (DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
          DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K ≫
            (α.mapHomotopyCategory (.up ℤ)).app
              ((HomotopyCategory.quotient C (.up ℤ)).obj K)) := by
            rw [← Functor.map_comp, hm]
    _ = ((DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
          DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K)) ≫
          DerivedCategory.Qh.map ((α.mapHomotopyCategory (.up ℤ)).app
            ((HomotopyCategory.quotient C (.up ℤ)).obj K)) := by
            rw [Functor.map_comp, Category.assoc]

/-- The actual homotopy derived map preserves both transported original cochain units. -/
theorem cochainUnitOfHomotopy_coefficient (α : F ⟶ G)
    (R₁ R₂ : DerivedCategory C ⥤ DerivedCategory D)
    (β₁ : F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R₁)
    (β₂ : G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R₂)
    [R₁.IsRightDerivedFunctor β₁ (HomotopyCategory.quasiIso C (.up ℤ))]
    [R₂.IsRightDerivedFunctor β₂ (HomotopyCategory.quasiIso C (.up ℤ))] :
    whiskerRight (α.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q ≫
        G.cochainUnitOfHomotopy R₂ β₂ =
      F.cochainUnitOfHomotopy R₁ β₁ ≫ whiskerLeft DerivedCategory.Q
        (rightDerivedNatTrans R₁ R₂ β₁ β₂ (HomotopyCategory.quasiIso C (.up ℤ))
          (whiskerRight (α.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh)) := by
  let ξ := rightDerivedNatTrans R₁ R₂ β₁ β₂ (HomotopyCategory.quasiIso C (.up ℤ))
    (whiskerRight (α.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh)
  apply NatTrans.ext
  funext K
  let pF := F.mapHomotopyDerivedCategoryFactors.hom.app K
  let pG := G.mapHomotopyDerivedCategoryFactors.hom.app K
  let bF := β₁.app ((HomotopyCategory.quotient C (.up ℤ)).obj K)
  let bG := β₂.app ((HomotopyCategory.quotient C (.up ℤ)).obj K)
  let e := (DerivedCategory.quotientCompQhIso C).hom.app K
  let t := (whiskerRight (α.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh).app
    ((HomotopyCategory.quotient C (.up ℤ)).obj K)
  have hc : DerivedCategory.Q.map ((α.mapHomologicalComplex (.up ℤ)).app K) ≫ pG =
      pF ≫ t := by
    simpa only [pF, pG, t, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] using
      congr_app (α.cochainSourceFactor_naturality) K
  have hξ : bF ≫ ξ.app (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient C (.up ℤ)).obj K)) = t ≫ bG :=
    rightDerivedNatTrans_app R₁ R₂ β₁ β₂ (HomotopyCategory.quasiIso C (.up ℤ))
      (whiskerRight (α.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh)
      ((HomotopyCategory.quotient C (.up ℤ)).obj K)
  have he := ξ.naturality e
  simp only [Functor.cochainUnitOfHomotopy, NatTrans.comp_app, whiskerLeft_app,
    whiskerRight_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
  change DerivedCategory.Q.map ((α.mapHomologicalComplex (.up ℤ)).app K) ≫
      (pG ≫ bG ≫ R₂.map e) = (pF ≫ bF ≫ R₁.map e) ≫ ξ.app (DerivedCategory.Q.obj K)
  calc
    DerivedCategory.Q.map ((α.mapHomologicalComplex (.up ℤ)).app K) ≫
        (pG ≫ bG ≫ R₂.map e) = (pF ≫ t) ≫ bG ≫ R₂.map e := by
          rw [← Category.assoc, hc]
    _ = pF ≫ (t ≫ bG) ≫ R₂.map e := by simp only [Category.assoc]
    _ = pF ≫ (bF ≫ ξ.app (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient C (.up ℤ)).obj K))) ≫ R₂.map e := by rw [← hξ]
    _ = pF ≫ bF ≫ (ξ.app (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient C (.up ℤ)).obj K)) ≫ R₂.map e) := by
          simp only [Category.assoc]
    _ = (pF ≫ bF ≫ R₁.map e) ≫ ξ.app (DerivedCategory.Q.obj K) := by
          rw [← he]
          simp only [Category.assoc]

/-- Cochain universal properties give the coefficient square for the same model comparisons. -/
theorem rightDerivedModelComparison_naturality (α : F ⟶ G)
    (R₁ R₂ : DerivedCategory C ⥤ DerivedCategory D)
    (ε₁ : F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ R₁)
    (ε₂ : G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ R₂)
    [R₁.IsRightDerivedFunctor ε₁ (HomologicalComplex.quasiIso C (.up ℤ))]
    [R₂.IsRightDerivedFunctor ε₂ (HomologicalComplex.quasiIso C (.up ℤ))]
    (T₁ T₂ : DerivedCategory C ⥤ DerivedCategory D)
    (β₁ : F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ T₁)
    (β₂ : G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ T₂)
    [T₁.IsRightDerivedFunctor β₁ (HomotopyCategory.quasiIso C (.up ℤ))]
    [T₂.IsRightDerivedFunctor β₂ (HomotopyCategory.quasiIso C (.up ℤ))] :
    rightDerivedNatTrans R₁ R₂ ε₁ ε₂ (HomologicalComplex.quasiIso C (.up ℤ))
        (whiskerRight (α.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q) ≫
        (G.rightDerivedCochainHomotopyIso R₂ ε₂ T₂ β₂).hom =
      (F.rightDerivedCochainHomotopyIso R₁ ε₁ T₁ β₁).hom ≫
        rightDerivedNatTrans T₁ T₂ β₁ β₂ (HomotopyCategory.quasiIso C (.up ℤ))
          (whiskerRight (α.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh) := by
  let c := rightDerivedNatTrans R₁ R₂ ε₁ ε₂ (HomologicalComplex.quasiIso C (.up ℤ))
    (whiskerRight (α.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q)
  let h := rightDerivedNatTrans T₁ T₂ β₁ β₂ (HomotopyCategory.quasiIso C (.up ℤ))
    (whiskerRight (α.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh)
  let eF := F.rightDerivedCochainHomotopyIso R₁ ε₁ T₁ β₁
  let eG := G.rightDerivedCochainHomotopyIso R₂ ε₂ T₂ β₂
  change c ≫ eG.hom = eF.hom ≫ h
  have hc : ε₁ ≫ whiskerLeft DerivedCategory.Q c =
      whiskerRight (α.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q ≫ ε₂ :=
    rightDerivedNatTrans_fac R₁ R₂ ε₁ ε₂ (HomologicalComplex.quasiIso C (.up ℤ))
      (whiskerRight (α.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q)
  have hF : ε₁ ≫ whiskerLeft DerivedCategory.Q eF.hom = F.cochainUnitOfHomotopy T₁ β₁ :=
    F.rightDerivedCochainHomotopyIso_unit R₁ ε₁ T₁ β₁
  have hG : ε₂ ≫ whiskerLeft DerivedCategory.Q eG.hom = G.cochainUnitOfHomotopy T₂ β₂ :=
    G.rightDerivedCochainHomotopyIso_unit R₂ ε₂ T₂ β₂
  apply rightDerived_ext R₁ ε₁ (HomologicalComplex.quasiIso C (.up ℤ)) T₂
  calc
    ε₁ ≫ whiskerLeft DerivedCategory.Q (c ≫ eG.hom) =
        whiskerRight (α.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q ≫
          ε₂ ≫ whiskerLeft DerivedCategory.Q eG.hom := by
            rw [whiskerLeft_comp, ← Category.assoc, hc, Category.assoc]
    _ = whiskerRight (α.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q ≫
          G.cochainUnitOfHomotopy T₂ β₂ := by rw [hG]
    _ = F.cochainUnitOfHomotopy T₁ β₁ ≫ whiskerLeft DerivedCategory.Q h :=
      α.cochainUnitOfHomotopy_coefficient T₁ T₂ β₁ β₂
    _ = ε₁ ≫ whiskerLeft DerivedCategory.Q (eF.hom ≫ h) := by
      rw [whiskerLeft_comp, ← Category.assoc, hF]

section Grothendieck

variable [IsGrothendieckAbelian.{wG} C]

/-- The native coefficient map on the canonical original cochain models. -/
def rightDerivedFunctorCochain (α : F ⟶ G) :
    F.rightDerivedFunctorCochain ⟶ G.rightDerivedFunctorCochain :=
  rightDerivedNatTrans F.rightDerivedFunctorCochain G.rightDerivedFunctorCochain
    F.rightDerivedFunctorCochainUnit G.rightDerivedFunctorCochainUnit
    (HomologicalComplex.quasiIso C (.up ℤ))
    (whiskerRight (α.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q)

/-- The native coefficient map on the same canonical homotopy models. -/
def rightDerivedFunctorHomotopy (α : F ⟶ G) :
    (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
        DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)) ⟶
      (G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
        DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)) :=
  rightDerivedNatTrans
    ((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
    ((G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
    ((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
    ((G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
    (HomotopyCategory.quasiIso C (.up ℤ))
    (whiskerRight (α.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh)

/-- The cochain coefficient map retains both original cochain universal units. -/
theorem rightDerivedFunctorCochain_fac (α : F ⟶ G) :
    F.rightDerivedFunctorCochainUnit ≫ whiskerLeft DerivedCategory.Q
        α.rightDerivedFunctorCochain =
      whiskerRight (α.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q ≫
        G.rightDerivedFunctorCochainUnit :=
  rightDerivedNatTrans_fac F.rightDerivedFunctorCochain G.rightDerivedFunctorCochain
    F.rightDerivedFunctorCochainUnit G.rightDerivedFunctorCochainUnit
    (HomologicalComplex.quasiIso C (.up ℤ))
    (whiskerRight (α.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q)

/-- The homotopy coefficient map retains both original homotopy universal units. -/
theorem rightDerivedFunctorHomotopy_fac (α : F ⟶ G) :
    (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)) ≫
        whiskerLeft DerivedCategory.Qh α.rightDerivedFunctorHomotopy =
      whiskerRight (α.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh ≫
        (G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
          DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)) :=
  rightDerivedNatTrans_fac
    ((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
    ((G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
    ((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
    ((G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
    (HomotopyCategory.quasiIso C (.up ℤ))
    (whiskerRight (α.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh)

/-- The canonical comparison is natural in every actual additive coefficient map. -/
theorem rightDerivedFunctorCochainHomotopyIso_coefficient (α : F ⟶ G) :
    α.rightDerivedFunctorCochain ≫ G.rightDerivedFunctorCochainHomotopyIso.hom =
      F.rightDerivedFunctorCochainHomotopyIso.hom ≫ α.rightDerivedFunctorHomotopy :=
  α.rightDerivedModelComparison_naturality
    F.rightDerivedFunctorCochain G.rightDerivedFunctorCochain
    F.rightDerivedFunctorCochainUnit G.rightDerivedFunctorCochainUnit
    ((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
    ((G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
    ((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
    ((G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))

end Grothendieck

end CategoryTheory.NatTrans
