/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The original heterogeneous coefficient map on a singleton

For an additive source functor `U` and an original coefficient transformation
`τ : F ⟶ U ⋙ G`, the actual mapped-singleton chain isomorphisms identify the
induced homotopy map with the original component `τ.app X`. The assertion
precedes any derived unit or homology reader and uses the native singleton
and composition comparisons. No exactness assumption is needed here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uA vA uB vB wA

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (U : C ⥤ D) [U.Additive] (F : C ⥤ A) [F.Additive]
variable (G : D ⥤ A) [G.Additive] (τ : F ⟶ U ⋙ G)

/-- Original coefficient maps commute with the actual termwise singleton
chain isomorphisms and their homotopy quotients. -/
theorem mapHomotopyCategory_single_coefficient_square (n : ℤ) (X : C) :
    let sU : (U.mapHomotopyCategory (.up ℤ)).obj
        ((HomotopyCategory.singleFunctor C n).obj X) ≅
          (HomotopyCategory.singleFunctor D n).obj (U.obj X) :=
      (U.mapHomotopyCategoryFactors (.up ℤ)).app ((CochainComplex.singleFunctor C n).obj X) ≪≫
        (HomotopyCategory.quotient D (.up ℤ)).mapIso
          ((singleMapHomologicalComplex U (.up ℤ) n).app X)
    let sF : (F.mapHomotopyCategory (.up ℤ)).obj
        ((HomotopyCategory.singleFunctor C n).obj X) ≅
          (HomotopyCategory.singleFunctor A n).obj (F.obj X) :=
      (F.mapHomotopyCategoryFactors (.up ℤ)).app ((CochainComplex.singleFunctor C n).obj X) ≪≫
        (HomotopyCategory.quotient A (.up ℤ)).mapIso
          ((singleMapHomologicalComplex F (.up ℤ) n).app X)
    let sG : (G.mapHomotopyCategory (.up ℤ)).obj
        ((HomotopyCategory.singleFunctor D n).obj (U.obj X)) ≅
          (HomotopyCategory.singleFunctor A n).obj (G.obj (U.obj X)) :=
      (G.mapHomotopyCategoryFactors (.up ℤ)).app
          ((CochainComplex.singleFunctor D n).obj (U.obj X)) ≪≫
        (HomotopyCategory.quotient A (.up ℤ)).mapIso
          ((singleMapHomologicalComplex G (.up ℤ) n).app (U.obj X))
    (τ.mapHomotopyCategory (.up ℤ)).app ((HomotopyCategory.singleFunctor C n).obj X) ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (U ⋙ G)) (.up ℤ)).inv.app
        ((HomotopyCategory.singleFunctor C n).obj X) ≫
      (G.mapHomotopyCategory (.up ℤ)).map sU.hom ≫ sG.hom =
        sF.hom ≫ (HomotopyCategory.singleFunctor A n).map (τ.app X) := by
  dsimp only
  let K := (CochainComplex.singleFunctor C n).obj X
  let L := (CochainComplex.singleFunctor D n).obj (U.obj X)
  let QC := HomotopyCategory.quotient C (.up ℤ)
  let QD := HomotopyCategory.quotient D (.up ℤ)
  let Q := HomotopyCategory.quotient A (.up ℤ)
  let MU := U.mapHomotopyCategory (.up ℤ)
  let MF := F.mapHomotopyCategory (.up ℤ)
  let MG := G.mapHomotopyCategory (.up ℤ)
  let MUG := (U ⋙ G).mapHomotopyCategory (.up ℤ)
  let gU : (U.mapHomologicalComplex (.up ℤ)).obj K ⟶ L :=
    (singleMapHomologicalComplex U (.up ℤ) n).hom.app X
  let gF := (singleMapHomologicalComplex F (.up ℤ) n).hom.app X
  let gG := (singleMapHomologicalComplex G (.up ℤ) n).hom.app (U.obj X)
  let μ := (single A (.up ℤ) n).map (τ.app X)
  let δ := (τ.mapHomologicalComplex (.up ℤ)).app K
  let κ := (Functor.mapHomologicalComplexCompIso (F := U) (G := G)
    (Iso.refl (U ⋙ G)) (.up ℤ)).inv.app K
  let w := (G.mapHomologicalComplex (.up ℤ)).map gU
  have hc : δ ≫ κ ≫ w ≫ gG = gF ≫ μ := by
    change (τ.mapHomologicalComplex (.up ℤ)).app K ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ G)) (.up ℤ)).inv.app K ≫
      (G.mapHomologicalComplex (.up ℤ)).map gU ≫ gG =
        gF ≫ (single A (.up ℤ) n).map (τ.app X)
    rw [← singleMapHomologicalComplex_comp_hom_app,
      natTransMapHomologicalComplex_app_single_obj]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    exact congrArg (fun k => gF ≫ k) (Category.comp_id μ)
  let sU : MU.obj (QC.obj K) ≅ QD.obj L :=
    (U.mapHomotopyCategoryFactors (.up ℤ)).app K ≪≫
      QD.mapIso ((singleMapHomologicalComplex U (.up ℤ) n).app X)
  let sF : MF.obj (QC.obj K) ≅
      Q.obj ((CochainComplex.singleFunctor A n).obj (F.obj X)) :=
    (F.mapHomotopyCategoryFactors (.up ℤ)).app K ≪≫
      Q.mapIso ((singleMapHomologicalComplex F (.up ℤ) n).app X)
  let sG : MG.obj (QD.obj L) ≅
      Q.obj ((CochainComplex.singleFunctor A n).obj (G.obj (U.obj X))) :=
    (G.mapHomotopyCategoryFactors (.up ℤ)).app L ≪≫
      Q.mapIso ((singleMapHomologicalComplex G (.up ℤ) n).app (U.obj X))
  let δh : MF.obj (QC.obj K) ⟶ MUG.obj (QC.obj K) :=
    (τ.mapHomotopyCategory (.up ℤ)).app (QC.obj K)
  let ι : MU ⋙ MG ≅ MUG := Functor.mapHomotopyCategoryCompIso
    (F := U) (G := G) (Iso.refl (U ⋙ G)) (.up ℤ)
  let κh : MUG.obj (QC.obj K) ⟶ MG.obj (MU.obj (QC.obj K)) := ι.inv.app (QC.obj K)
  let μh := (HomotopyCategory.singleFunctor A n).map (τ.app X)
  change δh ≫ κh ≫ MG.map sU.hom ≫ sG.hom = sF.hom ≫ μh
  have hU : sU.hom = QD.map gU := Category.id_comp (QD.map gU)
  have hF : sF.hom = Q.map gF := Category.id_comp (Q.map gF)
  have hG : sG.hom = Q.map gG := Category.id_comp (Q.map gG)
  have hδ : δh = Q.map δ := rfl
  have hκ : κh = Q.map κ := rfl
  have hμ : μh = Q.map μ := rfl
  have hw : MG.map sU.hom = Q.map w :=
    Eq.trans (congrArg (fun k => MG.map k) hU) (Functor.mapHomotopyCategory_map G gU)
  have hLeft : δh ≫ κh ≫ MG.map sU.hom ≫ sG.hom =
      Q.map δ ≫ Q.map κ ≫ Q.map w ≫ Q.map gG :=
    Eq.trans (congrArg (fun k => k ≫ κh ≫ MG.map sU.hom ≫ sG.hom) hδ)
      (Eq.trans (congrArg (fun k => Q.map δ ≫ k ≫ MG.map sU.hom ≫ sG.hom) hκ)
        (congrArg (fun k => Q.map δ ≫ Q.map κ ≫ k)
          (Eq.trans (congrArg (fun k => k ≫ sG.hom) hw)
            (congrArg (fun k => Q.map w ≫ k) hG))))
  have hRight : sF.hom ≫ μh = Q.map gF ≫ Q.map μ :=
    Eq.trans (congrArg (fun k => k ≫ μh) hF) (congrArg (fun k => Q.map gF ≫ k) hμ)
  have hMapped :
      Q.map δ ≫ Q.map κ ≫ Q.map w ≫ Q.map gG = Q.map gF ≫ Q.map μ := by
    simpa only [Functor.map_comp] using congrArg (fun k => Q.map k) hc
  exact Eq.trans hLeft (Eq.trans hMapped hRight.symm)

/-- The termwise singleton comparison in the homotopy category. -/
def mappedSingletonIso {B : Type uB} [Category.{vB} B] [Abelian B]
    (J : B ⥤ A) [J.Additive] (n : ℤ) (X : B) :
    (J.mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.singleFunctor B n).obj X) ≅
      (HomotopyCategory.singleFunctor A n).obj (J.obj X) :=
  (J.mapHomotopyCategoryFactors (.up ℤ)).app ((CochainComplex.singleFunctor B n).obj X) ≪≫
    (HomotopyCategory.quotient A (.up ℤ)).mapIso
      ((singleMapHomologicalComplex J (.up ℤ) n).app X)

section Homology

variable [HasDerivedCategory.{wA} A]

private def mappedSingletonHomologyIso {B : Type uB} [Category.{vB} B] [Abelian B]
    (J : B ⥤ A) [J.Additive] (n : ℤ) (X : B) :
    (DerivedCategory.homologyFunctor A n).obj
        (DerivedCategory.Qh.obj ((J.mapHomotopyCategory (.up ℤ)).obj
          ((HomotopyCategory.singleFunctor B n).obj X))) ≅ J.obj X :=
  (DerivedCategory.homologyFunctor A n).mapIso
      (DerivedCategory.Qh.mapIso (mappedSingletonIso J n X) ≪≫
        ((DerivedCategory.singleFunctorIsoCompQh A n).app (J.obj X)).symm) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso A n).app (J.obj X)

/-- The original coefficient map, after the native quotient and singleton
homology charts, is the same original component on the coefficient object. -/
theorem mapHomotopyCategory_single_coefficient_homology_square (n : ℤ) (X : C) :
    let sU : (U.mapHomotopyCategory (.up ℤ)).obj
        ((HomotopyCategory.singleFunctor C n).obj X) ≅
          (HomotopyCategory.singleFunctor D n).obj (U.obj X) :=
      (U.mapHomotopyCategoryFactors (.up ℤ)).app ((CochainComplex.singleFunctor C n).obj X) ≪≫
        (HomotopyCategory.quotient D (.up ℤ)).mapIso
          ((singleMapHomologicalComplex U (.up ℤ) n).app X)
    let sF := (F.mapHomotopyCategoryFactors (.up ℤ)).app
        ((CochainComplex.singleFunctor C n).obj X) ≪≫
      (HomotopyCategory.quotient A (.up ℤ)).mapIso
        ((singleMapHomologicalComplex F (.up ℤ) n).app X)
    let sG := (G.mapHomotopyCategoryFactors (.up ℤ)).app
        ((CochainComplex.singleFunctor D n).obj (U.obj X)) ≪≫
      (HomotopyCategory.quotient A (.up ℤ)).mapIso
        ((singleMapHomologicalComplex G (.up ℤ) n).app (U.obj X))
    let hF := (DerivedCategory.homologyFunctor A n).mapIso
        (DerivedCategory.Qh.mapIso sF ≪≫
          ((DerivedCategory.singleFunctorIsoCompQh A n).app (F.obj X)).symm) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A n).app (F.obj X)
    let hG := (DerivedCategory.homologyFunctor A n).mapIso
        (DerivedCategory.Qh.mapIso sG ≪≫
          ((DerivedCategory.singleFunctorIsoCompQh A n).app (G.obj (U.obj X))).symm) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A n).app (G.obj (U.obj X))
    hF.inv ≫ (DerivedCategory.homologyFunctor A n).map
        (DerivedCategory.Qh.map
          ((τ.mapHomotopyCategory (.up ℤ)).app ((HomotopyCategory.singleFunctor C n).obj X) ≫
            (Functor.mapHomotopyCategoryCompIso (Iso.refl (U ⋙ G)) (.up ℤ)).inv.app
              ((HomotopyCategory.singleFunctor C n).obj X) ≫
            (G.mapHomotopyCategory (.up ℤ)).map sU.hom)) = τ.app X ≫ hG.inv := by
  dsimp only
  let H := DerivedCategory.homologyFunctor A n
  let Q : HomotopyCategory A (.up ℤ) ⥤ DerivedCategory A := DerivedCategory.Qh
  let HQ := Q ⋙ H
  let S := HomotopyCategory.singleFunctor A n
  let T := DerivedCategory.singleFunctor A n
  let K := (HomotopyCategory.singleFunctor C n).obj X
  let L := (HomotopyCategory.singleFunctor D n).obj (U.obj X)
  let MF := F.mapHomotopyCategory (.up ℤ)
  let MG := G.mapHomotopyCategory (.up ℤ)
  let x : F.obj X ⟶ G.obj (U.obj X) := τ.app X
  let a := (τ.mapHomotopyCategory (.up ℤ)).app K
  let b := (Functor.mapHomotopyCategoryCompIso (F := U) (G := G)
    (Iso.refl (U ⋙ G)) (.up ℤ)).inv.app K
  let p := MG.map (mappedSingletonIso U n X).hom
  let c : MF.obj K ⟶ MG.obj L := a ≫ b ≫ p
  let f := (mappedSingletonIso F n X).hom
  let g := (mappedSingletonIso G n (U.obj X)).hom
  let hF := mappedSingletonHomologyIso F n X
  let hG := mappedSingletonHomologyIso G n (U.obj X)
  let q := DerivedCategory.singleFunctorIsoCompQh A n
  let e := DerivedCategory.singleFunctorCompHomologyFunctorIso A n
  let qF : Q.obj (S.obj (F.obj X)) ⟶ T.obj (F.obj X) := q.inv.app (F.obj X)
  let qG : Q.obj (S.obj (G.obj (U.obj X))) ⟶ T.obj (G.obj (U.obj X)) :=
    q.inv.app (G.obj (U.obj X))
  let eF : H.obj (T.obj (F.obj X)) ⟶ F.obj X := e.hom.app (F.obj X)
  let eG : H.obj (T.obj (G.obj (U.obj X))) ⟶ G.obj (U.obj X) := e.hom.app (G.obj (U.obj X))
  have hm₀ : a ≫ b ≫ p ≫ g = f ≫ S.map x :=
    mapHomotopyCategory_single_coefficient_square U F G τ n X
  have hm : c ≫ g = f ≫ S.map x :=
    Eq.trans (Category.assoc a (b ≫ p) g)
      (Eq.trans (congrArg (fun k => a ≫ k) (Category.assoc b p g)) hm₀)
  let m := HQ.map c
  let f' := HQ.map f
  let g' := HQ.map g
  let s := HQ.map (S.map x)
  let u := H.map qF
  let v := H.map qG
  let t := H.map (T.map x)
  have hmH : m ≫ g' = f' ≫ s :=
    Eq.trans (HQ.map_comp c g).symm
      (Eq.trans (congrArg (fun k => HQ.map k) hm) (HQ.map_comp f (S.map x)))
  have hq : Q.map (S.map x) ≫ qG = qF ≫ T.map x := q.inv.naturality x
  have hqH : s ≫ v = u ≫ t :=
    Eq.trans (H.map_comp (Q.map (S.map x)) qG).symm
      (Eq.trans (congrArg (fun k => H.map k) hq) (H.map_comp qF (T.map x)))
  have he : t ≫ eG = eF ≫ x := e.hom.naturality x
  have hFhom : hF.hom = f' ≫ u ≫ eF :=
    Eq.trans (congrArg (fun k => k ≫ eF) (H.map_comp (Q.map f) qF))
      (Category.assoc f' u eF)
  have hGhom : hG.hom = g' ≫ v ≫ eG :=
    Eq.trans (congrArg (fun k => k ≫ eG) (H.map_comp (Q.map g) qG))
      (Category.assoc g' v eG)
  have hLeft : m ≫ hG.hom = (m ≫ g') ≫ v ≫ eG :=
    Eq.trans (congrArg (fun k => m ≫ k) hGhom) (Category.assoc m g' (v ≫ eG)).symm
  have hMiddle : (f' ≫ s) ≫ v ≫ eG = f' ≫ u ≫ t ≫ eG := by
    have hTail : s ≫ v ≫ eG = u ≫ t ≫ eG :=
      Eq.trans (Category.assoc s v eG).symm
        (Eq.trans (congrArg (fun k => k ≫ eG) hqH) (Category.assoc u t eG))
    exact Eq.trans (Category.assoc f' s (v ≫ eG)) (congrArg (fun k => f' ≫ k) hTail)
  have hRight : hF.hom ≫ x = f' ≫ u ≫ eF ≫ x :=
    Eq.trans (congrArg (fun k => k ≫ x) hFhom)
      (Eq.trans (Category.assoc f' (u ≫ eF) x)
        (congrArg (fun k => f' ≫ k) (Category.assoc u eF x)))
  have hc : m ≫ hG.hom = hF.hom ≫ x :=
    Eq.trans hLeft
      (Eq.trans (congrArg (fun k => k ≫ v ≫ eG) hmH)
        (Eq.trans hMiddle (Eq.trans (congrArg (fun k => f' ≫ u ≫ k) he) hRight.symm)))
  change hF.inv ≫ m = x ≫ hG.inv
  apply (cancel_mono hG.hom).1
  have hLeft' : (hF.inv ≫ m) ≫ hG.hom = x :=
    Eq.trans (Category.assoc hF.inv m hG.hom)
      (Eq.trans (congrArg (fun k => hF.inv ≫ k) hc)
        (Eq.trans (Category.assoc hF.inv hF.hom x).symm
          (Eq.trans (congrArg (fun k => k ≫ x) hF.inv_hom_id) (Category.id_comp x))))
  have hRight' : (x ≫ hG.inv) ≫ hG.hom = x :=
    Eq.trans (Category.assoc x hG.inv hG.hom)
      (Eq.trans (congrArg (fun k => x ≫ k) hG.inv_hom_id) (Category.comp_id x))
  exact Eq.trans hLeft' hRight'.symm

end Homology

end CategoryTheory.NatTrans
