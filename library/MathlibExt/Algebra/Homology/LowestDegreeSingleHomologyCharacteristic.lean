/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.LowestDegreeLeftExactHomology
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# The actual lowest-degree single homology comparison

The zero-differential left-homology data calibrates the computed
lowest-degree comparison by its native homology projection. This proves
its equality with the native map-single and single-homology charts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace CategoryTheory.Functor

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The computed lowest-degree single comparison has its canonical homology-projection characteristic. -/
lemma lowestDegreeSingleHomologyIso_homologyπ (M : C) (n : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M)).homologyπ n ≫
        (F.lowestDegreeSingleHomologyIso M n).hom =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M)).iCycles n ≫
        F.map (singleObjXSelf (ComplexShape.up ℤ) n M).hom := by
  let S := (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S
  let h : (S.sc n).LeftHomologyData := ShortComplex.LeftHomologyData.ofZeros (S.sc n) rfl rfl
  letI : F.PreservesLeftHomologyOf (S.sc n) :=
    F.preservesLeftHomology_of_strict_cochain_bound S n
  let p : S.cycles n ⟶ S.homology n := (S.sc n).homologyπ
  let i : S.cycles n ⟶ S.X n := (S.sc n).iCycles
  let k : S.cycles n ⟶ S.X n := h.cyclesIso.hom
  let a : S.homology n ≅ S.X n := h.homologyIso
  let x : S.X n ≅ M := singleObjXSelf (ComplexShape.up ℤ) n M
  let e : S.homology n ≅ M :=
    (HomologicalComplex.homologyFunctorSingleIso C (ComplexShape.up ℤ) n).app M
  have hp : p ≫ a.hom = k ≫ 𝟙 (S.X n) := h.homologyπ_comp_homologyIso_hom
  have hi : k ≫ 𝟙 (S.X n) = i := h.cyclesIso_hom_comp_i
  have hs : p ≫ e.hom = i ≫ x.hom :=
    (homologyπ_singleObjHomologySelfIso_hom (ComplexShape.up ℤ) n M).trans
      (singleObjCyclesSelfIso_hom (ComplexShape.up ℤ) n M)
  have hx : a.hom ≫ x.hom = e.hom := by
    apply (cancel_epi (S.homologyπ n)).1
    change p ≫ (a.hom ≫ x.hom) = p ≫ e.hom
    exact (Category.assoc p a.hom x.hom).symm.trans
      ((congrArg (fun g : S.cycles n ⟶ S.X n => g ≫ x.hom) (hp.trans hi)).trans hs.symm)
  have hn : a.inv ≫ e.hom = x.hom :=
    (congrArg (fun g : S.homology n ⟶ M => a.inv ≫ g) hx.symm).trans
      (Iso.inv_hom_id_assoc a x.hom)
  have hm : F.map (a.inv ≫ e.hom) = F.map x.hom :=
    congrArg (fun g : S.X n ⟶ M => F.map g) hn
  let pL : L.cycles n ⟶ L.homology n := (L.sc n).homologyπ
  let iL : L.cycles n ⟶ F.obj (S.X n) := (L.sc n).iCycles
  let kF : L.cycles n ⟶ F.obj (S.X n) := (h.map F).cyclesIso.hom
  let aF : L.homology n ≅ F.obj (S.X n) := (h.map F).homologyIso
  have hpF : pL ≫ aF.hom = kF ≫ F.map (𝟙 (S.X n)) :=
    (h.map F).homologyπ_comp_homologyIso_hom
  have hiF : kF ≫ F.map (𝟙 (S.X n)) = iL := (h.map F).cyclesIso_hom_comp_i
  dsimp only [lowestDegreeSingleHomologyIso, lowestDegreeHomologyIso,
    Iso.trans_hom, Functor.mapIso_hom]
  rw [h.mapHomologyIso_eq F]
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [← Functor.map_comp]
  change pL ≫ (aF.hom ≫ F.map (a.inv ≫ e.hom)) = iL ≫ F.map x.hom
  exact (congrArg (fun z : F.obj (S.X n) ⟶ F.obj M => pL ≫ (aF.hom ≫ z)) hm).trans
    ((Category.assoc pL aF.hom (F.map x.hom)).symm.trans
      (congrArg (fun z : L.cycles n ⟶ F.obj (S.X n) => z ≫ F.map x.hom) (hpF.trans hiF)))

/-- This computed comparison equals the native map-single and single-homology comparison. -/
lemma lowestDegreeSingleHomologyIso_eq_native (M : C) (n : ℤ) :
    F.lowestDegreeSingleHomologyIso M n =
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).mapIso
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app M) ≪≫
        (HomologicalComplex.homologyFunctorSingleIso D (ComplexShape.up ℤ) n).app (F.obj M) := by
  let S := (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S
  let T := (HomologicalComplex.single D (ComplexShape.up ℤ) n).obj (F.obj M)
  let e : L ≅ T :=
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app M
  let x : S.X n ≅ M := singleObjXSelf (ComplexShape.up ℤ) n M
  let y : T.X n ≅ F.obj M := singleObjXSelf (ComplexShape.up ℤ) n (F.obj M)
  let z : T.homology n ≅ F.obj M :=
    (HomologicalComplex.homologyFunctorSingleIso D (ComplexShape.up ℤ) n).app (F.obj M)
  have hp : L.homologyπ n ≫ homologyMap e.hom n = cyclesMap e.hom n ≫ T.homologyπ n :=
    HomologicalComplex.homologyπ_naturality e.hom n
  have hs : T.homologyπ n ≫ z.hom = T.iCycles n ≫ y.hom :=
    (homologyπ_singleObjHomologySelfIso_hom (ComplexShape.up ℤ) n (F.obj M)).trans
      (singleObjCyclesSelfIso_hom (ComplexShape.up ℤ) n (F.obj M))
  have hc : cyclesMap e.hom n ≫ T.iCycles n = L.iCycles n ≫ e.hom.f n :=
    HomologicalComplex.cyclesMap_i e.hom n
  have he : e.hom.f n = F.map x.hom ≫ y.inv :=
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self F (ComplexShape.up ℤ) n M
  have hx : e.hom.f n ≫ y.hom = F.map x.hom :=
    (congrArg (fun g : L.X n ⟶ T.X n => g ≫ y.hom) he).trans
      ((Category.assoc (F.map x.hom) y.inv y.hom).trans
        ((congrArg (fun g : F.obj M ⟶ F.obj M => F.map x.hom ≫ g) y.inv_hom_id).trans
          (Category.comp_id (F.map x.hom))))
  apply Iso.ext
  apply (cancel_epi (L.homologyπ n)).1
  rw [F.lowestDegreeSingleHomologyIso_homologyπ]
  dsimp only [Iso.trans_hom, Functor.mapIso_hom]
  change L.iCycles n ≫ F.map x.hom = L.homologyπ n ≫ (homologyMap e.hom n ≫ z.hom)
  symm
  calc
    _ = (L.homologyπ n ≫ homologyMap e.hom n) ≫ z.hom :=
      (Category.assoc (L.homologyπ n) (homologyMap e.hom n) z.hom).symm
    _ = (cyclesMap e.hom n ≫ T.homologyπ n) ≫ z.hom :=
      congrArg (fun g : L.cycles n ⟶ T.homology n => g ≫ z.hom) hp
    _ = cyclesMap e.hom n ≫ (T.homologyπ n ≫ z.hom) :=
      Category.assoc (cyclesMap e.hom n) (T.homologyπ n) z.hom
    _ = cyclesMap e.hom n ≫ (T.iCycles n ≫ y.hom) :=
      congrArg (fun g : T.cycles n ⟶ F.obj M => cyclesMap e.hom n ≫ g) hs
    _ = (cyclesMap e.hom n ≫ T.iCycles n) ≫ y.hom :=
      (Category.assoc (cyclesMap e.hom n) (T.iCycles n) y.hom).symm
    _ = (L.iCycles n ≫ e.hom.f n) ≫ y.hom :=
      congrArg (fun g : L.cycles n ⟶ T.X n => g ≫ y.hom) hc
    _ = L.iCycles n ≫ (e.hom.f n ≫ y.hom) :=
      Category.assoc (L.iCycles n) (e.hom.f n) y.hom
    _ = L.iCycles n ≫ F.map x.hom :=
      congrArg (fun g : L.X n ⟶ F.obj M => L.iCycles n ≫ g) hx

end CategoryTheory.Functor
