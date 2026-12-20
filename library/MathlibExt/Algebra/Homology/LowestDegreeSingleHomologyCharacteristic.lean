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
# Lowest-degree single homology comparisons

Zero-differential left-homology data calibrates the lowest-degree
comparison by its homology projection. This identifies it with the
mapped-single and single-homology charts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace CategoryTheory.Functor

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The lowest-degree single comparison has its homology-projection characteristic. -/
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
  have hc : h.cyclesIso.hom = S.iCycles n := by
    have hi := h.cyclesIso_hom_comp_i
    change h.cyclesIso.hom ≫ 𝟙 (S.X n) = S.iCycles n at hi
    simpa only [Category.comp_id] using hi
  have hx : h.homologyIso.hom ≫ (singleObjXSelf (ComplexShape.up ℤ) n M).hom =
      (singleObjHomologySelfIso (ComplexShape.up ℤ) n M).hom := by
    apply (cancel_epi (S.homologyπ n)).1
    rw [← Category.assoc, h.homologyπ_comp_homologyIso_hom,
      homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom]
    change (h.cyclesIso.hom ≫ 𝟙 (S.X n)) ≫
        (singleObjXSelf (ComplexShape.up ℤ) n M).hom =
      S.iCycles n ≫ (singleObjXSelf (ComplexShape.up ℤ) n M).hom
    simp only [Category.comp_id, hc]
  have hn : h.homologyIso.inv ≫
      (singleObjHomologySelfIso (ComplexShape.up ℤ) n M).hom =
        (singleObjXSelf (ComplexShape.up ℤ) n M).hom := by
    rw [← hx, Iso.inv_hom_id_assoc]
  have hcF : (h.map F).cyclesIso.hom = L.iCycles n := by
    have hi := (h.map F).cyclesIso_hom_comp_i
    change (h.map F).cyclesIso.hom ≫ F.map (𝟙 (S.X n)) = L.iCycles n at hi
    simpa only [Functor.map_id, Category.comp_id] using hi
  dsimp only [lowestDegreeSingleHomologyIso, lowestDegreeHomologyIso,
    Iso.trans_hom, Functor.mapIso_hom]
  rw [h.mapHomologyIso_eq F]
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [← Functor.map_comp, hn]
  rw [← Category.assoc, (h.map F).homologyπ_comp_homologyIso_hom]
  change ((h.map F).cyclesIso.hom ≫ F.map (𝟙 (S.X n))) ≫
      F.map (singleObjXSelf (ComplexShape.up ℤ) n M).hom =
    L.iCycles n ≫ F.map (singleObjXSelf (ComplexShape.up ℤ) n M).hom
  simp only [Functor.map_id, Category.comp_id, hcF]

/-- The lowest-degree comparison equals the mapped-single and single-homology comparison. -/
lemma lowestDegreeSingleHomologyIso_eq_native (M : C) (n : ℤ) :
    F.lowestDegreeSingleHomologyIso M n =
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).mapIso
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app M) ≪≫
        (HomologicalComplex.homologyFunctorSingleIso D (ComplexShape.up ℤ) n).app (F.obj M) := by
  let S := (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S
  let T := (HomologicalComplex.single D (ComplexShape.up ℤ) n).obj (F.obj M)
  let e := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app M
  apply Iso.ext
  apply (cancel_epi (L.homologyπ n)).1
  rw [F.lowestDegreeSingleHomologyIso_homologyπ]
  dsimp only [Iso.trans_hom, Functor.mapIso_hom]
  change L.iCycles n ≫ F.map (singleObjXSelf (ComplexShape.up ℤ) n M).hom =
    L.homologyπ n ≫ homologyMap e.hom n ≫
      (singleObjHomologySelfIso (ComplexShape.up ℤ) n (F.obj M)).hom
  rw [← Category.assoc, HomologicalComplex.homologyπ_naturality]
  rw [Category.assoc, homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom]
  rw [← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc]
  rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.Functor
