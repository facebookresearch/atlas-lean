/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle
public import MathlibExt.Algebra.Homology.DerivedCategory.SingleCochainShiftHomologyCharacteristic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Single-object source charts and the degree-zero derived unit

The zero shift chart is the identity, including its single-family and homology
shift factors. With the mapped-single source and derived-single target charts,
the degree-zero derived unit has the unit-normalized coefficient map.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uC vC uD vD wC wD

namespace CategoryTheory.SingleFunctors

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] [HasShift D ℤ]
  {E : Type*} [Category E]

/-- The degree-zero chart of a single family followed by a homology shift sequence
is the identity on the degree-zero homology object. -/
lemma zero_homology_shift_chart (S : SingleFunctors C D ℤ) (H : D ⥤ E)
    [H.ShiftSequence ℤ] (M : C) :
    (H.shift 0).map ((S.shiftIso 0 0 0 (by omega)).inv.app M) ≫
        (H.shiftIso 0 0 0 (by omega)).hom.app ((S.functor 0).obj M) = 𝟙 _ := by
  rw [S.shiftIso_zero_inv_app, H.shiftIso_zero_hom_app]
  rw [← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id]

end CategoryTheory.SingleFunctors

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The degree-zero source shift chart, bounded derived unit and target
chart give the unit-normalized coefficient map. -/
lemma rightDerivedFunctorPlus_single_zero_source_shift_unit (M : C) :
    let S := HomotopyCategory.Plus.singleFunctors C
    let P := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
    let H := DerivedCategory.Plus.homologyFunctor D 0
    let degree : H.shift 0 ≅ H := eqToIso (by
      change DerivedCategory.Plus.ι ⋙ (DerivedCategory.homologyFunctor D 0).shift 0 =
        DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D 0
      rw [DerivedCategory.shift_homologyFunctor])
    (F.rightDerivedFunctorPlusSingleUnitZeroSourceIso).inv.app M ≫
        degree.inv.app (P.obj ((S.functor 0).obj M)) ≫
        (H.shift 0).map (((S.postcomp P).shiftIso 0 0 0 (by omega)).inv.app M) ≫
        (H.shiftIso 0 0 0 (by omega)).hom.app (((S.postcomp P).functor 0).obj M) ≫
        degree.hom.app (P.obj ((S.functor 0).obj M)) ≫
        H.map (F.rightDerivedFunctorPlusUnith.app ((S.functor 0).obj M)) ≫
        (F.rightDerivedFunctorPlusSingleUnitZeroTargetIso).hom.app M ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app M ≫
        F.rightDerivedZeroIsoSelf.hom.app M = 𝟙 (F.obj M) := by
  let S := HomotopyCategory.Plus.singleFunctors C
  let P := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let degree : H.shift 0 ≅ H := eqToIso (by
    change DerivedCategory.Plus.ι ⋙ (DerivedCategory.homologyFunctor D 0).shift 0 =
      DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D 0
    rw [DerivedCategory.shift_homologyFunctor])
  have hκ := SingleFunctors.zero_homology_shift_chart (S.postcomp P) H M
  have hu := congr_app F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_comp_self M
  calc
    _ = (F.rightDerivedFunctorPlusSingleUnitZeroSourceIso).inv.app M ≫
        H.map (F.rightDerivedFunctorPlusUnith.app ((S.functor 0).obj M)) ≫
        (F.rightDerivedFunctorPlusSingleUnitZeroTargetIso).hom.app M ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app M ≫
        F.rightDerivedZeroIsoSelf.hom.app M := by
          simpa only [Category.assoc, Category.comp_id, Category.id_comp,
            Iso.inv_hom_id_app_assoc] using
            congrArg (fun k => (F.rightDerivedFunctorPlusSingleUnitZeroSourceIso).inv.app M ≫
              degree.inv.app (P.obj ((S.functor 0).obj M)) ≫ k ≫
              degree.hom.app (P.obj ((S.functor 0).obj M)) ≫
              H.map (F.rightDerivedFunctorPlusUnith.app ((S.functor 0).obj M)) ≫
              (F.rightDerivedFunctorPlusSingleUnitZeroTargetIso).hom.app M ≫
              (F.rightDerivedFunctorPlusSingleIso 0).hom.app M ≫
              F.rightDerivedZeroIsoSelf.hom.app M) hκ
    _ = 𝟙 (F.obj M) := by
      simpa only [rightDerivedFunctorPlusSingleUnit,
        rightDerivedFunctorPlusSingleUnitZeroSourceIso,
        rightDerivedFunctorPlusSingleUnitZeroTargetIso, NatTrans.comp_app, whiskerLeft_app,
        whiskerRight_app, NatTrans.id_app, Category.assoc] using hu

end CategoryTheory.Functor
