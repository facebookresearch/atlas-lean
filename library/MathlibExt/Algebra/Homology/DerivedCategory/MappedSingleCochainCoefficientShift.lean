/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.SingleCochainShiftHomologyCharacteristic
public import Mathlib.Algebra.Homology.Additive

/-!
# Coefficient charts after applying an additive functor

The mapped-single isomorphism identifies the coefficient objects before and after
shifting the supporting degree. Its homology chart respects the shift to degree zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- Mapping a single complex and shifting its homology to degree zero preserves
the coefficient map given by the mapped-single isomorphism. -/
lemma mapped_single_homology_shift_coefficient (A : C) (n : ℤ) :
    let S := CochainComplex.singleFunctors C
    let P := F.mapHomologicalComplex (.up ℤ)
    let H := HomologicalComplex.homologyFunctor D (.up ℤ) 0
    let e := fun m : ℤ => (singleMapHomologicalComplex F (.up ℤ) m).app A
    let a := fun m : ℤ => ((H.shift m).mapIso (e m) ≪≫
      singleObjHomologySelfIso (.up ℤ) m (F.obj A)).inv
    let κ := fun m : ℤ =>
      (H.shift m).map (((S.postcomp P).shiftIso (-m) m 0 (by omega)).inv.app A) ≫
        (H.shiftIso (-m) m 0 (by omega)).hom.app (((S.postcomp P).functor 0).obj A)
    a n ≫ κ n = a 0 ≫ κ 0 := by
  let S := CochainComplex.singleFunctors C
  let P := F.mapHomologicalComplex (.up ℤ)
  let H := HomologicalComplex.homologyFunctor D (.up ℤ) 0
  let e := fun m : ℤ => (singleMapHomologicalComplex F (.up ℤ) m).app A
  let a := fun m : ℤ => ((H.shift m).mapIso (e m) ≪≫
    singleObjHomologySelfIso (.up ℤ) m (F.obj A)).inv
  let κ := fun m : ℤ =>
    (H.shift m).map (((S.postcomp P).shiftIso (-m) m 0 (by omega)).inv.app A) ≫
      (H.shiftIso (-m) m 0 (by omega)).hom.app (((S.postcomp P).functor 0).obj A)
  have hzero (m : ℤ) : a m ≫ κ m = a 0 := by
    let f := ((S.postcomp P).shiftIso (-m) m 0 (by omega)).inv.app A
    let ψ := (shortComplexFunctor D (.up ℤ) m).map f ≫
      (CochainComplex.shiftShortComplexFunctorIso D (-m) m 0 (by omega)).hom.app
        (((S.postcomp P).functor 0).obj A)
    let φ := ((shortComplexFunctor D (.up ℤ) m).mapIso (e m)).inv ≫ ψ ≫
      ((shortComplexFunctor D (.up ℤ) 0).mapIso (e 0)).hom
    have hκ : κ m = ShortComplex.homologyMap ψ := by
      change HomologicalComplex.homologyMap f m ≫
        (CochainComplex.ShiftSequence.shiftIso D (-m) m 0 (by omega)).hom.app
          (((S.postcomp P).functor 0).obj A) = _
      rw [CochainComplex.ShiftSequence.shiftIso_hom_app,
        ← ShortComplex.homologyMap_comp]
      rfl
    have hmid : (singleObjXSelf (.up ℤ) m (F.obj A)).inv ≫ φ.τ₂ ≫
        (singleObjXSelf (.up ℤ) 0 (F.obj A)).hom = 𝟙 (F.obj A) := by
      simp [φ, ψ, f, e, S, P, SingleFunctors.postcomp,
        CochainComplex.singleFunctors, singleMapHomologicalComplex,
        CochainComplex.shiftShortComplexFunctorIso, CochainComplex.shiftShortComplexFunctor',
        CochainComplex.shiftEval, singleObjXSelf, singleObjXIsoOfEq,
        HomologicalComplex.XIsoOfEq, mapHomologicalComplex_commShiftIso_hom_app_f]
    have hφ := (CochainComplex.single_sc_homologyMap m 0 φ).trans hmid
    let B₀ := (H.shift 0).mapIso (e 0) ≪≫
      singleObjHomologySelfIso (.up ℤ) 0 (F.obj A)
    have hB₀ : a 0 ≫ B₀.hom = 𝟙 (F.obj A) := by
      change B₀.inv ≫ B₀.hom = _
      exact B₀.inv_hom_id
    apply (cancel_mono B₀.hom).1
    rw [hB₀]
    simp only [a, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv,
      Functor.mapIso_hom, Category.assoc]
    change (singleObjHomologySelfIso (.up ℤ) m (F.obj A)).inv ≫
      (H.shift m).map (e m).inv ≫ κ m ≫
        (H.shift 0).map (e 0).hom ≫
          (singleObjHomologySelfIso (.up ℤ) 0 (F.obj A)).hom = _
    rw [hκ]
    dsimp only [φ] at hφ
    simpa only [ShortComplex.homologyMap_comp, Functor.mapIso_inv, Functor.mapIso_hom,
      Category.assoc, Iso.inv_hom_id] using hφ
  exact (hzero n).trans (hzero 0).symm

end CategoryTheory.Functor
