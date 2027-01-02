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

In each fixed degree, the mapped-single isomorphism compares the image of a single complex with
the single complex of the image. Its homology chart respects the shift to degree zero.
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
    let g := (shortComplexFunctor D (.up ℤ) m).map f
    let j := (CochainComplex.shiftShortComplexFunctorIso D (-m) m 0 (by omega)).hom.app
      (((S.postcomp P).functor 0).obj A)
    let ψ := g ≫ j
    let φ := ((shortComplexFunctor D (.up ℤ) m).mapIso (e m)).inv ≫ ψ ≫
      ((shortComplexFunctor D (.up ℤ) 0).mapIso (e 0)).hom
    have hκ : κ m = ShortComplex.homologyMap ψ := by
      change HomologicalComplex.homologyMap f m ≫
        (CochainComplex.ShiftSequence.shiftIso D (-m) m 0 (by omega)).hom.app
          (((S.postcomp P).functor 0).obj A) = _
      rw [CochainComplex.ShiftSequence.shiftIso_hom_app]
      change ShortComplex.homologyMap g ≫ ShortComplex.homologyMap j =
        ShortComplex.homologyMap ψ
      exact (ShortComplex.homologyMap_comp g j).symm
    have hmid : (singleObjXSelf (.up ℤ) m (F.obj A)).inv ≫ φ.τ₂ ≫
        (singleObjXSelf (.up ℤ) 0 (F.obj A)).hom = 𝟙 (F.obj A) := by
      simp [φ, ψ, g, j, f, e, S, P, SingleFunctors.postcomp,
        CochainComplex.singleFunctors, singleMapHomologicalComplex,
        CochainComplex.shiftShortComplexFunctorIso, CochainComplex.shiftShortComplexFunctor',
        CochainComplex.shiftEval, singleObjXSelf, singleObjXIsoOfEq,
        HomologicalComplex.XIsoOfEq, mapHomologicalComplex_commShiftIso_hom_app_f,
        CategoryTheory.eqToHom_map]
    have hφ := (CochainComplex.single_sc_homologyMap m 0 φ).trans hmid
    let B₀ : (H.shift (0 : ℤ)).obj (((S.postcomp P).functor 0).obj A) ≅ F.obj A :=
      (H.shift (0 : ℤ)).mapIso (e 0) ≪≫ singleObjHomologySelfIso (.up ℤ) 0 (F.obj A)
    have hB₀ : a 0 ≫ B₀.hom = 𝟙 (F.obj A) := B₀.inv_hom_id
    let singleIn := (singleObjHomologySelfIso (.up ℤ) m (F.obj A)).inv
    let mappedIn := ShortComplex.homologyMap ((shortComplexFunctor D (.up ℤ) m).mapIso (e m)).inv
    let mappedOut := ShortComplex.homologyMap ((shortComplexFunctor D (.up ℤ) 0).mapIso (e 0)).hom
    let singleOut := (singleObjHomologySelfIso (.up ℤ) 0 (F.obj A)).hom
    let coefficientComposite
        (u : (H.shift m).obj (((S.postcomp P).functor m).obj A) ⟶
          (H.shift (0 : ℤ)).obj (((S.postcomp P).functor 0).obj A)) : F.obj A ⟶ F.obj A :=
      singleIn ≫ mappedIn ≫ u ≫ mappedOut ≫ singleOut
    have hComputed : coefficientComposite (ShortComplex.homologyMap ψ) = 𝟙 (F.obj A) := by
      simp only [φ, ShortComplex.homologyMap_comp, Category.assoc] at hφ
      exact hφ
    have hAssoc : (a m ≫ κ m) ≫ B₀.hom = coefficientComposite (κ m) := by
      refine Eq.trans (Category.assoc (a m) (κ m) B₀.hom) ?_
      change (singleIn ≫ mappedIn) ≫ (κ m ≫ B₀.hom) = _
      exact Category.assoc singleIn mappedIn (κ m ≫ B₀.hom)
    exact (cancel_mono B₀.hom).1 (Eq.trans hAssoc
      (Eq.trans (congrArg coefficientComposite hκ) (Eq.trans hComputed hB₀.symm)))
  exact (hzero n).trans (hzero 0).symm

end CategoryTheory.Functor
