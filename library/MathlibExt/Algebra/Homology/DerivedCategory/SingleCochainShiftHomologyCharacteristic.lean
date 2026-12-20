/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Coefficient charts for shifted single complexes

The homology chart of a single complex sends a map of its short complex to the
middle component. The shift from degree `n` to degree zero therefore preserves
the coefficient chart, including the degree-zero shift maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Homology of a map between two single short complexes is its middle component,
expressed through the coefficient charts in the two supporting degrees. -/
lemma single_sc_homologyMap {A B : C} (n m : ℤ)
    (φ : (((single C (.up ℤ) n).obj A).sc n) ⟶
      (((single C (.up ℤ) m).obj B).sc m)) :
    (singleObjHomologySelfIso (.up ℤ) n A).inv ≫ ShortComplex.homologyMap φ ≫
        (singleObjHomologySelfIso (.up ℤ) m B).hom =
      (singleObjXSelf (.up ℤ) n A).inv ≫ φ.τ₂ ≫
        (singleObjXSelf (.up ℤ) m B).hom := by
  apply (cancel_epi (singleObjCyclesSelfIso (.up ℤ) n A).hom).1
  calc
    (singleObjCyclesSelfIso (.up ℤ) n A).hom ≫
        (singleObjHomologySelfIso (.up ℤ) n A).inv ≫ ShortComplex.homologyMap φ ≫
        (singleObjHomologySelfIso (.up ℤ) m B).hom =
      ((single C (.up ℤ) n).obj A).homologyπ n ≫ ShortComplex.homologyMap φ ≫
        (singleObjHomologySelfIso (.up ℤ) m B).hom := by
          rw [singleObjHomologySelfIso_hom_singleObjHomologySelfIso_inv_assoc]
    _ = ShortComplex.cyclesMap φ ≫ ((single C (.up ℤ) m).obj B).homologyπ m ≫
        (singleObjHomologySelfIso (.up ℤ) m B).hom := by
          exact ShortComplex.homologyπ_naturality_assoc φ _
    _ = ShortComplex.cyclesMap φ ≫ ((single C (.up ℤ) m).obj B).iCycles m ≫
        (singleObjXSelf (.up ℤ) m B).hom := by
          rw [homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom]
    _ = ((single C (.up ℤ) n).obj A).iCycles n ≫ φ.τ₂ ≫
        (singleObjXSelf (.up ℤ) m B).hom := by
          exact ShortComplex.cyclesMap_i_assoc φ _
    _ = (singleObjCyclesSelfIso (.up ℤ) n A).hom ≫
        (singleObjXSelf (.up ℤ) n A).inv ≫ φ.τ₂ ≫
        (singleObjXSelf (.up ℤ) m B).hom := by
          simp only [singleObjCyclesSelfIso_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- The inverse homology chart in degree `n` followed by the shift to degree zero
is the inverse degree-zero chart. -/
lemma single_homology_shift_coefficient (A : C) (n : ℤ) :
    let S := CochainComplex.singleFunctors C
    let H := HomologicalComplex.homologyFunctor C (.up ℤ) 0
    (singleObjHomologySelfIso (.up ℤ) n A).inv ≫
        (H.shift n).map ((S.shiftIso (-n) n 0 (by omega)).inv.app A) ≫
        (H.shiftIso (-n) n 0 (by omega)).hom.app ((S.functor 0).obj A) =
      (singleObjHomologySelfIso (.up ℤ) 0 A).inv := by
  let S := CochainComplex.singleFunctors C
  let H := HomologicalComplex.homologyFunctor C (.up ℤ) 0
  let f := (S.shiftIso (-n) n 0 (by omega)).inv.app A
  let φ := (shortComplexFunctor C (.up ℤ) n).map f ≫
    (shiftShortComplexFunctorIso C (-n) n 0 (by omega)).hom.app ((S.functor 0).obj A)
  have hκ : (H.shift n).map f ≫
      (H.shiftIso (-n) n 0 (by omega)).hom.app ((S.functor 0).obj A) =
      ShortComplex.homologyMap φ := by
    change HomologicalComplex.homologyMap f n ≫
      (ShiftSequence.shiftIso C (-n) n 0 (by omega)).hom.app ((S.functor 0).obj A) = _
    rw [ShiftSequence.shiftIso_hom_app, ← ShortComplex.homologyMap_comp]
    rfl
  have hmid : (singleObjXSelf (.up ℤ) n A).inv ≫ φ.τ₂ ≫
      (singleObjXSelf (.up ℤ) 0 A).hom = 𝟙 A := by
    simp [φ, f, S, CochainComplex.singleFunctors, shiftShortComplexFunctorIso,
      shiftShortComplexFunctor', shiftEval, singleObjXSelf, singleObjXIsoOfEq,
      HomologicalComplex.XIsoOfEq]
  change (singleObjHomologySelfIso (.up ℤ) n A).inv ≫
    ((H.shift n).map f ≫
      (H.shiftIso (-n) n 0 (by omega)).hom.app ((S.functor 0).obj A)) = _
  rw [hκ]
  apply (cancel_mono (singleObjHomologySelfIso (.up ℤ) 0 A).hom).1
  simpa only [Category.assoc, Iso.inv_hom_id] using
    (single_sc_homologyMap n 0 φ).trans hmid

end CochainComplex
