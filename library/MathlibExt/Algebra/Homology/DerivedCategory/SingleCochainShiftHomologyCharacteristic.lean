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
the coefficient chart.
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
  let g := (shortComplexFunctor C (.up ℤ) n).map f
  let e := (shiftShortComplexFunctorIso C (-n) n 0 (by omega)).hom.app ((S.functor 0).obj A)
  let φ := g ≫ e
  have hκ : (H.shift n).map f ≫
      (H.shiftIso (-n) n 0 (by omega)).hom.app ((S.functor 0).obj A) =
      ShortComplex.homologyMap φ := by
    change HomologicalComplex.homologyMap f n ≫
      (ShiftSequence.shiftIso C (-n) n 0 (by omega)).hom.app ((S.functor 0).obj A) = _
    rw [ShiftSequence.shiftIso_hom_app]
    change ShortComplex.homologyMap g ≫ ShortComplex.homologyMap e = ShortComplex.homologyMap φ
    exact (ShortComplex.homologyMap_comp g e).symm
  have hmid : (singleObjXSelf (.up ℤ) n A).inv ≫ φ.τ₂ ≫
      (singleObjXSelf (.up ℤ) 0 A).hom = 𝟙 A := by
    simp [φ, g, e, f, S, CochainComplex.singleFunctors, shiftShortComplexFunctorIso,
      shiftShortComplexFunctor', shiftEval, singleObjXSelf, singleObjXIsoOfEq,
      HomologicalComplex.XIsoOfEq]
  let U : C := ((S.functor n).obj A).homology n
  let V : C := ((S.functor 0).obj A).homology 0
  let i : A ⟶ U := (singleObjHomologySelfIso (.up ℤ) n A).inv
  let j : V ≅ A := singleObjHomologySelfIso (.up ℤ) 0 A
  let k : U ⟶ V := (H.shift n).map f ≫
    (H.shiftIso (-n) n 0 (by omega)).hom.app ((S.functor 0).obj A)
  have hk : k = ShortComplex.homologyMap φ := hκ
  change i ≫ k = j.inv
  refine (congrArg (fun u : U ⟶ V => i ≫ u) hk).trans ?_
  apply (cancel_mono j.hom).1
  exact (Category.assoc i (ShortComplex.homologyMap φ) j.hom).trans
    ((single_sc_homologyMap n 0 φ).trans (hmid.trans j.inv_hom_id.symm))

end CochainComplex
