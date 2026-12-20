/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-!
# Shifted injective resolutions of single complexes

An injective resolution, extended by zero and shifted by `-n`, computes a
single complex supported in degree `n`. The augmentation and every map of
injective resolutions retain their coefficient maps after this shift.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
  {M N : C} (R : InjectiveResolution M)

/-- The cochain complex of an injective resolution shifted to start in degree `n`. -/
def shiftedSingleComplex (n : ℤ) : CochainComplex C ℤ := R.cochainComplex⟦-n⟧

/-- The shifted augmentation from the single complex in degree `n`. -/
def shiftedSingleMap (n : ℤ) :
    (CochainComplex.singleFunctor C n).obj M ⟶ R.shiftedSingleComplex n :=
  ((CochainComplex.singleFunctors C).shiftIso (-n) n 0 (by omega)).inv.app M ≫
    (shiftFunctor (CochainComplex C ℤ) (-n)).map R.ι'

instance shiftedSingleComplex_isStrictlyGE (n : ℤ) :
    (R.shiftedSingleComplex n).IsStrictlyGE n :=
  R.cochainComplex.isStrictlyGE_shift 0 (-n) n (by omega)

instance shiftedSingleComplex_isKInjective (n : ℤ) :
    (R.shiftedSingleComplex n).IsKInjective := by
  letI : R.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  dsimp only [shiftedSingleComplex]
  infer_instance

instance shiftedSingleMap_quasiIso (n : ℤ) : QuasiIso (R.shiftedSingleMap n) := by
  dsimp only [shiftedSingleMap]
  infer_instance

/-- A map of injective resolutions commutes with the shifted single-object augmentations. -/
@[reassoc]
lemma shiftedSingleMap_naturality {R' : InjectiveResolution N} {f : M ⟶ N}
    (φ : Hom R R' f) (n : ℤ) :
    R.shiftedSingleMap n ≫ (shiftFunctor (CochainComplex C ℤ) (-n)).map φ.hom' =
      (CochainComplex.singleFunctor C n).map f ≫ R'.shiftedSingleMap n := by
  let e := (CochainComplex.singleFunctors C).shiftIso (-n) n 0 (by omega)
  have hshift := e.inv.naturality f
  simp only [Functor.comp_map] at hshift
  calc
    _ = e.inv.app M ≫
        (shiftFunctor (CochainComplex C ℤ) (-n)).map (R.ι' ≫ φ.hom') := by
      simp only [shiftedSingleMap, e, Functor.map_comp, Category.assoc]
    _ = e.inv.app M ≫ (shiftFunctor (CochainComplex C ℤ) (-n)).map
        ((CochainComplex.singleFunctor C 0).map f ≫ R'.ι') := by rw [φ.ι'_comp_hom']
    _ = (CochainComplex.singleFunctor C n).map f ≫ e.inv.app N ≫
        (shiftFunctor (CochainComplex C ℤ) (-n)).map R'.ι' := by
      rw [Functor.map_comp]
      simpa only [Category.assoc] using congrArg
        (fun z => z ≫ (shiftFunctor (CochainComplex C ℤ) (-n)).map R'.ι') hshift.symm
    _ = _ := by simp only [shiftedSingleMap, e, Category.assoc]

end CategoryTheory.InjectiveResolution
