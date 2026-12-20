/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.Additive

/-!
# Additivity of ordinary right derivation on coefficient transformations

The native ordinary right-derived action preserves addition and zero on original
additive coefficient transformations. Its components are computed on an actual
injective resolution, where the cochain coefficient map and the homology functor
preserve addition.
-/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace CategoryTheory.NatTrans

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Ordinary right derivation preserves addition of original coefficient
transformations in every degree. -/
lemma rightDerived_add (α β : F ⟶ G) (n : ℕ) :
    NatTrans.rightDerived (α + β) n =
      NatTrans.rightDerived α n + NatTrans.rightDerived β n := by
  ext X
  let I : InjectiveResolution X := injectiveResolution X
  have hmap :
      (NatTrans.mapHomologicalComplex (α + β) (ComplexShape.up ℕ)).app I.cocomplex =
        (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex +
          (NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app I.cocomplex := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  change (NatTrans.rightDerived (α + β) n).app X =
    (NatTrans.rightDerived α n).app X + (NatTrans.rightDerived β n).app X
  rw [InjectiveResolution.rightDerived_app_eq (α + β) I n,
    InjectiveResolution.rightDerived_app_eq α I n,
    InjectiveResolution.rightDerived_app_eq β I n, hmap, Functor.map_add]
  simp only [Preadditive.comp_add, Preadditive.add_comp]

/-- Ordinary right derivation sends the original zero coefficient transformation
to zero in every degree. -/
@[simp]
lemma rightDerived_zero (F G : C ⥤ D) [F.Additive] [G.Additive] (n : ℕ) :
    NatTrans.rightDerived (0 : F ⟶ G) n = 0 := by
  have h := rightDerived_add (0 : F ⟶ G) (0 : F ⟶ G) n
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- The additive coefficient law holds at every original object. -/
lemma rightDerived_add_app (α β : F ⟶ G) (n : ℕ) (X : C) :
    (NatTrans.rightDerived (α + β) n).app X =
      (NatTrans.rightDerived α n).app X + (NatTrans.rightDerived β n).app X := by
  change (NatTrans.rightDerived (α + β) n).app X =
    (NatTrans.rightDerived α n + NatTrans.rightDerived β n).app X
  exact congrArg (fun τ : F.rightDerived n ⟶ G.rightDerived n => τ.app X)
    (rightDerived_add α β n)

/-- The zero coefficient law holds at every original object. -/
@[simp]
lemma rightDerived_zero_app (F G : C ⥤ D) [F.Additive] [G.Additive]
    (n : ℕ) (X : C) :
    (NatTrans.rightDerived (0 : F ⟶ G) n).app X = 0 := by
  change (NatTrans.rightDerived (0 : F ⟶ G) n).app X =
    (0 : F.rightDerived n ⟶ G.rightDerived n).app X
  exact congrArg (fun τ : F.rightDerived n ⟶ G.rightDerived n => τ.app X)
    (rightDerived_zero F G n)

end CategoryTheory.NatTrans
