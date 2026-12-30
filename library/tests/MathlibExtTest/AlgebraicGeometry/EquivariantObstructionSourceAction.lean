/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.EquivariantObstructionSourceAction
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Tests for the torus action on the source of an equivariant obstruction morphism

The two normalizations of `SourceActionData` determine the cochain map, so any source action datum
is the constructed one, and equivariance of an obstruction morphism can be tested on it. For the
trivial action with trivial linearizations, the cochain map is the identity.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open HomologicalComplex CochainComplex.mappingCone
open MathlibExt.AlgebraicGeometry
open GlobalObstructionMorphisms GlobalPOTVirtualClass AlgebraicWeightBundleModels
open DerivedTwoTermObstructionModels EquivariantDerivedObstructionModels
open WantedExt.AlgebraicGeometry.VirtualLocalizationSources

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.EquivariantObstructionSourceAction

/-- A cochain map out of the image of a two-term cone is determined by its restrictions to the two
terms. -/
theorem hom_ext {A D : Type*} [Category* A] [Preadditive A] [HasZeroObject A]
    [HasBinaryBiproducts A] [Category* D] [Preadditive D] {M N : A} (d : M ⟶ N) (F : A ⥤ D)
    [F.Additive] {K : CochainComplex D ℤ}
    {f g : (F.mapHomologicalComplex (.up ℤ)).obj
      (CochainComplex.mappingCone ((CochainComplex.singleFunctor A 0).map d)) ⟶ K}
    (h₀ : F.map ((singleObjXSelf (.up ℤ) 0 N).inv ≫ (inr _).f 0) ≫ f.f 0 =
      F.map ((singleObjXSelf (.up ℤ) 0 N).inv ≫ (inr _).f 0) ≫ g.f 0)
    (h₁ : F.map ((singleObjXSelf (.up ℤ) 0 M).inv ≫ (inl _).v 0 (-1) (by omega)) ≫ f.f (-1) =
      F.map ((singleObjXSelf (.up ℤ) 0 M).inv ≫ (inl _).v 0 (-1) (by omega)) ≫ g.f (-1)) :
    f = g := by
  simp only [F.map_comp, Category.assoc, cancel_epi] at h₀ h₁
  ext n : 1
  have hl : F.map ((inl _).v (n + 1) n (by omega)) ≫ f.f n =
      F.map ((inl _).v (n + 1) n (by omega)) ≫ g.f n := by
    by_cases hn : n = -1
    · subst hn
      exact h₁
    · exact (F.map_isZero (isZero_single_obj_X _ _ _ _ (by omega))).eq_of_src _ _
  have hr : F.map ((inr _).f n) ≫ f.f n = F.map ((inr _).f n) ≫ g.f n := by
    by_cases hn : n = 0
    · subst hn
      exact h₀
    · exact (F.map_isZero (isZero_single_obj_X _ _ _ _ hn)).eq_of_src _ _
  have h := congrArg F.map (id_X ((CochainComplex.singleFunctor A 0).map d) n (n + 1) rfl)
  rw [F.map_id, F.map_add, F.map_comp, F.map_comp] at h
  refine (Category.id_comp (f.f n)).symm.trans (.trans ?_ (Category.id_comp (g.f n)))
  refine (congrArg (· ≫ f.f n) h.symm).trans (.trans ?_ (congrArg (· ≫ g.f n) h))
  simp only [Preadditive.add_comp, Category.assoc]
  rw [hl, hr]

variable {X : Over base} [ModObj Gm X] {E : EquivariantObstructionTerms X}
  {C : CotangentActionData X E.obstruction.cotangent}

/-- The constructed source action datum is the only one. -/
theorem eq_actual (S : SourceActionData E C) : S = actual_obstruction_source_action X E C := by
  have h : S.map = (actual_obstruction_source_action X E C).map :=
    hom_ext E.obstruction.model.differential _
      (S.zero.trans (actual_obstruction_source_action X E C).zero.symm)
      (S.negative.trans (actual_obstruction_source_action X E C).negative.symm)
  cases S
  cases hT : actual_obstruction_source_action X E C
  congr
  simpa [hT] using h

/-- Equivariance for some source action datum is equivariance for the constructed one. -/
example (S : SourceActionData E C) (h : IsEquivariantObstruction E C S) :
    IsEquivariantObstruction E C (actual_obstruction_source_action X E C) :=
  eq_actual S ▸ h

attribute [local instance] ModObj.trivialAction in
/-- For the trivial action and trivial linearizations, the source action is the identity. -/
example (Y : Over base) (T : EquivariantObstructionTerms Y)
    (L : CotangentActionData Y T.obstruction.cotangent)
    (h₀ : T.degreeZero.comparison.hom = 𝟙 _) (h₁ : T.negative.comparison.hom = 𝟙 _) :
    (actual_obstruction_source_action Y T L).map = 𝟙 _ :=
  hom_ext T.obstruction.model.differential _
    ((actual_obstruction_source_action Y T L).zero.trans
      ((congrArg (· ≫ _) h₀).trans ((Category.id_comp _).trans (Category.comp_id _).symm)))
    ((actual_obstruction_source_action Y T L).negative.trans
      ((congrArg (· ≫ _) h₁).trans ((Category.id_comp _).trans (Category.comp_id _).symm)))

end MathlibExtTest.AlgebraicGeometry.EquivariantObstructionSourceAction
