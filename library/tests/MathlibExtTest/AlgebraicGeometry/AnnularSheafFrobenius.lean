/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AnnularSheafFrobenius
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Batteries.Tactic.Lint

/-! # Tests for Frobenius on the equal-characteristic annular sheaf -/

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.EqualCharacteristicCoefficientModels
open MathlibExt.AlgebraicGeometry.EqualCharacteristicFFRingModels
open MathlibExt.AlgebraicGeometry.EqualCharacteristicFFSheafModels
open WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Fintype k]
  (C : ResidueData p k) (S : Base p k C) [D : RationalRestrictions p k C S]
  (F : FrobeniusPoints p k C S) (O : PeriodSheaf p k C S) (A : FrobeniusCharts p k C S F)

-- Passing through the sheaf sends every integral coefficient to its Frobenius image.
example (P : RationalPresentation p k C S) :
    CommRingCat.ofHom (chartCoefficient p k C S P) ≫ O.rationalComparison.inv.app (op P) ≫
      (annularSheafFrobenius p k C S F O A).map.hom.app (op P.openSet) ≫
      O.sheaf.obj.map (eqToHom (A.opens P)).op ≫
      O.rationalComparison.hom.app (op (A.chart.obj P)) =
    CommRingCat.ofHom (frobenius p k C S).toRingHom ≫
      CommRingCat.ofHom (chartCoefficient p k C S (A.chart.obj P)) := by
  erw [(annularSheafFrobenius p k C S F O A).normalized P,
    O.rationalComparison.inv_hom_id_app_assoc]
  exact congrArg CommRingCat.ofHom (A.coefficient P)

-- Agreement on rational charts forces agreement on every open, not just on coefficients.
example (G : SheafFrobenius p k C S F O A) :
    (annularSheafFrobenius p k C S F O A).map.hom = G.map.hom := by
  have hb : Opens.IsBasis (Set.range (rationalOpens p k C S).obj) := by
    rw [Opens.isBasis_iff_nbhd]
    intro U y hy
    obtain ⟨P, hP, hU⟩ := D.basis U y hy
    exact ⟨P.openSet, ⟨P, rfl⟩, hP, hU⟩
  apply TopCat.Sheaf.hom_ext O.sheaf.obj
    ((TopCat.Sheaf.pushforward CommRingCat (frobeniusMap p k C S F)).obj O.sheaf) hb
  intro P
  have h := ((annularSheafFrobenius p k C S F O A).normalized P).trans (G.normalized P).symm
  let e := O.sheaf.obj.mapIso (eqToIso (A.opens P)).op ≪≫
    O.rationalComparison.app (op (A.chart.obj P))
  exact (cancel_mono e.hom).mp h

#print axioms WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels.annularSheafFrobenius
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.AnnularSheafFrobenius
