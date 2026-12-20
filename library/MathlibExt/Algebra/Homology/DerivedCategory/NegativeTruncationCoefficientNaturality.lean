/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NegativeTruncationCohomologyComparison
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# Coefficient naturality of the negative truncation comparison

A natural transformation between additive coefficient functors induces the
canonical natural transformation between their total right-derived functors.
The maps to the negative-truncation cohomology limits commute with this
transformation and with the termwise coefficient maps followed by the derived units.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F G : C ⥤ D) [F.Additive] [G.Additive] (α : F ⟶ G) (i : ℤ)

local notation "FH" => F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
local notation "GH" => G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
local notation "W" => HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
local notation "RF" => FH.totalRightDerived DerivedCategory.Qh W
local notation "RG" => GH.totalRightDerived DerivedCategory.Qh W
local notation "uF" => FH.totalRightDerivedUnit DerivedCategory.Qh W
local notation "uG" => GH.totalRightDerivedUnit DerivedCategory.Qh W
local notation "αH" => whiskerRight (α.mapHomotopyCategory (ComplexShape.up ℤ))
  (DerivedCategory.Qh : _ ⥤ DerivedCategory D)
local notation "rα" => Functor.rightDerivedNatTrans RF RG uF uG W αH
local notation "H" => DerivedCategory.homologyFunctor D i

/-- The canonical limit comparison commutes with change of coefficient functor. -/
theorem cohomologyToNegativeTruncationLimit_coefficient_naturality
    (K : DerivedCategory C)
    [HasLimit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K)]
    [HasLimit ((G.totalRightDerivedNegativeTruncationHomologyTower i).obj K)] :
    H.map (rα.app K) ≫ G.cohomologyToNegativeTruncationLimit i K =
      F.cohomologyToNegativeTruncationLimit i K ≫
        limMap (whiskerLeft (DerivedCategory.TStructure.t.negativeTruncationTower.obj K)
          (whiskerRight rα H)) := by
  apply limit.hom_ext
  intro n
  simp only [Category.assoc, cohomologyToNegativeTruncationLimit_projection,
    limMap_π, cohomologyToNegativeTruncationLimit_projection_assoc]
  change H.map (rα.app K) ≫
      H.map (RG.map ((DerivedCategory.TStructure.t.truncGEπ (-(n.unop : ℤ))).app K)) =
    H.map (RF.map ((DerivedCategory.TStructure.t.truncGEπ (-(n.unop : ℤ))).app K)) ≫
      H.map (rα.app ((DerivedCategory.TStructure.t.truncGE (-(n.unop : ℤ))).obj K))
  simpa only [Functor.map_comp] using congrArg H.map
    (rα.naturality ((DerivedCategory.TStructure.t.truncGEπ (-(n.unop : ℤ))).app K)).symm

/-- Finite coefficient dimension makes the computed comparison isomorphisms
natural in the coefficient transformation. -/
theorem cohomologyNegativeTruncationLimitIso_coefficient_naturality
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (dF dG : ℕ)
    (hF : ∀ p : ℕ, dF < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (hG : ∀ p : ℕ, dG < p → ∀ A : C, IsZero ((G.rightDerived p).obj A))
    (K : DerivedCategory C)
    [HasLimit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K)]
    [HasLimit ((G.totalRightDerivedNegativeTruncationHomologyTower i).obj K)] :
    H.map (rα.app K) ≫ (G.cohomologyNegativeTruncationLimitIso dG hG K i).hom =
      (F.cohomologyNegativeTruncationLimitIso dF hF K i).hom ≫
        limMap (whiskerLeft (DerivedCategory.TStructure.t.negativeTruncationTower.obj K)
          (whiskerRight rα H)) := by
  simpa only [cohomologyNegativeTruncationLimitIso_hom] using
    F.cohomologyToNegativeTruncationLimit_coefficient_naturality G α i K

/-- Termwise coefficient maps and the total-derived units give the same map
to the target truncation-cohomology limit. -/
theorem cohomologyToNegativeTruncationLimit_coefficient_unit_square
    (A : HomotopyCategory C (ComplexShape.up ℤ))
    [HasLimit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj
      (DerivedCategory.Qh.obj A))]
    [HasLimit ((G.totalRightDerivedNegativeTruncationHomologyTower i).obj
      (DerivedCategory.Qh.obj A))] :
    H.map (uF.app A) ≫ F.cohomologyToNegativeTruncationLimit i (DerivedCategory.Qh.obj A) ≫
        limMap (whiskerLeft (DerivedCategory.TStructure.t.negativeTruncationTower.obj
          (DerivedCategory.Qh.obj A)) (whiskerRight rα H)) =
      H.map (αH.app A) ≫ H.map (uG.app A) ≫
        G.cohomologyToNegativeTruncationLimit i (DerivedCategory.Qh.obj A) := by
  calc
    _ = H.map (uF.app A) ≫ (H.map (rα.app (DerivedCategory.Qh.obj A)) ≫
        G.cohomologyToNegativeTruncationLimit i (DerivedCategory.Qh.obj A)) := by
      rw [← F.cohomologyToNegativeTruncationLimit_coefficient_naturality G α i
        (DerivedCategory.Qh.obj A)]
    _ = H.map (uF.app A ≫ rα.app (DerivedCategory.Qh.obj A)) ≫
        G.cohomologyToNegativeTruncationLimit i (DerivedCategory.Qh.obj A) := by
      rw [Functor.map_comp, Category.assoc]
    _ = H.map (αH.app A ≫ uG.app A) ≫
        G.cohomologyToNegativeTruncationLimit i (DerivedCategory.Qh.obj A) := by
      rw [Functor.rightDerivedNatTrans_app RF RG uF uG W αH A]
    _ = H.map (αH.app A) ≫ H.map (uG.app A) ≫
        G.cohomologyToNegativeTruncationLimit i (DerivedCategory.Qh.obj A) := by
      rw [Functor.map_comp, Category.assoc]

end CategoryTheory.Functor
