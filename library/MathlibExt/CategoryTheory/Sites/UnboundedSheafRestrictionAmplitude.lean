/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ContinuousSheafRestriction
public import MathlibExt.CategoryTheory.Sites.BoundedTotalDerivedSections
public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedFiniteDimensionAmplitude

/-!
# Ordinary sheaf cohomological dimension and unbounded upper amplitude

Continuous restriction is the precomposition functor on coefficient sheaves.
An ordinary right-derived dimension bound on all such sheaves gives upper amplitude
on the full unbounded derived category. Only the original upper cohomology bound is
used; no negative terms are removed. Two successive derived restrictions admit the
sum of their ordinary bounds. This statement concerns the iterated functors.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SiteRestriction

open Limits

universe uC vC uD vD uA vA wJ wK wA

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (A : Type uA) [Category.{vA} A] [Abelian A]
  [EssentiallySmall.{vA} C] [EssentiallySmall.{vA} D]
  [IsGrothendieckAbelian.{vA} A]
  [HasSheafify ((equivSmallModel.{vA} C).inverse.inducedTopology J) A]
  [HasSheafify ((equivSmallModel.{vA} D).inverse.inducedTopology K) A]
  [HasDerivedCategory.{wJ} (Sheaf J A)] [HasDerivedCategory.{wK} (Sheaf K A)]
  (f : C ⥤ D) [Functor.IsContinuous.{vA} f J K]

/-- The canonical total right-derived functor of the original continuous restriction. -/
abbrev derivedRestriction : DerivedCategory (Sheaf K A) ⥤ DerivedCategory (Sheaf J A) :=
  ((f.sheafPushforwardContinuous A J K).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Sheaf K A) (ComplexShape.up ℤ))

/-- An ordinary dimension bound on sheaves gives upper amplitude with no lower input bound. -/
theorem derivedRestriction_isLE (d : ℕ)
    (hd : ∀ (p : ℕ), d < p → ∀ S : Sheaf K A,
      IsZero (((f.sheafPushforwardContinuous A J K).rightDerived p).obj S))
    (X : DerivedCategory (Sheaf K A)) (b : ℤ) [X.IsLE b] :
    ((derivedRestriction J K A f).obj X).IsLE (b + (d : ℤ)) :=
  (f.sheafPushforwardContinuous A J K).totalRightDerived_isLE_of_unbounded_coefficient_bound
    d hd X b

/-- The same ordinary bound kills each derived restriction cohomology object above the bound. -/
theorem isZero_derivedRestriction_homology (d : ℕ)
    (hd : ∀ (p : ℕ), d < p → ∀ S : Sheaf K A,
      IsZero (((f.sheafPushforwardContinuous A J K).rightDerived p).obj S))
    (X : DerivedCategory (Sheaf K A)) (b i : ℤ) [X.IsLE b] (hi : b + (d : ℤ) < i) :
    IsZero ((DerivedCategory.homologyFunctor (Sheaf J A) i).obj
      ((derivedRestriction J K A f).obj X)) :=
  Functor.isZero_totalRightDerived_homology_of_unbounded_coefficient_bound
    (f.sheafPushforwardContinuous A J K) d hd X b i hi

variable [HasDerivedCategory.{wA} A]

/-- Ordinary global-sections cohomological dimension controls the total derived sections. -/
theorem totalDerivedSections_isLE (d : ℕ)
    (hd : ∀ (p : ℕ), d < p → ∀ S : Sheaf J A,
      IsZero (((SmallSiteDerivedSections.globalSections J A).rightDerived p).obj S))
    (X : DerivedCategory (Sheaf J A)) (b : ℤ) [X.IsLE b] :
    ((SmallSiteDerivedSections.totalDerivedSections J A).obj X).IsLE (b + (d : ℤ)) :=
  Functor.totalRightDerived_isLE_of_unbounded_coefficient_bound
    (SmallSiteDerivedSections.globalSections J A) d hd X b

/-- Successive derived restriction and sections have the sum of the ordinary sheaf bounds. -/
theorem restrictedTotalDerivedSections_isLE (d e : ℕ)
    (hd : ∀ (p : ℕ), d < p → ∀ S : Sheaf K A,
      IsZero (((f.sheafPushforwardContinuous A J K).rightDerived p).obj S))
    (he : ∀ (p : ℕ), e < p → ∀ S : Sheaf J A,
      IsZero (((SmallSiteDerivedSections.globalSections J A).rightDerived p).obj S))
    (X : DerivedCategory (Sheaf K A)) (b : ℤ) [X.IsLE b] :
    ((SmallSiteDerivedSections.totalDerivedSections J A).obj
      ((derivedRestriction J K A f).obj X)).IsLE (b + (d : ℤ) + (e : ℤ)) := by
  letI : ((derivedRestriction J K A f).obj X).IsLE (b + (d : ℤ)) :=
    derivedRestriction_isLE J K A f d hd X b
  exact (SmallSiteDerivedSections.globalSections J A).
    totalRightDerived_isLE_of_unbounded_coefficient_bound e he
      ((derivedRestriction J K A f).obj X) (b + (d : ℤ))

end CategoryTheory.SiteRestriction
