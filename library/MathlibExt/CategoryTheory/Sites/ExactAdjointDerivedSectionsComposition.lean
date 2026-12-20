/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.UnboundedGlobalSectionsRestriction
public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteDimensionDerivedComposition

/-!
# Exact left adjoints and iterated derived sections on sites

An exact left adjoint to continuous sheaf restriction makes the composition
comparison invertible. The full sections-restriction map is then invertible
exactly when its original sections-to-composite map is invertible. Ordinary
dimension bounds for restriction and sections also give a sum bound on the
derived composite, for inputs with an arbitrary negative tail.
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
  [HasDerivedCategory.{wA} A]
  (f : C ⥤ D) [Functor.IsContinuous.{vA} f J K]
  {L : Sheaf J A ⥤ Sheaf K A} [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- An exact left adjoint makes the restriction/sections composition comparison an iso.

This is the comparison from the total right derivation of the original composite
to the two iterated right derivations. The sections map is retained.
-/
theorem derivedCompositeComparison_isIso_of_exact_left_adjoint
    (h : L ⊣ f.sheafPushforwardContinuous A J K) :
    IsIso (derivedCompositeComparison J K A f) := by
  let R := f.sheafPushforwardContinuous A J K
  let Γ := SmallSiteDerivedSections.globalSections J A
  have hR : ∀ I : CochainComplex (Sheaf K A) ℤ, I.IsKInjective →
      ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).IsKInjective := by
    intro I hI
    letI : I.IsKInjective := hI
    exact h.isKInjective_map_rightAdjoint I
  simpa only [derivedCompositeComparison, derivedCompositeSections, derivedRestriction,
    SmallSiteDerivedSections.totalDerivedSections] using
      Functor.isIso_totalRightDerivedComposition_of_maps_kInjectives R Γ hR

/-- After the composition comparison is earned, the sections map is the
remaining invertibility criterion for the full total-derived restriction map. -/
theorem totalDerivedSectionsRestriction_isIso_iff_of_exact_left_adjoint
    (h : L ⊣ f.sheafPushforwardContinuous A J K) :
    IsIso (totalDerivedSectionsRestriction J K A f) ↔
      IsIso (sectionsToDerivedComposite J K A f) := by
  letI : IsIso (derivedCompositeComparison J K A f) :=
    derivedCompositeComparison_isIso_of_exact_left_adjoint J K A f h
  constructor
  · intro hs
    letI : IsIso (totalDerivedSectionsRestriction J K A f) := hs
    exact IsIso.of_isIso_fac_right
      (rfl : sectionsToDerivedComposite J K A f ≫ derivedCompositeComparison J K A f =
        totalDerivedSectionsRestriction J K A f)
  · intro hs
    letI : IsIso (sectionsToDerivedComposite J K A f) := hs
    change IsIso (sectionsToDerivedComposite J K A f ≫ derivedCompositeComparison J K A f)
    infer_instance

/-- Primitive ordinary bounds for restriction and sections add in the derived composite.

The exact left adjoint supplies K-injective preservation; the two ordinary bounds
are separate hypotheses on the underlying functors.
-/
theorem derivedCompositeSections_isLE_of_two_coefficient_bounds
    [EnoughInjectives (Sheaf J A)] [EnoughInjectives (Sheaf K A)]
    [PreservesFiniteLimits (SmallSiteDerivedSections.globalSections J A)]
    (h : L ⊣ f.sheafPushforwardContinuous A J K) (dR dΓ : ℕ)
    (hR : ∀ p : ℕ, dR < p → ∀ X : Sheaf K A,
      IsZero (((f.sheafPushforwardContinuous A J K).rightDerived p).obj X))
    (hΓ : ∀ p : ℕ, dΓ < p → ∀ X : Sheaf J A,
      IsZero (((SmallSiteDerivedSections.globalSections J A).rightDerived p).obj X))
    (X : DerivedCategory (Sheaf K A)) (b : ℤ) [X.IsLE b] :
    ((derivedCompositeSections J K A f).obj X).IsLE (b + ((dR + dΓ : ℕ) : ℤ)) := by
  simpa only [derivedCompositeSections] using
    Functor.totalRightDerived_comp_isLE_of_exact_left_adjoint
      (f.sheafPushforwardContinuous A J K) (SmallSiteDerivedSections.globalSections J A)
      h dR dΓ hR hΓ X b

end CategoryTheory.SiteRestriction
