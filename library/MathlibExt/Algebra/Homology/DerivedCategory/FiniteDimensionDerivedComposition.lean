/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveTotalDerivedComposition
public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedFiniteDimensionAmplitude
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Addition of finite cohomological-dimension bounds under derived composition

The first coefficient functor takes K-injective complexes to K-injective complexes,
so the total right derivation of the composite agrees with the iterated right
derivations. Applying the two ordinary coefficient bounds successively gives the
sum bound. Inputs may have an unbounded negative tail.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD uE vC vD vE wC wD wE wGC wGD

variable {C : Type uC} {D : Type uD} {E : Type uE}
  [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D] [HasDerivedCategory.{wE} E]
  [IsGrothendieckAbelian.{wGC} C] [IsGrothendieckAbelian.{wGD} D]
  (F : C ⥤ D) [F.Additive]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
local notation "RG" =>
  (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso D (ComplexShape.up ℤ))
local notation "RFG" =>
  ((F ⋙ G).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- The sum of the two ordinary coefficient bounds controls the derived composite.

For a derived object `K` with cohomology at most `b`, the resulting upper bound is
`b + dF + dG`. The hypothesis on images of K-injective complexes is used only to
earn the canonical composition isomorphism.
-/
theorem totalRightDerived_comp_isLE_of_coefficient_bounds
    [PreservesFiniteLimits F]
    (dF dG : ℕ)
    (hF : ∀ p : ℕ, dF < p → ∀ X : C, IsZero ((F.rightDerived p).obj X))
    (hG : ∀ p : ℕ, dG < p → ∀ X : D, IsZero ((G.rightDerived p).obj X))
    (hKI : ∀ I : CochainComplex C ℤ, I.IsKInjective →
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).IsKInjective)
    (K : DerivedCategory C) (b : ℤ) [K.IsLE b] :
    (RFG.obj K).IsLE (b + ((dF + dG : ℕ) : ℤ)) := by
  let c := ComplexShape.up ℤ
  let QC := DerivedCategory.Qh (C := C)
  let QD := DerivedCategory.Qh (C := D)
  let QE := DerivedCategory.Qh (C := E)
  let WC := HomotopyCategory.quasiIso C c
  let WD := HomotopyCategory.quasiIso D c
  let FF := F.mapHomotopyCategory c ⋙ QD
  let GG := G.mapHomotopyCategory c ⋙ QE
  let HH := (F ⋙ G).mapHomotopyCategory c ⋙ QE
  let τ := natTransOfIsRightDerivedFunctorComp
    (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) c) QC QD QE WC
    (FF.totalRightDerivedUnit QC WC) (GG.totalRightDerivedUnit QD WD)
    (HH.totalRightDerivedUnit QC WC)
  letI : IsIso τ := isIso_totalRightDerivedComposition_of_maps_kInjectives F G hKI
  letI : (RF.obj K).IsLE (b + (dF : ℤ)) :=
    totalRightDerived_isLE_of_unbounded_coefficient_bound F dF hF K b
  letI : (RG.obj (RF.obj K)).IsLE (b + (dF : ℤ) + (dG : ℤ)) :=
    totalRightDerived_isLE_of_unbounded_coefficient_bound G dG hG (RF.obj K) (b + dF)
  have h := DerivedCategory.TStructure.t.isLE_of_iso
    (asIso (τ.app K)).symm (b + (dF : ℤ) + (dG : ℤ))
  simpa only [Int.natCast_add, add_assoc] using h

/-- An exact left adjoint earns the K-injective preservation needed for the sum bound. -/
theorem totalRightDerived_comp_isLE_of_exact_left_adjoint
    {L : D ⥤ C} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (h : L ⊣ F) (dF dG : ℕ)
    (hF : ∀ p : ℕ, dF < p → ∀ X : C, IsZero ((F.rightDerived p).obj X))
    (hG : ∀ p : ℕ, dG < p → ∀ X : D, IsZero ((G.rightDerived p).obj X))
    (K : DerivedCategory C) (b : ℤ) [K.IsLE b] :
    (RFG.obj K).IsLE (b + ((dF + dG : ℕ) : ℤ)) := by
  letI : PreservesLimitsOfSize.{0, 0} F := h.rightAdjoint_preservesLimits
  letI : PreservesFiniteLimits F := by infer_instance
  apply totalRightDerived_comp_isLE_of_coefficient_bounds F G dF dG hF hG
  intro I hI
  letI : I.IsKInjective := hI
  exact h.isKInjective_map_rightAdjoint I

end CategoryTheory.Functor
