/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExactLeftTotalDerivedAdjunction
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Limits preserved by a total right-derived functor

An exact left adjoint gives an adjunction on the full derived categories. Its
computed right functor therefore preserves limits of every diagram size. In
particular, mapping an existing product cone gives its universal property in
the target derived category.
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Limits

universe uC uD vC vD wC wD wGD uJ vJ

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  [IsGrothendieckAbelian.{wGD} D]
  {L : C ⥤ D} {G : D ⥤ C} [L.Additive] [G.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

local notation "RG" =>
  (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso D (ComplexShape.up ℤ))

/-- The total right derivation preserves limits of the specified diagram size.

The constructed derived adjunction supplies this limit-preservation dictionary.
-/
theorem Adjunction.totalRightDerived_preservesLimitsOfSize (h : L ⊣ G) :
    PreservesLimitsOfSize.{vJ, uJ} RG :=
  h.totalRightDerivedOfExactLeft.rightAdjoint_preservesLimits

/-- Mapping an existing limit cone through the total right derivation gives a limit cone. -/
theorem Adjunction.totalRightDerived_map_isLimit (h : L ⊣ G)
    {J : Type uJ} [Category.{vJ} J] {K : J ⥤ DerivedCategory D}
    (c : Cone K) (hc : IsLimit c) : IsLimit (RG.mapCone c) := by
  letI : PreservesLimitsOfSize.{vJ, uJ} RG := h.totalRightDerived_preservesLimitsOfSize
  exact isLimitOfPreserves RG hc

/-- In particular, a product fan maps to a product fan with the mapped projection legs. -/
theorem Adjunction.totalRightDerived_map_productFan_isLimit (h : L ⊣ G)
    {I : Type uJ} {K : I → DerivedCategory D} (p : Fan K) (hp : IsLimit p) :
    IsLimit (RG.mapCone p) := by
  exact h.totalRightDerived_map_isLimit p hp

end CategoryTheory
