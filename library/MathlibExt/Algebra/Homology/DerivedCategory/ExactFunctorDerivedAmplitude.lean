/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExactFunctorOrdinaryDerivedDimensionZero
public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedFiniteAmplitude

/-!
# Derived upper bounds for exact coefficient functors

For an additive functor preserving kernels and cokernels, positive
ordinary right derivation vanishes. Thus the bounded-below derived
functor preserves an input upper bound `b`. In a Grothendieck source category,
the computed canonical comparison gives the same bound for total right
derivation. No separate coefficient dimension bound is supplied in these results.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- An exact coefficient functor preserves the upper cohomological bound on
its bounded-below right-derived functor. -/
theorem rightDerivedPlus_isLE_of_preservesHomology
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsLE b] :
    (F.rightDerivedFunctorPlus.obj K).IsLE b := by
  simpa only [Nat.cast_zero, add_zero] using
    F.rightDerivedPlus_isLE_of_ordinary_bound_on_plus 0
      F.ordinaryDerived_dimensionZero_of_preservesHomology K b

/-- Positive cohomology above the input upper bound vanishes for right
derivation of an exact coefficient functor. -/
theorem isZero_rightDerivedPlus_homology_of_preservesHomology
    (K : DerivedCategory.Plus C) (b i : ℤ) [K.IsLE b] (hi : b < i) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj
      (F.rightDerivedFunctorPlus.obj K)) := by
  letI := F.rightDerivedPlus_isLE_of_preservesHomology K b
  exact DerivedCategory.Plus.isZero_homology_of_isLE _ b i hi

/-- In a Grothendieck source, the total right-derived functor restricted
to bounded-below inputs also preserves this upper bound. -/
theorem totalRightDerived_isLE_of_preservesHomology [IsGrothendieckAbelian.{w} C]
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsLE b] :
    (((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))).obj
        (DerivedCategory.Plus.ι.obj K)).IsLE b := by
  simpa only [Nat.cast_zero, add_zero] using
    F.totalRightDerived_isLE_of_ordinary_bound_on_plus 0
      F.ordinaryDerived_dimensionZero_of_preservesHomology K b

end CategoryTheory.Functor
