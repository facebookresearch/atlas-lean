/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteDerivedAmplitudeShiftAndZeroMaps
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Finite amplitude on canonical upper truncations

An explicit ordinary-derived coefficient bound `d` gives upper bound `b+d` on
`R⁺F(τ≤b K)`. The inclusion into `K` and the maps between these truncations are
the truncation morphisms. Their induced cohomology maps vanish
above the bound. The shifted truncation statements retain the cohomological
shift sign and remain on the bounded-below derived category.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The canonical upper truncation has derived upper bound `b+d`, for every bounded-below input. -/
theorem rightDerivedPlus_truncLE_isLE_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b : ℤ) :
    (F.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.TStructure.t.truncLE b).obj K)).IsLE (b + (d : ℤ)) :=
  F.rightDerivedPlus_isLE_of_ordinary_bound_on_plus d hF _ b

/-- Above `b+d`, the derived image of the upper-truncation inclusion
has zero induced cohomology map. -/
theorem rightDerivedPlus_truncLEι_homology_zero_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b i : ℤ) (hi : b + (d : ℤ) < i) :
    (DerivedCategory.Plus.homologyFunctor D i).map
      (F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.TStructure.t.truncLEι b).app K)) = 0 :=
  F.rightDerivedPlus_homology_map_zero_of_source_bound d hF _ b i hi

/-- Any map between upper truncations induces the zero cohomology
map above their common finite derived amplitude. -/
theorem rightDerivedPlus_truncLE_map_homology_zero_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (b i : ℤ)
    (hi : b + (d : ℤ) < i) :
    (DerivedCategory.Plus.homologyFunctor D i).map
      (F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.TStructure.t.truncLE b).map f)) = 0 :=
  F.rightDerivedPlus_homology_map_zero_of_source_bound d hF _ b i hi

/-- The derived upper-truncation inclusion keeps its naturality square
for every bounded-below complex morphism. -/
theorem rightDerivedPlus_truncLEι_homology_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (b i : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D i).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.TStructure.t.truncLE b).map f)) ≫
      (DerivedCategory.Plus.homologyFunctor D i).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.TStructure.t.truncLEι b).app L)) =
      (DerivedCategory.Plus.homologyFunctor D i).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.TStructure.t.truncLEι b).app K)) ≫
      (DerivedCategory.Plus.homologyFunctor D i).map (F.rightDerivedFunctorPlus.map f) := by
  simp only [← Functor.map_comp]
  exact congrArg (fun q => (DerivedCategory.Plus.homologyFunctor D i).map
    (F.rightDerivedFunctorPlus.map q))
    ((DerivedCategory.Plus.TStructure.t.truncLEι b).naturality f)

/-- A shifted upper truncation has the predicted upper amplitude `b+d-s`;
the input is the shifted upper truncation. -/
theorem rightDerivedPlus_shift_truncLE_isLE_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b s : ℤ) :
    (F.rightDerivedFunctorPlus.obj
      (((DerivedCategory.Plus.TStructure.t.truncLE b).obj K)⟦s⟧)).IsLE
        (b + (d : ℤ) - s) :=
  F.rightDerivedPlus_shift_isLE_of_ordinary_bound d hF _ b s

end CategoryTheory.Functor
