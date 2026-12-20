/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFiniteIntervalAmplitude

/-!
# Shifts and vanishing maps above finite derived amplitude

Under the ordinary-derived coefficient bound `d`, the upper bound `b` on a
bounded-below input becomes `b+d` after right derivation. A shift by `s` changes
this to `b+d-s`. The cohomology maps above this range vanish as morphisms,
including the maps induced by a morphism between two bounded-below complexes.
The maps are induced by morphisms of bounded-below complexes.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- Shifting an upper-bounded input changes its derived upper bound by the
same cohomological shift, with the sign determined by the t-structure. -/
theorem rightDerivedPlus_shift_isLE_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b s : ℤ) [K.IsLE b] :
    (F.rightDerivedFunctorPlus.obj (K⟦s⟧)).IsLE (b + (d : ℤ) - s) := by
  letI hshift : (K⟦s⟧).IsLE (b-s) :=
    DerivedCategory.Plus.TStructure.t.isLE_shift K b s (b-s) (by omega)
  have h := F.rightDerivedPlus_isLE_of_ordinary_bound_on_plus d hF (K⟦s⟧) (b-s)
  convert h using 1 <;> omega

/-- The derived-image shift has the same upper bound as the shifted
input, via the commutation isomorphism. -/
theorem rightDerivedPlus_output_shift_isLE_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b s : ℤ) [K.IsLE b] :
    ((F.rightDerivedFunctorPlus.obj K)⟦s⟧).IsLE (b + (d : ℤ) - s) := by
  letI := F.rightDerivedPlus_isLE_of_ordinary_bound_on_plus d hF K b
  exact DerivedCategory.Plus.TStructure.t.isLE_shift _ (b + (d : ℤ)) s
    (b + (d : ℤ) - s) (by omega)

/-- Every cohomology map whose source is above the finite derived amplitude
is the zero morphism, for the map induced by `f`. -/
theorem rightDerivedPlus_homology_map_zero_of_source_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (b i : ℤ) [K.IsLE b]
    (hi : b + (d : ℤ) < i) :
    (DerivedCategory.Plus.homologyFunctor D i).map (F.rightDerivedFunctorPlus.map f) = 0 := by
  letI := F.rightDerivedPlus_isLE_of_ordinary_bound_on_plus d hF K b
  have hzero := DerivedCategory.Plus.isZero_homology_of_isLE
    (F.rightDerivedFunctorPlus.obj K) (b + (d : ℤ)) i hi
  exact hzero.eq_of_src _ _

/-- The corresponding target-bound version applies to every induced
cohomology map into a target above its finite derived amplitude. -/
theorem rightDerivedPlus_homology_map_zero_of_target_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (b i : ℤ) [L.IsLE b]
    (hi : b + (d : ℤ) < i) :
    (DerivedCategory.Plus.homologyFunctor D i).map (F.rightDerivedFunctorPlus.map f) = 0 := by
  letI := F.rightDerivedPlus_isLE_of_ordinary_bound_on_plus d hF L b
  have hzero := DerivedCategory.Plus.isZero_homology_of_isLE
    (F.rightDerivedFunctorPlus.obj L) (b + (d : ℤ)) i hi
  exact hzero.eq_of_tgt _ _

end CategoryTheory.Functor
