/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFiniteIntervalAmplitude

/-!
# Coefficient transformations above finite derived amplitude

For additive functors `F,G : C ⥤ D`, a natural transformation `τ : F ⟶ G`
has the derived transformation `τ.rightDerivedFunctorPlus`. This file
records its cohomology naturality square and proves that its components
vanish above the finite amplitude of either coefficient functor. Bounds on
`F` and `G` refer only to their ordinary right-derived coefficient objects.
-/

@[expose] public section

namespace CategoryTheory.NatTrans

open Limits

universe uC uD vC vD wC wD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

/-- The derived coefficient transformation commutes with the induced cohomology maps of every
bounded-below complex morphism. -/
theorem finiteDerived_homology_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (i : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D i).map (F.rightDerivedFunctorPlus.map f) ≫
        (DerivedCategory.Plus.homologyFunctor D i).map
          (τ.rightDerivedFunctorPlus.app L) =
      (DerivedCategory.Plus.homologyFunctor D i).map
        (τ.rightDerivedFunctorPlus.app K) ≫
          (DerivedCategory.Plus.homologyFunctor D i).map (G.rightDerivedFunctorPlus.map f) := by
  simp only [← Functor.map_comp]
  exact congrArg (DerivedCategory.Plus.homologyFunctor D i).map
    (τ.rightDerivedFunctorPlus.naturality f)

/-- A bound on the source coefficient functor makes every derived
coefficient component zero above the source amplitude. -/
theorem finiteDerived_homology_app_zero_of_source_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b i : ℤ) [K.IsLE b]
    (hi : b + (d : ℤ) < i) :
    (DerivedCategory.Plus.homologyFunctor D i).map (τ.rightDerivedFunctorPlus.app K) = 0 := by
  letI := F.rightDerivedPlus_isLE_of_ordinary_bound_on_plus d hF K b
  have hzero := DerivedCategory.Plus.isZero_homology_of_isLE
    (F.rightDerivedFunctorPlus.obj K) (b + (d : ℤ)) i hi
  exact hzero.eq_of_src _ _

/-- A bound on the target coefficient functor gives the corresponding component vanishing above
the target bound. -/
theorem finiteDerived_homology_app_zero_of_target_bound (d : ℕ)
    (hG : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((G.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b i : ℤ) [K.IsLE b]
    (hi : b + (d : ℤ) < i) :
    (DerivedCategory.Plus.homologyFunctor D i).map (τ.rightDerivedFunctorPlus.app K) = 0 := by
  letI := G.rightDerivedPlus_isLE_of_ordinary_bound_on_plus d hG K b
  have hzero := DerivedCategory.Plus.isZero_homology_of_isLE
    (G.rightDerivedFunctorPlus.obj K) (b + (d : ℤ)) i hi
  exact hzero.eq_of_tgt _ _

/-- With two ordinary coefficient bounds, either vanishing endpoint forces
zero once the degree lies above the smaller available amplitude. -/
theorem finiteDerived_homology_app_zero_of_two_bounds (d e : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (hG : ∀ (p : ℕ), e < p → ∀ A : C, IsZero ((G.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b i : ℤ) [K.IsLE b]
    (hi : b + (min d e : ℕ) < i) :
    (DerivedCategory.Plus.homologyFunctor D i).map (τ.rightDerivedFunctorPlus.app K) = 0 := by
  by_cases hde : d ≤ e
  · apply τ.finiteDerived_homology_app_zero_of_source_bound d hF K b i
    simpa only [Nat.min_eq_left hde] using hi
  · apply τ.finiteDerived_homology_app_zero_of_target_bound e hG K b i
    simpa only [Nat.min_eq_right (by omega : e ≤ d)] using hi

end CategoryTheory.NatTrans
