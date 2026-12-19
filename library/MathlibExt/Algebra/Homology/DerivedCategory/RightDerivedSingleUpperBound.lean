/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# A finite ordinary-derived bound on a single object

Let `F : C ⥤ D` be an additive functor between abelian categories, with enough
injectives in `C`. A bound `d : ℕ` on the ordinary right-derived functors means
that `(F.rightDerived p).obj A` is zero for every coefficient object `A` and every
`p > d`. This file converts that coefficient condition into the upper bound `d`
for the bounded-below derived functor on a degree-zero single object.
The coefficient bound is an explicit parameter.
-/

@[expose] public section

namespace CategoryTheory.Functor

universe uC uD vC vD wC wD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- An explicit upper bound on all ordinary right-derived coefficient objects
bounds the cohomology of the derived image of a degree-zero single. -/
theorem isZero_rightDerivedPlus_single_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (A : C) (i : ℤ) (hi : (d : ℤ) < i) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A))) := by
  have hi₀ : 0 ≤ i := by omega
  have hi_nat : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi₀
  have hp : d < i.toNat := by omega
  have h := (hF i.toNat hp A).of_iso
    ((F.rightDerivedFunctorPlusSingleIso i.toNat).app A)
  simpa only [hi_nat] using h

/-- The same primitive coefficient vanishing gives the upper t-structure bound
for the derived image of a single object. -/
theorem rightDerivedPlus_single_isLE_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A)) (A : C) :
    (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A)).IsLE
      (d : ℤ) := by
  rw [← DerivedCategory.Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
  intro i hi
  exact F.isZero_rightDerivedPlus_single_of_ordinary_bound d hF A i hi

/-- The ordinary coefficient bound shifts by the degree of the input single,
using the single-family and derived-functor shift isomorphisms. -/
theorem rightDerivedPlus_single_degree_isLE_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (A : C) (b : ℤ) :
    (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C b).obj A)).IsLE
      (b + (d : ℤ)) := by
  let e : ((DerivedCategory.Plus.singleFunctor C 0).obj A)⟦-b⟧ ≅
      (DerivedCategory.Plus.singleFunctor C b).obj A :=
    ((DerivedCategory.Plus.singleFunctors C).shiftIso (-b) b 0 (by omega)).app A
  let q : (F.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj A))⟦-b⟧ ≅
      F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C b).obj A) :=
    ((F.rightDerivedFunctorPlus.commShiftIso (-b)).app _).symm ≪≫
      F.rightDerivedFunctorPlus.mapIso e
  letI := F.rightDerivedPlus_single_isLE_of_ordinary_bound d hF A
  letI := DerivedCategory.Plus.TStructure.t.isLE_shift
    (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A))
    (d : ℤ) (-b) (b + (d : ℤ)) (by omega)
  exact DerivedCategory.Plus.TStructure.t.isLE_of_iso q _

end CategoryTheory.Functor
