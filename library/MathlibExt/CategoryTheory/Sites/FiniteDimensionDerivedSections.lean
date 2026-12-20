/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.BoundedTotalDerivedSections
public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedFiniteAmplitude

/-!
# Conditional finite dimension of derived sections on a small site

A dimension bound `d` on the specified coefficient sheaf category means that
`RᵖΓ(A)` is zero for every sheaf `A` and every `p>d`. Under that explicit
condition, the total derived sections of a bounded-below input with
upper bound `b` are bounded above by `b+d`. The coefficient dimension bound is an explicit
parameter, and the input
belongs to the bounded-below derived category.
-/

@[expose] public section

namespace CategoryTheory.SmallSiteDerivedSections

open Limits

universe uC vC uA vA wS wA

variable {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
  (A : Type uA) [Category.{vA} A] [Abelian A]
  [EssentiallySmall.{vA} C] [IsGrothendieckAbelian.{vA} A]
  [HasSheafify ((equivSmallModel.{vA} C).inverse.inducedTopology J) A]
  [HasDerivedCategory.{wS} (Sheaf J A)] [HasDerivedCategory.{wA} A]

/-- An ordinary sheaf-coefficient dimension bound gives the upper amplitude
of the total derived-sections functor on its bounded-below domain. -/
theorem totalDerivedSections_isLE_of_coefficient_bound (d : ℕ)
    (hΓ : ∀ (p : ℕ), d < p → ∀ B : Sheaf J A,
      IsZero (((globalSections J A).rightDerived p).obj B))
    (K : DerivedCategory.Plus (Sheaf J A)) (b : ℤ) [K.IsLE b] :
    ((totalDerivedSections J A).obj (DerivedCategory.Plus.ι.obj K)).IsLE
      (b + (d : ℤ)) :=
  (globalSections J A).totalRightDerived_isLE_of_ordinary_bound_on_plus d hΓ K b

/-- Above the resulting amplitude, the total hypercohomology object
is zero in the coefficient category. -/
theorem isZero_hypercohomologyTotal_of_coefficient_bound (d : ℕ)
    (hΓ : ∀ (p : ℕ), d < p → ∀ B : Sheaf J A,
      IsZero (((globalSections J A).rightDerived p).obj B))
    (K : DerivedCategory.Plus (Sheaf J A)) (b i : ℤ) [K.IsLE b]
    (hi : b + (d : ℤ) < i) :
    IsZero ((hypercohomologyTotal J A i).obj K) := by
  letI := totalDerivedSections_isLE_of_coefficient_bound J A d hΓ K b
  exact DerivedCategory.isZero_of_isLE _ (b + (d : ℤ)) i hi

/-- The induced total-hypercohomology map vanishes when its source
lies above the stated coefficient dimension amplitude. -/
theorem hypercohomologyTotal_map_zero_of_coefficient_bound (d : ℕ)
    (hΓ : ∀ (p : ℕ), d < p → ∀ B : Sheaf J A,
      IsZero (((globalSections J A).rightDerived p).obj B))
    {K L : DerivedCategory.Plus (Sheaf J A)} (f : K ⟶ L)
    (b i : ℤ) [K.IsLE b] (hi : b + (d : ℤ) < i) :
    (hypercohomologyTotal J A i).map f = 0 :=
  (isZero_hypercohomologyTotal_of_coefficient_bound J A d hΓ K b i hi).eq_of_src _ _

/-- The termwise-sections unit has zero cohomology map into a
total-hypercohomology object above the stated amplitude. -/
theorem termwiseCohomologyUnit_zero_of_coefficient_bound (d : ℕ)
    (hΓ : ∀ (p : ℕ), d < p → ∀ B : Sheaf J A,
      IsZero (((globalSections J A).rightDerived p).obj B))
    (K : CochainComplex.Plus (Sheaf J A)) (b i : ℤ)
    [(DerivedCategory.Plus.Q.obj K).IsLE b] (hi : b + (d : ℤ) < i) :
    termwiseCohomologyUnit J A K i = 0 :=
  (isZero_hypercohomologyTotal_of_coefficient_bound J A d hΓ
    (DerivedCategory.Plus.Q.obj K) b i hi).eq_of_tgt _ _

end CategoryTheory.SmallSiteDerivedSections
