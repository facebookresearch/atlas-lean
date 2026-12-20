/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteDimensionLowerTruncationComparison

/-!
# Natural finite lower truncation of derived cohomology

With ordinary coefficient dimension at most `d`, degree `i` of the bounded-below right-derived
functor depends only on the truncation
`τ≥(i-d) K`. The comparison is the cohomology map of the truncation
projection. Its inverse is constructed from the componentwise isomorphism
proved using the discarded-piece amplitude, and it is natural in `K`.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The projection onto the finite lower truncation, read in
degree `i` by the bounded-below right-derived functor. -/
noncomputable def finiteDimensionHighTruncationMap (d : ℕ) (i : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D i ⟶
      DerivedCategory.Plus.TStructure.t.truncGE (i-(d : ℤ)) ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D i where
  app K := (DerivedCategory.Plus.homologyFunctor D i).map
    (F.rightDerivedFunctorPlus.map
      ((DerivedCategory.Plus.TStructure.t.truncGEπ (i-(d : ℤ))).app K))
  naturality {K L} f := by
    simp only [Functor.comp_map, ← Functor.map_comp]
    exact congrArg (fun q => (DerivedCategory.Plus.homologyFunctor D i).map
      (F.rightDerivedFunctorPlus.map q))
      ((DerivedCategory.Plus.TStructure.t.truncGEπ (i-(d : ℤ))).naturality f)

/-- Primitive ordinary coefficient vanishing earns invertibility of every
comparison component; no comparison ISO is supplied by the caller. -/
instance finiteDimensionHighTruncationMap_app_isIso (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (i : ℤ) (K : DerivedCategory.Plus C) :
    IsIso ((F.finiteDimensionHighTruncationMap d i).app K) := by
  have h := F.isIso_rightDerivedPlus_truncGEπ_homology_of_ordinary_bound
    d hF K (i-(d : ℤ)-1) i (by omega)
  have hn : (i-(d : ℤ)-1)+1 = i-(d : ℤ) := by omega
  simpa only [finiteDimensionHighTruncationMap, hn] using h

/-- The canonical lower-truncation comparison of derived cohomology
is a natural isomorphism under the primitive coefficient dimension bound. -/
noncomputable def finiteDimensionHighTruncationIso (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A)) (i : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D i ≅
      DerivedCategory.Plus.TStructure.t.truncGE (i-(d : ℤ)) ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D i := by
  refine NatIso.ofComponents (fun K => ?_) ?_
  · letI := F.finiteDimensionHighTruncationMap_app_isIso d hF i K
    exact asIso ((F.finiteDimensionHighTruncationMap d i).app K)
  · exact fun f => (F.finiteDimensionHighTruncationMap d i).naturality f

/-- The forward comparison retains exactly the lower-truncation
projection as its map, with no sign or coefficient replacement. -/
theorem finiteDimensionHighTruncationIso_hom_app (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (i : ℤ) (K : DerivedCategory.Plus C) :
    (F.finiteDimensionHighTruncationIso d hF i).hom.app K =
      (DerivedCategory.Plus.homologyFunctor D i).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.TStructure.t.truncGEπ (i-(d : ℤ))).app K)) := rfl

end CategoryTheory.Functor
