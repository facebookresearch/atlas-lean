/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstructibleComplexesConstructibleConstantSheaf

/-!
# Tests for bounded constructibility of the constant sheaf

The constant sheaf placed in a single degree is bounded constructible on any complex
variety, in particular on the point `Spec ℂ` and for the rational constant sheaf.
Both conjuncts are exercised: cohomology vanishes outside a bounded range, and every
complex variety has a finite partition into smooth locally closed subvarieties.
Bounded constructibility of the constant sheaf survives scalar extension.

Sources: A. Dimca, *Sheaves in Topology*, Chapters 2–4; M. de Cataldo and
L. Migliorini, *The decomposition theorem, perverse sheaves and the topology
of algebraic maps*, arXiv:0712.0349, §1.5.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.ConstructibleComplexesConstructibleConstantSheaf

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted

attribute [local instance] HasDerivedCategory.standard

/-- The point `Spec ℂ`, as a scheme over itself. -/
abbrev point : ComplexScheme := Over.mk (𝟙 (Spec (.of ℂ)))

instance : IsComplexVariety point :=
  have : IsReduced point.left := show IsReduced (Spec (.of ℂ)) from inferInstance
  have : IsSeparated point.hom := show IsSeparated (𝟙 (Spec (.of ℂ))) from inferInstance
  have : LocallyOfFiniteType point.hom :=
    show LocallyOfFiniteType (𝟙 (Spec (.of ℂ))) from inferInstance
  have : QuasiCompact point.hom := show QuasiCompact (𝟙 (Spec (.of ℂ))) from inferInstance
  IsComplexVariety.of_isReduced point

/-- The constant sheaf `k_X` placed in degree `n`, in the derived category. -/
abbrev constantComplex (k : Type) [Field k] (X : ComplexScheme) (n : ℤ) :
    CoefficientDerived k (space X) :=
  DerivedCategory.Plus.ι.obj
    ((DerivedCategory.Plus.singleFunctor (CoefficientSheaf k (space X)) n).obj
      ((constantSheaf (Opens.grothendieckTopology (space X)) (ModuleCat.{0} k)).obj
        (ModuleCat.of k k)))

/-- The complex constant sheaf on the point, in degree `2`, is bounded constructible. -/
example : ConstructibleComplexes.boundedConstructible ℂ point (constantComplex ℂ point 2) :=
  constructible_constantSheaf ℂ point 2

/-- The rational constant sheaf in degree `0` is rationally bounded constructible. -/
example (X : ComplexScheme) [IsComplexVariety X] :
    PerverseSheaves.boundedConstructible X
      (DerivedCategory.Plus.ι.obj
        ((DerivedCategory.Plus.singleFunctor (RationalSheaf (space X)) 0).obj
          (rationalConstantSheaf (space X)))) :=
  constructible_constantSheaf ℚ X 0

/-- Cohomology of `ℚ_X[3]` vanishes outside a bounded range of degrees. -/
example (X : ComplexScheme) [IsComplexVariety X] :
    ∃ a b : ℤ, ∀ j : ℤ, j < a ∨ b < j →
      IsZero ((DerivedCategory.homologyFunctor _ j).obj (constantComplex ℚ X (-3))) :=
  (constructible_constantSheaf ℚ X (-3)).1

/-- Every complex variety has a finite partition into smooth locally closed
subvarieties, on whose strata the cohomology of `k_X[n]` is a finite-rank local system. -/
example (k : Type) [Field k] (X : ComplexScheme) [IsComplexVariety X] (n : ℤ) :
    ∃ S : AlgebraicStratification X, ∀ a j,
      ConstructibleComplexes.IsFiniteRankLocalSystem k (space (S.stratum a))
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (spaceMap (S.inclusion a))).obj
          ((DerivedCategory.homologyFunctor _ j).obj (constantComplex k X n))) :=
  (constructible_constantSheaf k X n).2

/-- In particular, every complex variety has an algebraic stratification. -/
example (X : ComplexScheme) [IsComplexVariety X] : Nonempty (AlgebraicStratification X) :=
  let ⟨S, _⟩ := (constructible_constantSheaf ℚ X 0).2
  ⟨S⟩

/-- Scalar extension from `ℚ` to `ℂ` of `ℚ_X[n]` is bounded constructible. -/
example (X : ComplexScheme) [IsComplexVariety X] (n : ℤ) :
    ConstructibleComplexes.boundedConstructible ℂ X
      ((derivedScalarExtension ℚ ℂ (space X)).obj (constantComplex ℚ X n)) :=
  constructible_scalarExtension ℚ ℂ X _ (constructible_constantSheaf ℚ X n)

end MathlibExtTest.AlgebraicGeometry.ConstructibleComplexesConstructibleConstantSheaf
