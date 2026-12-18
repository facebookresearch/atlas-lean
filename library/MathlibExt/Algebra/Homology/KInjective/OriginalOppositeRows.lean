/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveHomologySplitting
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingOpposite
public import MathlibExt.Algebra.Homology.KInjective.Splitting
public import Mathlib.Algebra.Homology.HomologicalBicomplex

/-!
# K-injectivity of the original opposite-category rows

Projectivity of the original chain homology and boundaries constructs
the original chain splitting. Existing opposite splitting and native
homology-unop comparisons then give K-injectivity of the original
unop row, with no supplied homotopy model or functor exactness premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Native projective boundary and homology data earn K-injectivity of the original unop. -/
theorem isKInjective_unop_of_projective_homology_boundaries (K : ChainComplex Cᵒᵖ ℤ)
    [∀ i, Projective (K.homology i)] [∀ i, Projective (kernel (K.homologyπ i))] :
    K.unop.IsKInjective := by
  haveI : ∀ i, Injective (K.unop.homology i) := fun i =>
    Injective.of_iso (K.homologyUnop i).symm inferInstance
  exact isKInjective_of_splitting K.unop
    (ChainComplex.splittingOfProjectiveHomologyBoundaries K).unop

end CochainComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The same original horizontal row becomes K-injective after unop. -/
theorem isKInjective_horizontalRow_unop
    (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) (q : ℤ)
    [∀ p, Projective (((P.flip).X q).homology p)]
    [∀ p, Projective (kernel (((P.flip).X q).homologyπ p))] :
    ((P.flip).X q).unop.IsKInjective :=
  CochainComplex.isKInjective_unop_of_projective_homology_boundaries _

end HomologicalComplex₂
