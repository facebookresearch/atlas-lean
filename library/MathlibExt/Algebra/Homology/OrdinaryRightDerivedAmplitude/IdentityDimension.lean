/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.UpperBound
public import Mathlib.Algebra.Homology.Additive

/-!
# Ordinary dimension zero for identity coefficients

The actual injective resolution computes the identity functor's ordinary
right-derived objects, and its positive cohomology vanishes. This gives a
native dimension-zero input for coefficient-sequence dimension bounds.
If all objects of the source category are injective, the same conclusion
holds for every additive coefficient functor by the native injective-object
acyclicity theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex

universe u v u' v'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]

/-- The identity coefficient functor has ordinary right-derived dimension zero. -/
lemma identity_hasOrdinaryRightDerivedDimensionLE_zero :
    (𝟭 C).HasOrdinaryRightDerivedDimensionLE 0 := by
  intro X p hp
  cases p with
  | zero => omega
  | succ p =>
    let I : InjectiveResolution X := Classical.choice (HasInjectiveResolution.out (Z := X))
    let e : ((𝟭 C).rightDerived (p + 1)).obj X ≅ I.cocomplex.homology (p + 1) :=
      I.isoRightDerivedObj (𝟭 C) (p + 1) ≪≫
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) (p + 1)).mapIso
          ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℕ)).app I.cocomplex)
    exact (I.cocomplex_exactAt_succ p).isZero_homology.of_iso e

variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- When all source objects are injective, every additive coefficient
functor has ordinary right-derived dimension zero. -/
lemma hasOrdinaryRightDerivedDimensionLE_zero_of_all_injective
    [∀ X : C, Injective X] (F : C ⥤ D) [F.Additive] :
    F.HasOrdinaryRightDerivedDimensionLE 0 := by
  intro X p hp
  cases p with
  | zero => omega
  | succ p => exact F.isZero_rightDerived_obj_injective_succ p X

end CategoryTheory.Functor
