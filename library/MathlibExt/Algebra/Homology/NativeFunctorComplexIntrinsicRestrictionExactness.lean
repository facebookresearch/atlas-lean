/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexExactAssembly
public import MathlibExt.Algebra.Homology.PointwiseRestrictionHomologyReflection

/-!
# Original object coverage reflects intrinsic assembled exactness

Native precomposition is the actual index change of the complex
family. Surjectivity of its object map reflects original sequence
exactness through the existing pointwise criterion and actual
assembly. No index equivalence or expected exactness result is given.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK vK uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {K : Type uK} [Category.{vK} K]
  {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  (L : K ⥤ J) (S : ShortComplex (J ⥤ HomologicalComplex D c))

local notation "P" => (Functor.whiskeringLeft K J (HomologicalComplex D c)).obj L

/-- Actual surjective object coverage reflects original intrinsic assembled exactness. -/
theorem ofFunctorShortComplex_restriction_exact_iff
    (hL : Function.Surjective L.obj) :
    ((S.map P).map functorToComplexOfFunctors).Exact ↔
      (S.map functorToComplexOfFunctors).Exact := by
  rw [ofFunctorShortComplex_exact_iff, ofFunctorShortComplex_exact_iff]
  exact ShortComplex.exact_restriction_iff L hL S

/-- Original intrinsic assembled exactness survives actual object restriction. -/
theorem ofFunctorShortComplex_restriction_exact
    (hS : (S.map functorToComplexOfFunctors).Exact) :
    ((S.map P).map functorToComplexOfFunctors).Exact := by
  rw [ofFunctorShortComplex_exact_iff] at hS ⊢
  apply (ShortComplex.exact_iff_evaluations _).mpr
  intro k
  simpa only [] using (ShortComplex.exact_iff_evaluations S).mp hS (L.obj k)

/-- Actual surjective object coverage reflects a failure of intrinsic assembled exactness. -/
theorem ofFunctorShortComplex_restriction_not_exact_iff
    (hL : Function.Surjective L.obj) :
    ¬ ((S.map P).map functorToComplexOfFunctors).Exact ↔
      ¬ (S.map functorToComplexOfFunctors).Exact :=
  not_congr (ofFunctorShortComplex_restriction_exact_iff L S hL)

/-- An actually exact restricted assembly reflects exactness under original object coverage. -/
theorem ofFunctorShortComplex_exact_of_surjective_restriction
    (hL : Function.Surjective L.obj)
    (hS : ((S.map P).map functorToComplexOfFunctors).Exact) :
    (S.map functorToComplexOfFunctors).Exact :=
  (ofFunctorShortComplex_restriction_exact_iff L S hL).mp hS

end HomologicalComplex
