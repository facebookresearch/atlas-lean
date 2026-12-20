/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExactFunctorDerivedAmplitude
public import MathlibExt.Algebra.Homology.DerivedCategory.IntegralModNineDerivedSingleClass

/-!
# Sharp degree-zero derived amplitude in the integer residue client

The identity functor on integer modules has ordinary-derived dimension zero.
Its derived image of the degree-zero single `ZMod 9` is therefore
bounded above by zero. The class with value `3 mod 9` is nonzero in
degree-zero cohomology, so the same object is not bounded above by minus one.
This is a coefficient-category test, not a geometric dimension assertion.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe w

variable [HasDerivedCategory.{w} (ModuleCat ℤ)] [EnoughInjectives (ModuleCat ℤ)]

/-- The exact identity coefficient functor gives the derived single of
`ZMod 9` upper bound zero without a supplied dimension bound. -/
theorem integralModNineDerivedSingle_isLE_zero :
    ((𝟭 (ModuleCat ℤ)).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor (ModuleCat ℤ) 0).obj
        (ModuleCat.of ℤ (ZMod 9)))).IsLE 0 :=
  (𝟭 (ModuleCat ℤ)).rightDerivedPlus_isLE_of_preservesHomology _ 0

/-- The same derived single is not in upper degree minus one because
its canonical degree-zero class with coefficient value `3 mod 9` is nonzero. -/
theorem integralModNineDerivedSingle_not_isLE_neg_one :
    ¬ ((𝟭 (ModuleCat ℤ)).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor (ModuleCat ℤ) 0).obj
        (ModuleCat.of ℤ (ZMod 9)))).IsLE (-1) := by
  intro h
  letI := h
  have hz := DerivedCategory.Plus.isZero_homology_of_isLE
    ((𝟭 (ModuleCat ℤ)).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor (ModuleCat ℤ) 0).obj
        (ModuleCat.of ℤ (ZMod 9)))) (-1) 0 (by omega)
  have hclass : integralModNineDerivedClass = 0 := hz.eq_of_tgt _ _
  exact integralModNineDerivedClass_ne_zero hclass

/-- Every positive-degree cohomology object of the same derived single
vanishes; the nonzero degree-zero class fixes the boundary sharply. -/
theorem integralModNineDerivedSingle_positive_homology_isZero (i : ℤ) (hi : 0 < i) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat ℤ) i).obj
      ((𝟭 (ModuleCat ℤ)).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (ModuleCat ℤ) 0).obj
          (ModuleCat.of ℤ (ZMod 9))))) := by
  letI := integralModNineDerivedSingle_isLE_zero
  exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 i hi

end CategoryTheory.Functor
