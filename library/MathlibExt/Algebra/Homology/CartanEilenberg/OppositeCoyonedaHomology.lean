/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Projective

-- Authors: @toskua

/-!
# Homology preservation for opposite projective Coyoneda

The opposite of additive Coyoneda at a projective object preserves homology.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The opposite of the functor Hom(X, -), which is `(preadditiveCoyoneda.obj (op X)).op`,
preserves homology when `X` is projective. -/
theorem oppositeCoyoneda_preservesHomology (X : C) (hX : Projective X) :
    (preadditiveCoyoneda.obj (op X)).op.PreservesHomology := by
  let F := preadditiveCoyoneda.obj (op X)
  letI : F.PreservesEpimorphisms :=
    (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj X).mp hX
  letI : F.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels F
  letI : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesHomology F
  letI : PreservesFiniteLimits F.op := preservesFiniteLimits_op F
  letI : PreservesFiniteColimits F.op := preservesFiniteColimits_op F
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels F.op

end CategoryTheory.ProjectiveResolution
