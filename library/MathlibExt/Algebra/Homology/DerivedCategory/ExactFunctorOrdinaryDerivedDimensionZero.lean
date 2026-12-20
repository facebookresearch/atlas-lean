/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Zero ordinary-derived dimension of an exact coefficient functor

A functor preserving kernels and cokernels sends the positive-degree exact
pieces of an injective resolution to exact short complexes. Thus every ordinary
higher right-derived coefficient object is zero. This supplies a primitive dimension-zero input;
it does not assume a bound on the derived image
of an arbitrary complex or any geometric cohomological-dimension assertion.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- Preservation of the short-complex homology data sends the positive-degree injective-resolution
pieces to exact pieces. -/
theorem injectiveResolution_map_exactAt_succ_of_preservesHomology
    (A : C) (n : ℕ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (injectiveResolution A).cocomplex).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  simpa only [ShortComplex.map, Functor.mapHomologicalComplex_obj_d] using
    ((injectiveResolution A).exact_succ n).map F

/-- An exact coefficient functor has no positive ordinary right-derived
objects, computed through the chosen injective-resolution comparison. -/
theorem isZero_rightDerived_succ_of_preservesHomology (A : C) (n : ℕ) :
    IsZero ((F.rightDerived (n+1)).obj A) := by
  have h := F.injectiveResolution_map_exactAt_succ_of_preservesHomology A n
  have hz := h.isZero_homology
  exact hz.of_iso ((injectiveResolution A).isoRightDerivedObj F (n+1))

/-- The primitive ordinary-derived dimension bound is zero for an exact
coefficient functor; the index condition refers only to coefficient objects. -/
theorem ordinaryDerived_dimensionZero_of_preservesHomology :
    ∀ (p : ℕ), 0 < p → ∀ A : C, IsZero ((F.rightDerived p).obj A) := by
  intro p hp A
  cases p with
  | zero => omega
  | succ n => exact F.isZero_rightDerived_succ_of_preservesHomology A n

end CategoryTheory.Functor
