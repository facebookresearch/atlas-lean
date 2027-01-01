/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Additive functors and concrete sequential lim-one

An additive functor preserving countable products and cokernels commutes with
the concrete cokernel model of sequential lim-one. The comparison commutes with
the quotient from the product, compared by `sequentialProductFunctorIso`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Limits

universe v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable [HasCountableProducts C] [HasCountableProducts D]
variable (F : C ⥤ D) [PreservesLimitsOfShape (Discrete ℕ) F]
variable [Preadditive C] [Preadditive D] [F.Additive]
variable [HasCokernels C] [HasCokernels D] [PreservesColimitsOfShape WalkingParallelPair F]

/-- The concrete sequential lim-one comparison for an additive functor preserving
countable products and cokernels. -/
def sequentialLimOnePostcompIso (A : ℕᵒᵖ ⥤ C) :
    F.obj (sequentialLimOne A) ≅ sequentialLimOne (A ⋙ F) :=
  PreservesCokernel.iso F (sequentialDifference A) ≪≫
    cokernel.mapIso (F.map (sequentialDifference A)) (sequentialDifference (A ⋙ F))
      (sequentialProductFunctorIso F A) (sequentialProductFunctorIso F A)
      (sequentialProductFunctorIso_difference F A)

/-- The comparison on sequential lim-one commutes with the original cokernel projection. -/
@[reassoc]
theorem map_sequentialLimOneπ_postcompIso_hom (A : ℕᵒᵖ ⥤ C) :
    F.map (sequentialLimOneπ A) ≫ (sequentialLimOnePostcompIso F A).hom =
      (sequentialProductFunctorIso F A).hom ≫ sequentialLimOneπ (A ⋙ F) := by
  let a := sequentialDifference A
  let b := sequentialDifference (A ⋙ F)
  let e := sequentialProductFunctorIso F A
  let u : F.obj (cokernel a) ≅ cokernel (F.map a) := PreservesCokernel.iso F a
  let w : cokernel (F.map a) ≅ cokernel b :=
    cokernel.mapIso (F.map a) b e e (sequentialProductFunctorIso_difference F A)
  change F.map (cokernel.π a) ≫ (u.hom ≫ w.hom) = e.hom ≫ cokernel.π b
  have hu : F.map (cokernel.π a) ≫ u.hom = cokernel.π (F.map a) :=
    PreservesCokernel.π_iso_hom F a
  have hw : cokernel.π (F.map a) ≫ w.hom = e.hom ≫ cokernel.π b := by
    dsimp only [w, cokernel.mapIso, cokernel.map]
    exact cokernel.π_desc _ _ _
  exact (Category.assoc (F.map (cokernel.π a)) u.hom w.hom).symm.trans
    ((congrArg (fun g : F.obj (sequentialProduct A) ⟶ cokernel (F.map a) => g ≫ w.hom) hu).trans hw)

end CategoryTheory.Limits
