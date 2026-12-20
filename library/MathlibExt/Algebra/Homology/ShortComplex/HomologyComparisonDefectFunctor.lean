/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefect

/-!
# Defect functors for right exact coefficients

Finite-colimit preservation supplies every local homology cokernel required by
the comparison. The kernel and cokernel defects then form functors on the
category of short complexes, with their actual inclusion and projection maps.
Their zero-map laws come from the original row maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.HomologyComparisonDefect

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

/-- A right exact coefficient functor has a native kernel-defect functor on rows. -/
def kernelFunctor : ShortComplex C ⥤ D where
  obj S := kernelObj F S
  map φ := mapKernel F φ
  map_id _ := mapKernel_id F
  map_comp φ ρ := mapKernel_comp F φ ρ

/-- A right exact coefficient functor has a native cokernel-defect functor on rows. -/
def cokernelFunctor : ShortComplex C ⥤ D where
  obj S := cokernelObj F S
  map φ := mapCokernel F φ
  map_id _ := mapCokernel_id F
  map_comp φ ρ := mapCokernel_comp F φ ρ

/-- The kernel functor maps a row morphism by the original comparison square. -/
@[simp]
lemma kernelFunctor_map {S T : ShortComplex C} (φ : S ⟶ T) :
    (kernelFunctor F).map φ = mapKernel F φ := rfl

/-- The cokernel functor maps a row morphism by that same original square. -/
@[simp]
lemma cokernelFunctor_map {S T : ShortComplex C} (φ : S ⟶ T) :
    (cokernelFunctor F).map φ = mapCokernel F φ := rfl

/-- Kernel inclusion is natural into mapped original homology. -/
def kernelInclusion : kernelFunctor F ⟶ ShortComplex.homologyFunctor C ⋙ F where
  app S := kernel.ι (homologyCokernelComparison S F)
  naturality φ := mapKernel_ι F φ

/-- Cokernel projection is natural from homology of the mapped short complex. -/
def cokernelProjection :
    F.mapShortComplex ⋙ ShortComplex.homologyFunctor D ⟶ cokernelFunctor F where
  app S := cokernel.π (homologyCokernelComparison S F)
  naturality φ := (π_mapCokernel F φ).symm

/-- The row kernel-defect functor preserves zero morphisms. -/
instance kernelFunctor_preservesZero : (kernelFunctor F).PreservesZeroMorphisms where
  map_zero := by
    intro S T
    exact mapKernel_zero F

/-- The row cokernel-defect functor preserves zero morphisms. -/
instance cokernelFunctor_preservesZero : (cokernelFunctor F).PreservesZeroMorphisms where
  map_zero := by
    intro S T
    exact mapCokernel_zero F

end CategoryTheory.ShortComplex.HomologyComparisonDefect
