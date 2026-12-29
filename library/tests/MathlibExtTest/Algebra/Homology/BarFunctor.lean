/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.BarFunctor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# First counit for extension and restriction of scalars

For a homomorphism of commutative rings the unit of extension and restriction
splits the restricted counit on all modules, including torsion modules.
-/

noncomputable section

open CategoryTheory CategoryTheory.BarTotal

universe u

variable {k A : Type u} [CommRing k] [CommRing A] (f : k →+* A)
  (X Y : CochainComplex (ModuleCat A) ℤ) (g : X ⟶ Y)

local instance tensorAdditive : (ModuleCat.extendScalars.{u,u,u} f).Additive :=
  preservesFiniteColimits_le_additiveFunctor _ _ _ (by
    rw [ObjectProperty.preservesFiniteColimits_iff]
    infer_instance)

example : QuasiIso (((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (augmentation X (ModuleCat.extendRestrictScalarsAdj f).counit)) := by
  let a := ModuleCat.extendRestrictScalarsAdj f
  exact quasiIso_first X a.counit _ (Functor.whiskerLeft (ModuleCat.restrictScalars f) a.unit)
    a.right_triangle_components

example : let e := (ModuleCat.extendRestrictScalarsAdj f).counit
    barMap g e ≫ augmentation Y e = augmentation X e ≫ g := by
  intro e
  exact (counit e).naturality g
