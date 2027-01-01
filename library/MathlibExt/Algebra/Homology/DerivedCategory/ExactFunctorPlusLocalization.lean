/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExactFunctorPlus

/-!
# The original homotopy-localization coordinates of an exact functor

The bounded restriction of an exact derived functor has the localization
comparison `mapDerivedCategoryPlusFactorsh`. After the inclusion into the
unbounded derived category, its components and their inverses are those of
the native unbounded comparison at the underlying homotopy complex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The bounded comparison maps to the same native original component. -/
theorem mapDerivedCategoryPlusFactorsh_hom_app (K : HomotopyCategory.Plus C) :
    (DerivedCategory.Plus.ι (C := D)).map
        (F.mapDerivedCategoryPlusFactorsh.hom.app K) =
      F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.Plus.ι C).obj K) :=
  rfl

/-- The inverse bounded comparison has the same original native component. -/
theorem mapDerivedCategoryPlusFactorsh_inv_app (K : HomotopyCategory.Plus C) :
    (DerivedCategory.Plus.ι (C := D)).map
        (F.mapDerivedCategoryPlusFactorsh.inv.app K) =
      F.mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.Plus.ι C).obj K) :=
  rfl

end CategoryTheory.Functor
