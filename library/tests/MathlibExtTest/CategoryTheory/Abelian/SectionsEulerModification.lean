/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.SectionsEulerModification

open CategoryTheory CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {k : Type v} [Field k] (F : C ⥤ ModuleCat.{v} k) [F.Additive] [PreservesFiniteLimits F]

noncomputable example {K A J : C} (i : K ⟶ A) [Mono i] (j : A ⟶ J) [Mono j] [Injective J] :
    (F.rightDerived 1).obj K ≅ cokernel (F.map (cokernel.π (i ≫ j))) :=
  F.rightDerivedOneIsoCokernel (i ≫ j)

-- A quotient with no sections contributes zero.
example {K A J : C} (i : K ⟶ A) [Mono i] (j : A ⟶ J) [Mono j] [Injective J]
    (hq : Epi (F.map (cokernelCompShortComplex i j).g))
    [Module.Finite k ((F.rightDerived 0).obj A)] [Module.Finite k ((F.rightDerived 1).obj A)]
    [Subsingleton (F.obj (cokernel i))] :
    (Module.finrank k ((F.rightDerived 0).obj A) : ℤ) -
        Module.finrank k ((F.rightDerived 1).obj A) =
      (Module.finrank k ((F.rightDerived 0).obj K) : ℤ) -
        Module.finrank k ((F.rightDerived 1).obj K) := by
  have h : Module.finrank k (F.obj (cokernel i)) = 0 := Module.finrank_zero_of_subsingleton
  rw [F.finrank_rightDerived_sub_of_epi i j hq, h]
  simp
