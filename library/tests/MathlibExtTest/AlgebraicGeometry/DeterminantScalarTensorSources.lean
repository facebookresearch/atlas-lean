/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DeterminantScalarTensorSources
import Mathlib.Data.ZMod.Basic

/-! The inverse comparisons recover source generators, and dual evaluation works over a quotient. -/

open CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.DeterminantScalarTensorModels
open WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants
open scoped TensorProduct

example {R S : CommRingCat.{0}} (g : R ⟶ S) (r : R) :
    (scalarTensorSources g).unit.inv (g.hom r) = vector g (𝟙_ (ModuleCat R)) r := by
  apply (scalarTensorSources g).unit.toLinearEquiv.symm_apply_eq.mpr
  rw [CategoryTheory.Iso.toLinearEquiv_apply]
  simpa only [one_smul, one_mul] using ((scalarTensorSources g).unit_normalized 1 r).symm

example {R S : CommRingCat.{0}} (g : R ⟶ S) (M N : ModuleCat.{0} R) (s : S) (m : M) (n : N) :
    ((scalarTensorSources g).tensor M N).inv ((s • vector g M m) ⊗ₜ[S] vector g N n) =
      s • vector g (M ⊗ N) (m ⊗ₜ[R] n) := by
  exact ((scalarTensorSources g).tensor M N).toLinearEquiv.symm_apply_eq.mpr
    ((scalarTensorSources g).tensor_normalized M N s m n).symm

private abbrev modFive : CommRingCat.of ℤ ⟶ CommRingCat.of (ZMod 5) :=
  CommRingCat.ofHom (Int.castRingHom (ZMod 5))

example : ((scalarTensorSources modFive).dual (ModuleCat.of ℤ ℤ) inferInstance inferInstance).hom
    ((2 : ZMod 5) • vector modFive (ModuleCat.of ℤ (Module.Dual ℤ ℤ)) LinearMap.id)
    ((3 : ZMod 5) • vector modFive (ModuleCat.of ℤ ℤ) 4) = 4 := by
  calc
    _ = (2 : ZMod 5) * 3 * modFive.hom (4 : ℤ) :=
      (scalarTensorSources modFive).dual_normalized (ModuleCat.of ℤ ℤ) inferInstance inferInstance
        2 3 LinearMap.id 4
    _ = 4 := by decide
