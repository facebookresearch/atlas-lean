/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGPrescribedDifferentialLift

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModuleAcyclicHom
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels MathlibExt.CategoryTheory.DGModuleCochain

universe u

variable {k : Type u} [CommRing k] {C : DGCat k} {M N : RightModule k C}

example (a : DGHom k (-1) M N) (x : Cᵒᵖ) (r : ℤ) :
    component x r r (by omega) (dgDifferential k (-1) a) =
      component x r (r - 1) (by omega) a ≫ (N.toEnrichedFunctor.obj x).d (r - 1) r +
        (M.toEnrichedFunctor.obj x).d r (r + 1) ≫ component x (r + 1) r (by omega) a := by
  rw [component_apply, dgDifferential_v a x r r (r - 1) (r + 1) (by omega) (by omega) rfl]
  simp [component_apply]

-- In degree -1 a prescribed homotopy boundary can be lifted even when it isn't zero.
example {V : RightModule k C} (hM : IsCofibrantModule M) (p : N ⟶ V)
    (hp : IsModuleTrivialFibration p) (a : DGHom k (-1) M V) (b : M ⟶ N)
    (h : dgDifferential k (-1) a = dgComp k (moduleCycle b) (moduleCycle p) rfl) :
    ∃ g : DGHom k (-1) M N, dgComp k g (moduleCycle p) (add_zero (-1)) = a ∧
      dgDifferential k (-1) g = moduleCycle b :=
  lift_with_differential hM p hp a (moduleCycle b)
    ((mem_dgCycles k).mp (DGFunctor.homEquivDGCycles k M N b).property) h
