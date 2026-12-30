/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGModuleHomogeneousMaps

/-!
# Tests for homogeneous maps of DG modules in coordinates

A homogeneous map is recovered from its components. The closed homogeneous map of an identity
morphism has identity components and is neutral for composition.
-/

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.CategoryTheory.DGModuleConeShiftModels (moduleCycle)

universe u

namespace MathlibExtTest.CategoryTheory.DGModuleHomogeneousMaps

variable {k : Type u} [CommRing k] {C : DGCat k} {M N : RightModule k C}

/-- The components of a homogeneous map determine it. -/
example {n : ℤ} (η : DGHom k n M N) :
    ofMapAt (fun x _ _ h => mapAt η x h) (by exact mapAt_act η) = η :=
  ext_mapAt fun x _ _ h m => mapAt_ofMapAt _ (mapAt_act η) x h m

example (x : Cᵒᵖ) (i : ℤ) (m : Fiber M x i) : mapAt (moduleCycle (𝟙 M)) x (add_zero i) m = m := by
  rw [mapAt_moduleCycle, show moduleComponent (𝟙 M) x = 𝟙 _ from
    (moduleEvaluationFunctor x).map_id M]
  rfl

/-- Composition with the closed map of an identity does nothing. -/
example {n : ℤ} (η : DGHom k n M N) : dgComp k (moduleCycle (𝟙 M)) η (zero_add n) = η :=
  ext_mapAt fun x i j h m => by
    rw [mapAt_dgComp _ _ (zero_add n) x h (add_zero i) h, mapAt_moduleCycle,
      show moduleComponent (𝟙 M) x = 𝟙 _ from (moduleEvaluationFunctor x).map_id M, zero_mul,
      Int.negOnePow_zero, one_smul]
    rfl

end MathlibExtTest.CategoryTheory.DGModuleHomogeneousMaps
