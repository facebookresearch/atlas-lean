/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts.Cofibrant
public import MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts.Endomorphisms

/-! # The native coefficient lift of a projectively cofibrant DG module -/

open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts

namespace WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted

universe u

/-- The native coefficient lift preserves every original full projective-module value and action. -/
@[expose] public noncomputable def native_large_projective_module_lift (k : Type u) [CommRing k]
    (UL : CochainLiftModel k) (T : DGCat k) (M : RightModule k T)
    (h : IsCofibrantModule M) : LargeProjectiveModuleLift UL T M where
  module := ⟨liftModule UL M, liftModule_cofibrant UL h⟩
  value_eq _ := rfl
  action_eq _ _ _ a := heq_of_eq (liftModule_map UL M a)
  endomorphismMap := endomorphisms UL M
  endomorphism_normalized _ a x := heq_of_eq (endomorphisms_eval UL a x)

end WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted
