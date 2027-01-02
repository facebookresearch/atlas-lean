/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SchemeModuleStalkPullback

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules

noncomputable section

variable {X Y : Scheme.{0}} (x : X) (f : X ⟶ Y)

example (M : X.Modules) (V : ModuleCat.{0} (X.presheaf.stalk x)) :
    ((stalkFunctor x).obj M ⟶ V) ≃ (M ⟶ skyscraper x V) :=
  (stalkSkyscraperAdjunction x).homEquiv M V

example (M : Y.Modules) : (stalkFunctor x).obj ((Scheme.Modules.pullback f).obj M) ≅
    (ModuleCat.extendScalars (f.stalkMap x).hom).obj ((stalkFunctor (f x)).obj M) :=
  (pullbackStalkIso x f).app M

example : PreservesColimitsOfShape ℕ (stalkFunctor x) := inferInstance
example : PreservesFiniteLimits (stalkFunctor x) := inferInstance

example {K L : CochainComplex X.Modules ℤ} (a : K ⟶ L) : QuasiIso a ↔
    ∀ y : X, QuasiIso (((stalkFunctor y).mapHomologicalComplex (.up ℤ)).map a) :=
  ⟨fun _ _ => inferInstance, quasiIso_of_stalkFunctor_map a⟩
