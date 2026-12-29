/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Modules.ModuleSkyscraper

/-!
# Evaluation at the point supporting a skyscraper

On a scheme, evaluate the germ of a constant section on the whole space.
Also check that the module stalk preserves homology and countable coproducts.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SheafOfModules

universe u

variable {X : Scheme.{u}} (x : X) (W : ModuleCat.{u} (X.presheaf.stalk x))

example (w : W) :
    skyEval X.sheaf x W (TopCat.Presheaf.germ (moduleSky X.sheaf x W).val.presheaf
      ⊤ x trivial (fun _ => w)) = w :=
  skyEval_germ X.sheaf x W ⊤ trivial (fun _ => w)

example : (moduleStalk X.sheaf x).PreservesHomology := inferInstance

example : PreservesColimitsOfShape (Discrete ℕ) (moduleStalk X.sheaf x) := inferInstance
