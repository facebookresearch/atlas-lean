/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Modules.ModuleStalk

/-!
# Module stalks on a scheme

Apply the stalk functor to a morphism of modules over a scheme and
test it on a section of the underlying additive sheaf.
-/

open CategoryTheory AlgebraicGeometry SheafOfModules

universe u

example {X : Scheme.{u}} (x : X) {M N : X.Modules} (f : M ⟶ N)
    (U : X.Opens) (hx : x ∈ U) (s : Γ(M, U)) :
    (moduleStalk X.sheaf x).map f (M.presheaf.germ U x hx s) =
      N.presheaf.germ U x hx (f.app U s) :=
  moduleStalk_map_germ X.sheaf x (M := M) (N := N) f U hx s
