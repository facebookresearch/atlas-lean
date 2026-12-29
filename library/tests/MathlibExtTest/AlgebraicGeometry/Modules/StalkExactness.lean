/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Modules.StalkExactness

/-!
# Stalkwise quasi-isomorphisms under a closed immersion

Test that pushforward along a closed immersion sends a cochain map
which induces quasi-isomorphisms on all stalks to a quasi-isomorphism.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules

universe u

example {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    {P Q : CochainComplex X.Modules ℤ} (g : P ⟶ Q)
    (h : ∀ x : X, QuasiIso (((stalk x).mapHomologicalComplex _).map g)) :
    QuasiIso (((pushforward i).mapHomologicalComplex _).map g) := by
  have := quasiIso_of_stalk g h
  infer_instance
