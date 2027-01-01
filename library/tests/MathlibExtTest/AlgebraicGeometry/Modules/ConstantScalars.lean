/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Modules.ConstantScalars

/-!
# The free layer over the base field

Check that relative free modules have projective stalks, and that
applying the free layer before any pullback gives exactness.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) (i : X ⟶ Y)

example (M : Y.Modules) (x : X) : Projective ((stalk (i x)).obj ((freeLayer p).obj M)) :=
  projective_freeLayer_stalk p (i x) M

example (S : ShortComplex Y.Modules) (h : S.Exact) :
    (S.map (freeLayer p ⋙ pullback i)).Exact := by
  apply exact_of_stalk
  intro x
  exact h.map (freeLayer p ⋙ pullback i ⋙ stalk x)
