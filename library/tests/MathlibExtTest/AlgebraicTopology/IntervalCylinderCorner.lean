/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.IntervalCylinderCorner

open CategoryTheory MonoidalCategory SSet SSet.IntervalCylinder
open scoped Simplicial

universe u

-- Gluing the three inclusions recovers the pushout comparison.
example {A B : SSet.{u}} (i : A ⟶ B) :
    glue i (Δ[1] ◁ i) (fun b ↦ face b B) (face_naturality i) = (corner i).ι := by
  apply IntervalCylinder.hom_ext
  · rw [inl_glue, Functor.PushoutObjObj.inl_ι]
    rfl
  · intro b
    rw [cap_glue, cap_ι]

-- Each horn gives an anodyne corner, including the two horns in dimension one.
example {n : ℕ} [NeZero n] (b : Fin (n + 1)) :
    anodyneExtensions (corner (horn.{u} n b).ι).ι :=
  anodyneExtensions_pushoutObjObjι _ (anodyneExtensions.horn_ι b)
