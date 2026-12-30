/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FlatImageBaseChange

open CategoryTheory Limits AlgebraicGeometry

universe u

-- The formula also computes the image of a closed subscheme pushed along a QC map.
example {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) [Flat f] [QuasiCompact g]
    (I : Z.IdealSheafData) :
    (pullback.fst f (I.subschemeι ≫ g)).ker = (I.map g).comap f :=
  Scheme.Hom.ker_pullback_fst_of_flat f (I.subschemeι ≫ g)

example {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) [Flat f] [QuasiCompact g]
    (hg : g.ker = ⊥) : (pullback.fst f g).ker = ⊥ := by
  rw [Scheme.Hom.ker_pullback_fst_of_flat, hg, Scheme.IdealSheafData.comap_bot]
