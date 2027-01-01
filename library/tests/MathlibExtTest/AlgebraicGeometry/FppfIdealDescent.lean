/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FppfIdealDescent

open CategoryTheory Limits AlgebraicGeometry Scheme.IdealSheafData

universe u

variable {X Y : Scheme.{u}} (q : X ⟶ Y) [Flat q] [LocallyOfFinitePresentation q] [Surjective q]

-- Equality is detected even for ideals defining nonreduced thickenings.
example (I J : Y.IdealSheafData) (n : ℕ) (h : (I ^ n).comap q = J.comap q) : I ^ n = J := by
  rw [← map_comap_of_fppf q (I ^ n), h, map_comap_of_fppf]

-- The descended ideal is computed by the image, with no quasi-compactness assumption on q.
example (I : X.IdealSheafData) (h : I.comap (pullback.fst q q) = I.comap (pullback.snd q q)) :
    (I.map q).comap q = I := by
  obtain ⟨J, rfl, -⟩ := existsUnique_comap_eq_of_fppf q I h
  rw [map_comap_of_fppf]
