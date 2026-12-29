/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFLineMapDescent

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

-- Equations between frames and themselves descend to the identity.
example {X : Scheme.{u}} {L : X.Modules} (hL : IsLineBundle L) (E : FrameEquations L L)
    (h : ∀ {Y : Scheme.{u}} {p : Y ⟶ X} {s t}, E.holds p s t → s = t) :
    (E.existsUnique_map hL hL).choose = 𝟙 L := by
  apply (E.existsUnique_map hL hL).unique (E.existsUnique_map hL hL).choose_spec.1
  intro Y p s t he _
  rw [TestSection.map, CategoryTheory.Functor.map_id]
  exact h he
