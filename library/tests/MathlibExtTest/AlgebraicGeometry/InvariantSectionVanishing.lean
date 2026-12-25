/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.InvariantSectionVanishing

open CategoryTheory MonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry LinearizedLineBundles LineBundleTaskContracts
open QuasimapBasepointDefects Scheme.IdealSheafData

variable {S X : Scheme.{0}} {G W : Over S} [GrpObj G] [ModObj G W] (L : CharacterPolarization G W)

-- The coefficient test needs neither a positive exponent nor invariance.
example (f : X ⟶ W.left) (s : Section (power L.line.module 0))
    (h : f.appTop (invariantCoefficient L 0 s) = 0) : (Scheme.Modules.pullback f).map s = 0 :=
  (pullback_eq_zero_iff_invariantCoefficient L f 0 s).mpr h

variable [IsAffine W.left]

example : IsClosedImmersion (unstableInclusion L) := inferInstance

-- Test invariance after any further base change, without assuming X reduced.
example (g : X ⟶ (G ⊗ W).left) :
    (unstableInclusion L).ker.comap (g ≫ action G W) =
      (unstableInclusion L).ker.comap (g ≫ projection G W) := by
  rw [comap_comp, comap_comp, unstableInclusion_ker_comap_action]
