/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFTestCoherence

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry
open AlgebraicLineBundleFamilies GeometricHiggsFamilies NativeTensorComparisons

universe u

open TestSection CoherentCurveLinearSeries

example {X Y : Scheme.{u}} {p : Y ⟶ X} {L M : X.Modules}
    (hL : IsLineBundle L) (hM : IsLineBundle M) (s : TestSection L p) (t : TestSection M p) :
    TestSection.map p (tensorSwap X M L).hom
      (TestSection.map p (tensorSwap X L M).hom (pair s t)) = pair s t := by
  rw [pair_swap hL hM, pair_swap hM hL]
