/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFMatchedFrames

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry
open AlgebraicLineBundleFamilies GeometricHiggsFamilies NativeTensorComparisons

universe u

open CoherentCurveLinearSeries

example {X : Scheme.{u}} {L M : X.Modules} (E : FrameMatch L M)
    (hL : IsLineBundle L) (hM : IsLineBundle M)
    {Y : Scheme.{u}} {p : Y ⟶ X} {s t} (h : E.holds p s t) :
    TestSection.map p (E.iso hL hM).inv t = s :=
  E.swap.iso_apply hM hL h
