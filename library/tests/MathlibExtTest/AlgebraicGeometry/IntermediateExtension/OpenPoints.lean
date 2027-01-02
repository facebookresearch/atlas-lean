/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntermediateExtension.OpenPoints

/-! # Open images and closed points in the analytic topology -/

open CategoryTheory
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open ComplexAnalytification PerverseSheaves IntermediateExtension

variable {U X : ComplexScheme}

example (j : U ⟶ X) [IsOpenImmersion j.left] (s : Set (space U)) (hs : IsOpen s) :
    IsOpen (spaceMap j '' s) :=
  (openEmbedding j).isOpenMap s hs

example [IsComplexVariety X] (p : space X) : IsClosed {p} :=
  isClosed_singleton
