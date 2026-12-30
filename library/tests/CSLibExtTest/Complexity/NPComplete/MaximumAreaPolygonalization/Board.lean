/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Board

/-!
# One cell and the decision on a rectangle
-/

open MetaMathlibExt.Complexity.NPComplete
open MaximumAreaPolygonalization MaximumAreaPolygonalization.Layout
open Streets

example :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.DenseSAT.denseSatDec
      maximumAreaPolygonalizationDec := dense

example (b : List Bool) :
    maximumAreaPolygonalizationDec (emit table 1 1 b) ↔ CubicTile.GridSat 1 1 b :=
  emit_iff 1 1 (by decide) (by decide) b
