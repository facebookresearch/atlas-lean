/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.PolyAdj

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.CubicTile
open MetaMathlibExt.ComplexityTheory

open Classical in
-- Both endpoints may depend on nested loop frames.
example {m n : List Bool → ℕ} (hm : PolyCount m) (hn : PolyCount n) :
    IsPolyTime (fun w => decide (Adj (m w) (n w) (afterFrame w)
      (firstFrame w).length (firstFrame (afterFrame w)).length)) :=
  polyAdj hm hn polyAfterFrame (PolyCount.length polyFirstFrame)
    ((PolyCount.length polyFirstFrame).precomp polyAfterFrame)

open Classical in
-- A zero width still gives a total polynomial-time adjacency test.
example (a b : ℕ) :
    IsPolyTime (fun w => decide (Adj (firstFrame w).length 0 (afterFrame w) a b)) :=
  polyAdj (PolyCount.length polyFirstFrame) (PolyCount.const 0) polyAfterFrame
    (PolyCount.const a) (PolyCount.const b)
