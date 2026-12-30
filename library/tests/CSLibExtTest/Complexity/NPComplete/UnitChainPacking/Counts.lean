/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Counts


open Cslib.Complexity.PolynomialEncoding FrameLoop

example : PolyCount (fun s => (firstFrame s).length - (afterFrame s).length) :=
  (PolyCount.length polyFirstFrame).sub (PolyCount.length polyAfterFrame)

example : PolyCount (fun s => (firstFrame s).length ^ 3) :=
  (PolyCount.length polyFirstFrame).pow 3
