/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Tiles

/-!
# Boundary leads at original switches and binary disks
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

open Tiles Shape Spin

example : (arcs (tile (s5, north))).length = 50 := by decide +kernel

example : (tile (twin, east)).polygons.map List.length = [4, 4, 4, 4] := by decide +kernel

example : (ends (tile (s4, east))).length = 24 := by decide +kernel

example : (ends (tile (s5, west))).length = 30 := by decide +kernel

example : checkPair ((0, 0), (5, 5)) ((0, 4), (4, 0)) = false := by decide
