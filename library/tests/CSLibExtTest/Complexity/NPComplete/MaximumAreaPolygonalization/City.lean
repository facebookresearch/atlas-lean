/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.City

/-!
# Translated cells and their shared column
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes Streets

example (b : List Bool) : (city 2 2 b).Nodup := (city_ok 2 2 b).distinct

example {a : Stamp} {b : List Bool} (h : a ∈ city 1 2 b) (hw : a.pose.addr.2 = 0) :
    a.pose.addr.1 = 85 := by
  have hd := city_district h
  have hp := (hd.2.2.2.2 hw).2.2
  unfold district at hd
  omega
