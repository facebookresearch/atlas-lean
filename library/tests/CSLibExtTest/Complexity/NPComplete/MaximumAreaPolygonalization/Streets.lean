/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Streets

/-!
# Horizontal seams and single-column pins
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes Streets

example (b : List Bool) :
    (link (m := 1) (k := 2) b ((0, 0), .east true)).stop =
    (link (m := 1) (k := 2) b ((0, 1), .west true)).stop := rfl

example (b : List Bool) :
    (link (m := 1) (k := 1) b ((0, 0), .west true)).dst = .pin := rfl

example {b : List Bool} (e : Line 1 1 b) :
    (route ((diagram 1 1 b).t e)).stop = (route e).stop := (route_rear e).1
