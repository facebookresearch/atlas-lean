/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Border

/-!
# Coordinates of the northwest cut
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes Streets
open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires

example (b : List Bool) :
    (paths 1 1 b (30000, 1702500)).atVertex
      (Paths.exit (cut 1 1 b 30000)) =
        (40000, 0) := (lead (m := 1) (k := 1) b 30000).2

example (b : List Bool) :
    (paths 2 3 b (30000, 1702500)).atVertex
      ((paths 2 3 b (30000, 1702500)).advance (cut 2 3 b 30000)) =
        (29000, 0) := (lead (m := 2) (k := 3) b 30000).1
