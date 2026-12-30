/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interior

/-!
# Interior template under translation
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

open Tiles Spin Shape

example (live neg : Bool) (v : Z) :
    terminals (interior live neg) v 4 81 south =
      terminals (interior live neg) v 5 81 north :=
  (certified live neg v).downward 4 (by decide) 81 (by decide)

example (live neg : Bool) (v : Z) :
    terminals (interior live neg) v 60 3 east =
      terminals (interior live neg) v 60 4 west :=
  (certified live neg v).horizontal 60 (by decide) 3 (by decide)

-- The sign controls which switch receives the transverse lead.
example : interior true false 4 79 = (s5, west) := by decide +kernel
example : interior true true 4 79 = (s4, east) := by decide +kernel

-- The presence flag controls the attachment at the unary pin.
example : interior false false 10 87 = (s5, east) := by decide +kernel
example : interior true false 10 87 = (s4, east) := by decide +kernel
