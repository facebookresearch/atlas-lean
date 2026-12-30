/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Keys

/-!
# Routing repeated literals

The first and third occurrences of the same literal receive distinct keys.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example :
    (Row.mk 0 (1, true) (1, false) (1, true)).keys Prod.snd = [124, 148] := by decide

example (r : Row) (ha : r.a.2 = true) :
    Routes r.keys (r.used none) (fun l => !l.2) :=
  r.used_routes Prod.snd none ha
