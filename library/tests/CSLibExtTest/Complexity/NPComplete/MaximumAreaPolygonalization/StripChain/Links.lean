/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.StripChain.Links

/-!
# Reversing a link with toll two
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization Layout Layout.StripChain

open Boundary

private theorem unit : Paid 1 ((0, 1), (0, 0)) ((1, 1), (1, 0)) := by
  norm_num [Paid, Link, Ahead, toll, turn_eq, term]

example : Paid 1 ((1, 0), (1, 1)) ((0, 0), (0, 1)) := unit.flip

example (m : ℕ) (a : Mark) (h : a.p.sign = -1) :
    (bar m a).1 = Tiles.pt (twin m a true) := by
  simp [bar, h]
