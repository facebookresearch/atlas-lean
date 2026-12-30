/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Geometric

/-!
# A second terminal and the root adjacency
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes Streets

example (b : List Bool) :
    ∃ i, i ≠ terminal 1 2 b ∧ (entry 1 2 b i).other = .terminal :=
  second_terminal 1 2 b

example (b : List Bool) (i : (wires 2 1 b).Vertex) :
    adjacent 2 1 b (terminal 2 1 b) i ↔
      (entry 2 1 b i).pos = (root table 2 1).wire := by
  rw [(board 2 1 b).edges]
  have h : entry 2 1 b (terminal 2 1 b) = root table 2 1 := start 2 1 b
  rw [h]
  exact List.mem_singleton
