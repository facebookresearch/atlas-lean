/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Graph

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Cslib.Complexity.Karp

example : edges (encodeE 3 [(0, 2), (1, 0)]) = [(0, 2), (1, 0)] := edges_encodeE _ _

example : edges [false, false] = [(0, 0)] := by decide

example : vertices [true, true] = 2 ∧ runLength [true, true] 0 = 0 := by decide

-- An unfinished final run invalidates even the two complete endpoint frames.
example : edges [false, true, false, true, false, true] = [(0, 0)] := by decide
