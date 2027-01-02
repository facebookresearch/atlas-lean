/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.Karp.UnaryGraph

/-! # Unary graph bounds and the adjacency-bit reader -/

open Cslib.Complexity.Karp Cslib.Complexity.Karp.UnaryGraph
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BitstringEncoding

example : header (encodeKG 0 1 []) = delimit [] ++ [true, false] := by decide
example : sourceEdges (encodeKG 0 0 []) = [] := by decide
example : sourceEdges (encodeKG 0 3 [true, false, true]) = [(0, 2), (1, 2)] := by decide
example : sourceEdges (encodeKG 0 3 [true, true]) = [] := by decide

example : Unary (fun x => (firstFrame x).length * ((firstFrame x).length + 1)) := by
  have h := Unary.length polyFirstFrame
  exact h.mul (h.add (Unary.const 1))
