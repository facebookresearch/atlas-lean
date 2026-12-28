/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BusRoutingMinGridMemNP

/-!
# Tests for BUS ROUTING (minimization, grid) in NP

The verifier accepts a route at the bound and a one-vertex route. It rejects a route above the
bound, a graph missing a grid arc off the chosen route, and an undecodable instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BusRoutingMinGrid

open BitstringEncoding BusRouting

private def arcs : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 3), (2, 3)]

private def weights : List ((ℕ × ℕ) × ℕ) :=
  [((0, 1), 1), ((0, 2), 2), ((1, 3), 1), ((2, 3), 2), ((0, 3), 3)]

private def square (B : ℕ) : BusRoutingInstance := (4, arcs, 0, 3, weights, B)

private def squareCert : GridCert := ((2, 2), certificate [1] weights [0, 1, 3])

example : verify (bitEncode (square 5), bitEncode squareCert) = true := by
  simp only [verify, bitDecode_bitEncode]
  decide

example : verify (bitEncode (square 4), bitEncode squareCert) = false := by
  simp only [verify, bitDecode_bitEncode]
  decide

private def singleton : BusRoutingInstance := (1, [], 0, 0, [], 1)
private def singletonCert : GridCert := ((1, 1), certificate [] [] [0])

example : verify (bitEncode singleton, bitEncode singletonCert) = true := by decide

private def missingArc : BusRoutingInstance :=
  (4, [(0, 1), (0, 2), (1, 3)], 0, 3, weights.filter (fun e => e.1 != (2, 3)), 5)

private def missingArcCert : GridCert :=
  ((2, 2), certificate [1] missingArc.2.2.2.2.1 [0, 1, 3])

example : RouteCheck missingArc missingArcCert.2 := by decide
example : verify (bitEncode missingArc, bitEncode missingArcCert) = false := by
  simp only [verify, bitDecode_bitEncode]
  decide
example : verify ([true], bitEncode singletonCert) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.BusRoutingMinGrid
