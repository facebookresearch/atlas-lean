/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CuttingStockMemNP

namespace MetaMathlibExt.Complexity.NPComplete.CuttingStock

open BitstringEncoding

example : cuttingStockDec ∈ Cslib.Complexity.NP := cuttingStock_mem_NP

private def stock : CuttingStockInstance := ([((1, 2), 5), ((1, 3), 1)], 3)

-- Two full bins followed by one with both types; the unused terminal row has zero demand.
private def plan : Cert :=
  (6, (3, 2, [(6, 2, 5), (0, 0, 1)]), (0, 0, [(0, 0, 0), (0, 0, 0)]),
    [(1, 1, [(3, 1, 1), (2, 1, 1)])])

example : verify (bitEncode stock, bitEncode plan) = true := by
  apply (verify_iff (bitDecode_bitEncode stock) (bitDecode_bitEncode plan)).mpr
  simp [Valid, stock, plan, WellFormed, Step, scaled, transfer, List.forall₂_cons]

-- The same bin totals, but the first pattern leaves too few items for the second.
example : verify (bitEncode (([((1, 2), 4), ((1, 3), 1)], 3) : CuttingStockInstance),
    bitEncode plan) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Valid, plan, List.forall₂_cons]

-- Exact demands and bin count do not suffice when one bin exceeds capacity.
example : verify (bitEncode (([((2, 3), 2)], 1) : CuttingStockInstance),
    bitEncode ((3, (1, 1, [(4, 2, 2)]), (0, 0, [(0, 0, 0)]), []) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Valid, Step, List.forall₂_cons]

-- An empty set of types with no bins needs no positive multiplicity.
example : verify (bitEncode (([], 0) : CuttingStockInstance),
    bitEncode ((1, (0, 0, []), (0, 0, []), []) : Cert)) = true := by decide

-- A zero denominator is invalid even when its demand vanishes.
example : verify (bitEncode (([((0, 0), 0)], 0) : CuttingStockInstance),
    bitEncode ((1, (0, 0, [(0, 0, 0)]), (0, 0, [(0, 0, 0)]), []) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Valid, WellFormed]

-- Framing errors in either argument reject.
example : verify ([true], bitEncode plan) = false := by decide
example : verify (bitEncode stock, []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.CuttingStock
