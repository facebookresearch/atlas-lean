/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetComparabilityMemNP

/-!
# Tests for the DOMINATING SET on comparability graphs verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetComparability

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode delimit)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet (DominatingSetInstance)

-- The path `0 - 1 - 2` and the isolated vertex `3`: the set `{1, 3}` of size `2` leaves out `0`
-- and `2`, and the edges point towards `1`.
private def edges : List (ℕ × ℕ) := [(0, 1), (1, 2)]

private def cert (m : ℕ) (ds : List ℕ) (os : List (ℕ × ℕ)) : List Bool :=
  delimit (bitEncode edges) ++ (delimit (bitEncode m) ++ (delimit (bitEncode ds) ++
    bitEncode os))

-- Run the verifier through its specification rather than reducing the SUBSET-SUM parser.
private theorem run (n k m : ℕ) (es cs os : List (ℕ × ℕ)) (ds : List ℕ) :
    verify (bitEncode ((n, es, k) : DominatingSetInstance), delimit (bitEncode cs) ++
      (delimit (bitEncode m) ++ (delimit (bitEncode ds) ++ bitEncode os))) = true ↔
      Good n es k cs m ds os := by
  have hx : bitEncode ((n, es, k) : DominatingSetInstance) = delimit (bitEncode n) ++
      (delimit (bitEncode es) ++ bitEncode k) := rfl
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  simp only [hx, Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame_delimit]
  rw [check_iff (bitDecode_bitEncode es) (bitDecode_bitEncode cs) (bitDecode_bitEncode ds)
    (bitDecode_bitEncode os), show Computability.decodeNat (bitEncode n) = n from
      Computability.decode_encodeNat n, show Computability.decodeNat (bitEncode k) = k from
      Computability.decode_encodeNat k, show Computability.decodeNat (bitEncode m) = m from
      Computability.decode_encodeNat m]

example : verify (bitEncode ((4, edges, 2) : DominatingSetInstance),
    cert 2 [0, 2] [(0, 1), (2, 1)]) = true := by
  rw [cert, edges, run]
  simp +decide [Good, Covered, Oriented, adj]

-- A set of size `2` exceeds the bound `1`.
example : verify (bitEncode ((4, edges, 1) : DominatingSetInstance),
    cert 2 [0, 2] [(0, 1), (2, 1)]) ≠ true := by
  rw [Ne, cert, edges, run]
  simp +decide [Good, Covered, Oriented, adj]

-- The orientation `0 → 1 → 2` is not transitive: `(0, 2)` is not an edge.
example : verify (bitEncode ((4, edges, 2) : DominatingSetInstance),
    cert 2 [0, 2] [(0, 1), (1, 2)]) ≠ true := by
  rw [Ne, cert, edges, run]
  simp +decide [Good, Covered, Oriented, adj]

-- The size `1` and the two left-out vertices do not add up to `4`.
example : verify (bitEncode ((4, edges, 2) : DominatingSetInstance),
    cert 1 [0, 2] [(0, 1), (2, 1)]) ≠ true := by
  rw [Ne, cert, edges, run]
  simp +decide [Good, Covered, Oriented, adj]

-- Direct runs that stop before the arithmetic check: the bound `0`, and a string that is not
-- an instance.
example : verify (bitEncode ((4, edges, 0) : DominatingSetInstance),
    cert 2 [0, 2] [(0, 1), (2, 1)]) = false := by
  decide +kernel

example : verify ([true], []) = false := by
  decide +kernel

example : dominatingSetComparabilityDec ∈ Cslib.Complexity.NP :=
  dominatingSetComparability_mem_NP

end MetaMathlibExt.Complexity.NPComplete.DominatingSetComparability
