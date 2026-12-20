/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMemNP

/-! # Tests of the bipartite domination verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode delimit)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame_delimit afterFrame_delimit)

example : dominatingSetBipartiteDec ∈ Cslib.Complexity.NP := dominatingSetBipartite_mem_NP

-- Use the verifier's specification rather than reducing the SUBSET-SUM parser.
private theorem run (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) (cs : List (ℕ × ℕ)) (m : ℕ)
    (ds : List ℕ) :
    verify (bitEncode (n, es, k), bitEncode (cs, m, ds)) = true ↔
      GraphColoring.Verification.ok n 2 es cs = true ∧ 0 < k ∧ m ≤ k ∧ m + ds.length = n ∧
      ds.Pairwise (· < ·) ∧ (∀ v ∈ ds, v < n) ∧ Covered es ds := by
  have hx : bitEncode (n, es, k) = delimit (bitEncode n) ++
      (delimit (bitEncode es) ++ bitEncode k) := rfl
  have hw : bitEncode (cs, m, ds) = delimit (bitEncode cs) ++
      (delimit (bitEncode m) ++ bitEncode ds) := rfl
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  simp only [hx, hw, firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode,
    Option.isSome_some, Bool.true_and]
  rw [fields_iff (bitDecode_bitEncode n) (bitDecode_bitEncode es) (bitDecode_bitEncode k)
    (bitDecode_bitEncode cs) (bitDecode_bitEncode ds),
    show Computability.decodeNat (bitEncode m) = m from Computability.decode_encodeNat m]

-- The centre dominates both leaves, with opposite edge orientations.
example : verify (bitEncode (3, [(0, 1), (1, 2)], 1),
    bitEncode ([(0, 1), (1, 0)], 1, [0, 2])) = true := by
  rw [run]
  unfold Covered
  decide

-- Even when the count is right and every entry has a neighbour, a repeated omission fails.
example : verify (bitEncode (3, [(0, 1), (1, 2)], 1),
    bitEncode ([(0, 1), (1, 0)], 1, [0, 0])) ≠ true := by
  rw [Ne, run]
  unfold Covered
  decide

-- Neither vertex of the only edge can dominate the omitted isolated vertex.
example : verify (bitEncode (3, [(0, 1)], 2), bitEncode ([(0, 1)], 2, [2])) ≠ true := by
  rw [Ne, run]
  unfold Covered
  decide

-- The endpoints cannot be given the same colour.
example : verify (bitEncode (2, [(0, 1)], 1),
    bitEncode ([(0, 0)], 1, [1])) = false := by decide

-- Only isolated vertices: the certificate lists none, but must count all of them.
example : verify (bitEncode ((1024, [], 1024) : DominatingSet.DominatingSetInstance),
    bitEncode (([], 1024, []) : List (ℕ × ℕ) × ℕ × List ℕ)) = true := by
  rw [run]
  unfold Covered
  decide

example : verify (bitEncode ((3, [], 2) : DominatingSet.DominatingSetInstance),
    bitEncode (([], 2, []) : List (ℕ × ℕ) × ℕ × List ℕ)) ≠ true := by
  rw [Ne, run]
  unfold Covered
  decide

example : verify ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite
