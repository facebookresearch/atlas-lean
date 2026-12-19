/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.HDecompositionMemNP

/-! # Tests for the H-DECOMPOSITION verifier -/

namespace CSLibExtTest.Complexity.NPComplete.HDecompositionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HDecomposition

example (m : ℕ) (hs : List (ℕ × ℕ)) (h : ValidPattern m hs) :
    hDecompositionDec m hs ∈ Cslib.Complexity.NP := hDecomposition_mem_NP m hs h

-- The empty certificate covers an edgeless graph, even with no room for a single copy.
example {m : ℕ} (H : SimpleGraph (Fin m)) :
    verify H (bitEncode ((0, []) : HDecompositionInstance), []) = true := by
  rw [verify_iff (bitDecode_bitEncode _)]
  exact ⟨by simp [WellFormed], [], rfl, by simp [Partitions]⟩

-- A reversed duplicate makes the input malformed, whatever the certificate says.
example {m : ℕ} (H : SimpleGraph (Fin m)) (w : List Bool) :
    verify H (bitEncode ((2, [(0, 1), (1, 0)]) : HDecompositionInstance), w) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _)]
  exact fun h => h.1.2 (0, 1) (by simp) |>.2.2.2 (by simp)

-- The same map repeated is one owner, but two maps differing by a swap compete for the edge.
private abbrev edge := Pattern 2 [(0, 1)]
private abbrev label := bitEncode ((0, 1) : ℕ × ℕ)
private abbrev forward := bitEncode ([0, 1] : List ℕ)
private abbrev backward := bitEncode ([1, 0] : List ℕ)

private def dart : edge.Dart := ⟨(0, 1), by
  exact ⟨by decide, Or.inl (by simp)⟩⟩

example : covered edge ([forward, forward].map delimit).flatten label = true := by
  rw [covered_iff (undelimitBlocks_flatten_delimit _)]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    Finset.insert_empty, Finset.insert_eq_of_mem, Finset.mem_singleton, exists_eq_left]
  exact ⟨⟨dart, rfl⟩, fun _ h _ => h⟩

example : covered edge ([forward, backward].map delimit).flatten label = false := by
  rw [Bool.eq_false_iff, ne_eq, covered_iff (undelimitBlocks_flatten_delimit _)]
  rintro ⟨f, -, -, hu⟩
  have ha := hu (vertex forward) (by simp) ⟨dart, rfl⟩
  have hb := hu (vertex backward) (by simp) ⟨dart, Sym2.eq_swap⟩
  have h : (0 : ℕ) = 1 := congrFun (ha.trans hb.symm) 0
  exact Nat.zero_ne_one h

end CSLibExtTest.Complexity.NPComplete.HDecompositionMemNP
