/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumLinearArrangementMemNP

/-!
# Tests for MINIMUM LINEAR ARRANGEMENT in NP

One verifier handles an arbitrary number of isolated vertices. With one edge, the threshold
changes the answer between zero and one. Two different payloads for the same edge are still
a repeated edge and must be rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumLinearArrangementMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumLinearArrangement

example : minimumLinearArrangementDec ∈ Cslib.Complexity.NP := minimumLinearArrangement_mem_NP

private def sparse (m k : ℕ) : List Bool :=
  bitEncode ((m + 2, [(1, 0)], k) : MinimumLinearArrangementInstance)

private theorem sparse_iff (m k : ℕ) : minimumLinearArrangementDec (sparse m k) = true ↔ 1 ≤ k := by
  simp only [sparse, minimumLinearArrangementDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨_, l, hl, h⟩
    have hm : 1 ∈ l := hl.mem_iff.mpr (List.mem_range.mpr (by omega))
    have hn : l.idxOf 1 ≠ l.idxOf 0 := (List.idxOf_inj hm).not.mpr (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.dist] at h
    omega
  · intro hk
    refine ⟨by simp [WellFormed], List.range (m + 2), List.Perm.refl _, ?_⟩
    have hi (i : ℕ) (h : i < m + 2) : (List.range (m + 2)).idxOf i = i := by
      simpa [List.get_eq_getElem] using
        List.get_idxOf (List.nodup_range (n := m + 2)) ⟨i, by simpa using h⟩
    simpa [hi 1 (by omega), hi 0 (by omega), Nat.dist] using hk

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ m k : ℕ,
      (∃ w : List Bool, w.length ≤ p.eval (sparse m k).length ∧ R (sparse m k, w) = true) ↔
        1 ≤ k := by
  obtain ⟨p, R, hR, hs⟩ := minimumLinearArrangement_mem_NP
  exact ⟨p, R, hR, fun m k => (hs _).symm.trans (sparse_iff m k)⟩

-- Both [false] and [false, true] decode as 2.
private def repeated : List Bool :=
  delimit (bitEncode 3) ++ delimit (delimit (delimit [] ++ [false]) ++
    delimit (delimit [] ++ [false, true])) ++ bitEncode 4

example : minimumLinearArrangementDec repeated = false := by
  have hd : bitDecode (α := MinimumLinearArrangementInstance) repeated =
      some (3, [(0, 2), (0, 2)], 4) := by decide +kernel
  simp [minimumLinearArrangementDec, hd, WellFormed]

end CSLibExtTest.Complexity.NPComplete.MinimumLinearArrangementMemNP
