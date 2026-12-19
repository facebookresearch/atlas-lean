/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.LCPHeight
meta import CSLibExt.Algorithms.Lean.DataStructures.LCPHeight

/-! # Tests for the predecessor-indexed LCP height lemma -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SuffixArrayLCPHeightTests

open Cslib.Algorithms.Lean.SuffixArray

private abbrev equalSymbols : List ℕ := [0, 0, 0, 0]

-- Position 0 is the last row: it has a predecessor but no successor. The bound is tight.
#guard suffixArray equalSymbols == [3, 2, 1, 0]
#guard lcpArray equalSymbols == [1, 2, 3]
#guard [predecessorHeight equalSymbols 0, predecessorHeight equalSymbols 1] == [3, 2]

-- The sort's implementation is not exposed in module mode. Use uniqueness of the sorted
-- permutation to establish the ranks for the two theorem applications below.
private theorem equalSymbols_suffixArray : suffixArray equalSymbols = [3, 2, 1, 0] := by
  apply List.Perm.eq_of_pairwise (le := fun i j => suffix equalSymbols i ≤ suffix equalSymbols j)
  · intro i j hi hj hij hji
    have hlen := congrArg List.length (le_antisymm hij hji)
    simp only [suffix_length] at hlen
    have hi' := mem_suffixArray_iff.mp hi
    have hj' : j < equalSymbols.length := by simp only [List.mem_cons, List.not_mem_nil] at hj; omega
    omega
  · exact List.pairwise_map.mp (pairwise_suffix_suffixArray equalSymbols)
  · decide
  · exact (suffixArray_perm equalSymbols).trans (List.reverse_perm [0, 1, 2, 3]).symm

example : predecessorHeight equalSymbols 0 - 1 ≤ predecessorHeight equalSymbols 1 :=
  predecessorHeight_sub_one_le equalSymbols (i := 0) (by decide) (by decide)
    (by rw [equalSymbols_suffixArray]; decide) (by rw [equalSymbols_suffixArray]; decide)

example : predecessorHeight equalSymbols 0 = (lcpArray equalSymbols)[2]'(by simp) := by
  have h := predecessorHeight_eq_getElem_lcpArray equalSymbols (i := 0)
    (by decide) (by rw [equalSymbols_suffixArray]; decide)
  simpa [equalSymbols_suffixArray] using h

private abbrev improved : List ℕ := [0, 0, 0, 1, 0, 0]

-- The predecessor of position 0 is position 4. After the shift, the suffix at 5 shares one
-- symbol with position 1, but the actual predecessor of position 1 is position 0 and shares two.
#guard suffixArray improved == [5, 4, 0, 1, 2, 3]
#guard lcp (suffix improved 1) (suffix improved 5) == 1
#guard [predecessorHeight improved 0, predecessorHeight improved 1] == [2, 2]
-- Position 3 has positive rank but height zero; its truncated decrement is still zero.
#guard [predecessorHeight improved 3, predecessorHeight improved 4] == [0, 1]

private abbrev finalPredecessor : List ℕ := [0, 1, 0]

-- The predecessor of position 0 is the final symbol alone, so its shifted suffix is empty.
-- Position 2 is the first row and has height zero, even though LCP entry zero is positive.
#guard suffixArray finalPredecessor == [2, 0, 1]
#guard lcpArray finalPredecessor == [1, 0]
#guard [predecessorHeight finalPredecessor 0, predecessorHeight finalPredecessor 1,
  predecessorHeight finalPredecessor 2, predecessorHeight finalPredecessor 3] == [1, 0, 0, 0]
#guard predecessorHeight ([] : List ℕ) 0 == 0

end Cslib.Algorithms.Lean.SuffixArrayLCPHeightTests
