/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Indexing.AffixArray
meta import CSLibExt.Bioinformatics.Indexing.AffixArray

/-!
# Affix-link tests

Use the RNA text ACAC, with A = 0, C = 1 and the largest symbol 4 as terminator.
The two C's are both preceded by A, but only one is followed by A.
-/

namespace Cslib.Bioinformatics.Indexing.AffixArray

open Cslib.Algorithms.Lean.SuffixArray SuffixArraySearch

private def text : List ℕ := [0, 1, 0, 1]
private def fwd := text ++ [4]
private def rev := text.reverse ++ [4]

#guard lcpArray fwd = [2, 0, 1, 0]
#guard lcpArray rev = [1, 0, 2, 0]

-- C → CA → AC has depths 1 → 2 → 2. The last two intervals link back to one another.
#guard label fwd ⟨2, 3, 1⟩ = [1]
#guard saSearch rev [1] = (2, 4)
#guard label rev ⟨2, 3, 2⟩ = [1, 0]
#guard saSearch fwd [0, 1] = (0, 2)
#guard label fwd ⟨0, 1, 2⟩ = [0, 1]
#guard saSearch rev [1, 0] = (2, 4)

-- From C, extending left by A retains both reverse rows. Extending right keeps just one.
#guard saSearch fwd [1, 0] = (2, 3)
#guard (row rev 3)[1]? = some 0
#guard (row rev 3)[2]? = some 4

-- A one-letter text has a depth-zero interval including the terminator row.
example : ∃! r, IsReverse ([0] ++ [4] : List ℕ) ([0].reverse ++ [4]) ⟨0, 1, 0⟩ r := by
  apply IsLcp.existsUnique_reverse (s := [0]) (z := 4) _ (by decide)
  refine ⟨by decide, by decide, ?_, ?_, fun _ _ _ => Nat.zero_le _, ⟨0, le_rfl, by decide, ?_⟩⟩
  · intro k hk
    change k + 1 = 0 at hk
    omega
  · intro h
    exact False.elim ((by decide : ¬ 1 + 1 < ([0] ++ [4] : List ℕ).length) h)
  · rw [row, row, suffixArray, List.mergeSort_of_pairwise] <;> decide

end Cslib.Bioinformatics.Indexing.AffixArray
