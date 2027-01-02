/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MinimumUltrametricTreeMemNP

/-! # Tests for the MINIMUM ULTRAMETRIC TREE verifier -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumUltrametricTreeMemNP

open MetaMathlibExt.Complexity.NPComplete.MinimumUltrametricTree

example : minimumUltrametricTreeDec ∈ Cslib.Complexity.NP :=
  minimumUltrametricTree_mem_NP

private def input (k : ℕ) : MinimumUltrametricTreeInstance :=
  ([[0, 3, 3], [3, 0, 2], [3, 2, 0]], k)

-- The records with the clusters and dates `r` and the entries `e`.
private def cert (r : List (List ℕ × ℕ)) (e : List ℕ) : List (List ℕ × ℕ × ℕ) :=
  List.zipWith (fun ρ x => (ρ.1, ρ.2, x)) r e

-- The leaves, the cluster `{1, 2}` at date `2` and the root at date `3`. The entries of the
-- records are the doubled edge weights `3`, `2`, `2` and `1` above the leaves `0`, `1`, `2` and
-- above `{1, 2}`, in total `8` (total edge weight `4`), then the root placeholder `0`.
private def tree : List (List ℕ × ℕ) := [([0], 0), ([1], 0), ([2], 0), ([2, 1], 2), ([0, 1, 2], 3)]

example : check (input 4) (cert tree [3, 2, 2, 1, 0]) = true := by decide +kernel

-- The bound `K = 3` is below the total edge weight `4`, half the sum of the entries.
example : check (input 3) (cert tree [3, 2, 2, 1, 0]) = false := by decide +kernel

-- An entry that does not reach the parent's date is rejected.
example : check (input 4) (cert tree [3, 1, 2, 1, 0]) = false := by decide +kernel

-- Without the record of the leaf `2` the certificate is rejected.
example : check (input 4) (cert (tree.erase ([2], 0)) [3, 2, 1, 0]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.MinimumUltrametricTreeMemNP
