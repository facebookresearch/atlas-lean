/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TreeVectorRepresentation

/-!
# Tests for the vector representation of rooted binary phylogenetic trees

The examples and the non-example of a tree representation from the source, the encoding of the
five-taxon tree of the source's encoding example, invariance of the encoding under exchanging
children, the boundary cases `n = 0` and `n = 1`, the counts for `n = 2, 3, 4`, a HOP, and the
diameter bound of the HOP graph on four taxa.
-/

open scoped Nat

namespace DomainsTest.Biology.Phylogenetics.TreeVectorRepresentation

open MathlibExt.Biology.Phylogenetics.TreeCount PlaneTree
open Domains.Biology.Phylogenetics.TreeVectorRepresentation

-- The source's example and non-example on four taxa: in the second list the first `2` comes
-- after the second `1`.
example : IsTreeRep 4 [1, 3, 2, 1, 2, 4, 3, 4] := by decide
example : ¬ IsTreeRep 4 [1, 3, 1, 2, 4, 2, 3, 4] := by decide

-- A list of the right shape fails when a second occurrence comes too early.
example : ¬ IsTreeRep 3 [1, 2, 3, 1, 3, 2] := by decide

-- Boundary cases: the empty list is not a representation for `n = 0`; `(1, 1)` is one for `n = 1`.
example : ¬ IsTreeRep 0 [] := by decide
example : IsTreeRep 1 [1, 1] := by decide

-- The tree `((1, 2), ((3, 4), 5))` is encoded as `1 3 2 1 2 5 4 3 4 5`.
private def fig : PlaneTree ℕ :=
  node (node (leaf 1) (leaf 2)) (node (node (leaf 3) (leaf 4)) (leaf 5))

example : labellingSeq fig 1 = [3, 2] ∧ labellingSeq fig 3 = [5, 4] ∧
    labellingSeq fig 2 = [] := by decide

example : treeVector 5 fig = [1, 3, 2, 1, 2, 5, 4, 3, 4, 5] := by decide

example : IsTreeRep 5 (treeVector 5 fig) := by decide

-- Exchanging the children at every internal node of `fig` leaves its encoding unchanged;
-- `treeVector_eq_of_eqvGen` proves this for any exchanges in a drawing with distinct leaf labels.
example : treeVector 5 (node (node (leaf 5) (node (leaf 4) (leaf 3))) (node (leaf 2) (leaf 1))) =
    treeVector 5 fig := by decide

-- The counts `1`, `3` and `15` for two, three and four taxa.
example : Nat.card {v : List ℕ // IsTreeRep 2 v} = 1 := by
  rw [(bijective_treeRepOf_and_nat_card 2).2 (by norm_num)]; rfl
example : Nat.card {v : List ℕ // IsTreeRep 3 v} = 3 := by
  rw [(bijective_treeRepOf_and_nat_card 3).2 (by norm_num)]; rfl
example : Nat.card {v : List ℕ // IsTreeRep 4 v} = 15 := by
  rw [(bijective_treeRepOf_and_nat_card 4).2 (by norm_num)]; rfl

-- The HOP that moves the first `3` of `1 3 2 1 2 5 4 3 4 5` just before the second `2`.
example : hop [1, 3, 2, 1, 2, 5, 4, 3, 4, 5] 3 3 = [1, 2, 1, 3, 2, 5, 4, 3, 4, 5] := by decide

example : IsHop 5 [1, 3, 2, 1, 2, 5, 4, 3, 4, 5] [1, 2, 1, 3, 2, 5, 4, 3, 4, 5] :=
  ⟨3, by decide, 3, by decide, by decide, by decide, by decide⟩

-- Both lists are tree representations, so they are adjacent in the HOP graph.
example : (hopGraph 5).Adj ⟨[1, 3, 2, 1, 2, 5, 4, 3, 4, 5], by decide⟩
    ⟨[1, 2, 1, 3, 2, 5, 4, 3, 4, 5], by decide⟩ :=
  ⟨by decide, .inl ⟨3, by decide, 3, by decide, by decide, by decide, by decide⟩⟩

-- The second `2` of `1 3 2 1 2 5 4 3 4 5` is at position `4`, the bound on new positions of the
-- first `3` in a HOP.
example : secondIdx 2 [1, 3, 2, 1, 2, 5, 4, 3, 4, 5] = 4 := by decide

-- The HOP graph on four taxa is connected, with diameter at most two.
example : (hopGraph 4).Connected ∧ (hopGraph 4).ediam ≤ 2 :=
  hopGraph_connected_and_ediam_le 4 (by norm_num)

end DomainsTest.Biology.Phylogenetics.TreeVectorRepresentation
