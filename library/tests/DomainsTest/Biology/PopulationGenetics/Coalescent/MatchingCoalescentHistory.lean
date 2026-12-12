/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.MatchingCoalescentHistory
import Mathlib.Data.Fintype.Pi

/-!
# Tests for matching coalescent histories

On the caterpillar `((a, b), c)`: a history built from its branches, which places the cherry node
on the root branch, read back through `branch` and `prefixEquiv`; the two histories of the
caterpillar, and the four of the balanced tree on four leaves, counted from the definition; and a
map placing a node below itself, which breaks condition (a).
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.MatchingCoalescentHistory

open MathlibExt.Biology.Phylogenetics.TreeCount PlaneTree
open MathlibExt.Biology.PopulationGenetics.CoalescentHistories

/-- The caterpillar `((a, b), c)`, with internal nodes `[]` and `[0]`. -/
abbrev cat3 : PlaneTree (Fin 3) :=
  .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)

/-- The history of the caterpillar that places both internal nodes on the root branch. -/
def rootHistory : MatchingCoalescentHistory cat3.shape :=
  .ofPrefix (fun _ => []) (fun _ => List.nil_prefix) fun _ _ _ => List.nil_prefix

example : rootHistory.branch ⟨[false], by decide⟩ = [] := rfl

example : (MatchingCoalescentHistory.prefixEquiv cat3 rootHistory).1 ⟨[false], by decide⟩ = [] :=
  rfl

example : (MatchingCoalescentHistory.prefixEquiv cat3).symm
    (MatchingCoalescentHistory.prefixEquiv cat3 rootHistory) = rootHistory :=
  Equiv.symm_apply_apply _ _

/-- The caterpillar has two histories: the cherry node goes to its own branch or to the root
branch. -/
example : numMatchingHistories cat3.shape = 2 := by
  rw [numMatchingHistories, MatchingCoalescentHistory, Nat.card_eq_fintype_card]
  decide

/-- The balanced tree `((a, b), (c, d))` has `2 · 2 = 4` histories. -/
example : numMatchingHistories
    (PlaneTree.node (.node (.leaf (0 : Fin 4)) (.leaf 1)) (.node (.leaf 2) (.leaf 3))).shape =
      4 := by
  rw [numMatchingHistories, MatchingCoalescentHistory, Nat.card_eq_fintype_card]
  decide

/-- Placing the cherry node `[0]` on the branch of the leaf `[0, 0]`, below itself, breaks
condition (a): the leaf `[0, 1]` below the cherry node is not below that branch. -/
example : ¬ ∀ x ∈ leafAddrs cat3.shape, [false] <+: x → [false, false] <+: x := by
  decide

end DomainsTest.Biology.PopulationGenetics.Coalescent.MatchingCoalescentHistory
