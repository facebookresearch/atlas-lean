/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Costs of successful probes in an ordered search tree

The toll belongs to the *probed key*, not the query target. Ordinary BST search pays for
the equality probe as well. With nonnegative tolls, weighted height bounds every bill.
In a nonempty tree with strictly increasing inorder keys, some successful target attains
that height.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MinimaxSearch

open BinarySearchTree

variable {α C : Type*}

/-- **Actual probe sequence for a target.** The node tested for equality is included before
stopping. A miss stops when it reaches an empty child; misses are not optimization targets.

Source: Dereniowski and Wrosz, [§1.1, p. 2](https://arxiv.org/pdf/2401.13747v1#page=2),
for vertex queries with an equality or direction answer. Here equality must be confirmed. -/
def probes [LinearOrder α] (x : α) : BinaryTree α → List α
  | .nil => []
  | .node r l h => r :: (if x < r then probes x l else if r < x then probes x h else [])

/-- **Toll of a search.** Add the toll at every probed key, including the successful
last probe. A singleton therefore costs its own toll, rather than zero by inference.

Source: Dereniowski and Wrosz, [§1.1](https://arxiv.org/pdf/2401.13747v1#page=2), for summing
query costs. The equality charge is explicit in the model here. -/
def bill [LinearOrder α] [AddMonoid C] (w : α → C) (x : α) (T : BinaryTree α) : C :=
  ((probes x T).map w).sum

/-- **Weighted height of a comparison tree.** An empty tree has cost zero. At a node,
pay its probe toll and then take the larger of the two child costs. With nonnegative
tolls on an ordered tree this is the worst cost of a successful target, when one exists.

Source: path specialization of the maximum query cost in Dereniowski and Wrosz,
[§1.1](https://arxiv.org/pdf/2401.13747v1#page=2); the operational equality is proved here. -/
def peak [Zero C] [Add C] [Max C] (w : α → C) : BinaryTree α → C
  | .nil => 0
  | .node r l h => w r + max (peak w l) (peak w h)

/-- **Increasing inorder is exactly BST ordering.** Use the existing inorder traversal
and strict subtree invariant on the same binary tree.

Source: proved here for the ordered-key specialization of the decision trees in
Dereniowski and Wrosz, [Definition 2.1, p. 7](https://arxiv.org/pdf/2401.13747v1#page=7). -/
theorem ordered_iff [LinearOrder α] (T : BinaryTree α) :
    Ordered T ↔ (inorder T).Pairwise (· < ·) := by
  refine ⟨ordered_inorder,?_⟩; induction T with
  | nil => intro _; trivial
  | node r l h il ih =>
    intro sorted; rw [inorder_node,List.pairwise_append] at sorted
    obtain ⟨left,right,cross⟩ := sorted; obtain ⟨gt,ord⟩ := List.pairwise_cons.mp right
    exact ⟨il left,ih ord,
      all_iff_forall_mem.mpr (fun x m => cross x (mem_inorder.mpr m) _ (.head _)),
      all_iff_forall_mem.mpr (fun x m => gt x (mem_inorder.mpr m))⟩

section Cost
variable [LinearOrder α] [AddCommMonoid C] [LinearOrder C] [IsOrderedAddMonoid C]

omit [LinearOrder α] in
private theorem peak_nonneg (w : α → C) (pos : ∀ q, 0 ≤ w q) (U : BinaryTree α) : 0 ≤ peak w U := by
    induction U with
    | nil => rfl
    | node q l r il _ => exact add_nonneg (pos q) (il.trans (le_max_left ..))

/-- **Nonnegative probe tolls sum to at most the weighted height.** This bound holds
even on an unsuccessful branch. It assigns no probability or cost to dummy keys.

Source: derived here for the worst-target objective in Dereniowski and Wrosz,
[§1.1, p. 2](https://arxiv.org/pdf/2401.13747v1#page=2). -/
theorem bill_le (w : α → C) (pos : ∀ q, 0 ≤ w q) (x : α) (T : BinaryTree α) :
    bill w x T ≤ peak w T := by
  induction T with
  | nil => exact le_rfl
  | node k l r il ir =>
    simp only [bill,probes,List.map_cons,List.sum_cons,peak]
    apply add_le_add_right; split
    · exact il.trans (le_max_left ..)
    · split
      · exact ir.trans (le_max_right ..)
      · exact (peak_nonneg w pos l).trans (le_max_left ..)

/-- **A successful search attains weighted height.** In a nonempty strictly ordered tree
with nonnegative tolls, follow a more costly nonempty child to find an attaining target.
When both children have zero cost, probing the root already attains the bound.

Source: derived here for nonnegative path-query tolls, following the maximum over targets
in Dereniowski and Wrosz, [§1.1](https://arxiv.org/pdf/2401.13747v1#page=2). -/
theorem peak_attained (w : α → C) (pos : ∀ q, 0 ≤ w q) {T : BinaryTree α} (ord : Ordered T)
    (ne : T ≠ .nil) : ∃ x ∈ inorder T, contains x T = true ∧ bill w x T = peak w T := by
  induction T with
  | nil => exact (ne rfl).elim
  | node k l r il ir =>
    obtain ⟨ol,orr,sm,bg⟩ := ord
    by_cases zero : max (peak w l) (peak w r) = 0
    · exact ⟨k,by simp,by simp [contains],by simp [bill,probes,peak,zero]⟩
    have positive : 0 < max (peak w l) (peak w r) := lt_of_le_of_ne
      ((peak_nonneg w pos l).trans (le_max_left ..)) (Ne.symm zero)
    by_cases takeLeft : peak w r ≤ peak w l
    · rw [max_eq_left takeLeft] at positive
      obtain ⟨x,mem,found,b⟩ := il ol (by rintro rfl; exact (lt_irrefl _ positive))
      have less := all_iff_forall_mem.mp sm x (mem_inorder.mp mem)
      exact ⟨x,by simp [mem],by simp [contains,less,found],by
        simpa [bill,probes,less,peak,max_eq_left takeLeft] using congrArg (w k + ·) b⟩
    · have takeRight := le_of_lt (lt_of_not_ge takeLeft); rw [max_eq_right takeRight] at positive
      obtain ⟨x,mem,found,b⟩ := ir orr (by rintro rfl; exact (lt_irrefl _ positive))
      have more := all_iff_forall_mem.mp bg x (mem_inorder.mp mem)
      exact ⟨x,by simp [mem],by simp [contains,more,not_lt_of_gt more,found],by
        simpa [bill,probes,more,not_lt_of_gt more,peak,max_eq_right takeRight] using
          congrArg (w k + ·) b⟩

end Cost

end Cslib.Algorithms.Lean.MinimaxSearch
