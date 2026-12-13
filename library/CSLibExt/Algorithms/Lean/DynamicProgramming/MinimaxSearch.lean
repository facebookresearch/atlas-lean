/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch.Intervals
public import Mathlib.Order.Bounds.Defs

/-!
# A minimax ordered search tree and an attaining target

For strictly increasing keys and nonnegative probe tolls, the optimal peak bounds every
search bill. On a nonempty input some key attains the peak. The empty input has zero
optimal cost and no target. No probabilities, gap frequencies or rotations enter the objective.
-/

public section

namespace Cslib.Algorithms.Lean.MinimaxSearch

open BinarySearchTree

variable {α C : Type*} [AddCommMonoid C] [LinearOrder C]

/-- **Optimal tree and worst-case probe toll.** Build all half-open intervals of the
original key list in an array table; return its full-interval cost and actual tree. The
order-theoretic search specification requires a strictly increasing input. For empty input
the tree is empty and the conventional cost is zero.

Source: computed here for the ordered-path specialization of the paid vertex search model
of Dereniowski and Wrosz, [§1.1](https://arxiv.org/pdf/2401.13747v1#page=2). -/
def solve (w : α → C) : List α → C × BinaryTree α
  | [] => (0,.nil)
  | a::as =>
    let keys := (a::as).toArray
    let key := fun i : ℕ => keys[i]?.getD a
    entry (rows w key keys.size (keys.size+1)) keys.size 0

variable [IsOrderedAddMonoid C]

/-- **Global minimum over all trees with the prescribed inorder.** The constructed
tree has exactly the supplied labels and attains the reported weighted height. Every
binary tree on that inorder is a competitor, independently of how it chooses its roots.

Source: proved here for the minimax (not average-case) objective of Dereniowski and
Wrosz, [§1.1, p. 2](https://arxiv.org/pdf/2401.13747v1#page=2). -/
theorem solve_spec (w : α → C) (keys : List α) :
    inorder (solve w keys).2 = keys ∧ peak w (solve w keys).2 = (solve w keys).1 ∧
      IsLeast {c | ∃ U, inorder U = keys ∧ peak w U = c} (solve w keys).1 := by
  cases keys with
  | nil =>
    refine ⟨rfl,rfl,⟨.nil,rfl,rfl⟩,?_⟩; rintro _ ⟨U,h,rfl⟩
    cases U with
    | nil => exact le_rfl
    | node => simp at h
  | cons a as =>
    let ks := a::as; let f := fun i : ℕ => ks.toArray[i]?.getD a
    have full : slice f 0 ks.length = ks := by
      apply List.ext_getElem; · simp [slice]
      intro i h hi; simp [slice,f,hi,List.getElem_range']
    have ⟨seq,cost,best⟩ := entry_spec w f ks.length (ks.length+1) ks.length 0 (by omega) (by omega)
    rw [full] at seq best
    exact ⟨seq,cost,⟨_,seq,cost⟩,fun _ ⟨U,ord,eq⟩ => eq ▸ best U ord⟩

variable [LinearOrder α]

/-- **Successful searches within the minimax guarantee.** For strictly increasing input keys
and nonnegative probe tolls, the returned tree satisfies the strict BST invariant, recognizes
exactly the input keys, and bounds every search bill by the reported optimum. On a nonempty
input some key attains that bound.

Source: the maximum over successful targets is the criterion in Dereniowski and Wrosz,
[§1.1](https://arxiv.org/pdf/2401.13747v1#page=2); here the final equality probe is charged. -/
theorem search_spec (w : α → C) (pos : ∀ q, 0 ≤ w q) {keys : List α}
    (sorted : keys.Pairwise (· < ·)) :
    let z := solve w keys
    Ordered z.2 ∧ (∀ x, contains x z.2 = true ↔ x ∈ keys) ∧
    (∀ x, bill w x z.2 ≤ z.1) ∧ (keys ≠ [] → ∃ x ∈ keys, bill w x z.2 = z.1) := by
  obtain ⟨seq,cost,_⟩ := solve_spec w keys
  have ord := (ordered_iff _).mpr (seq ▸ sorted)
  refine ⟨ord,fun x => (contains_eq_true_iff ord).trans ((mem_inorder).symm.trans ?_),
    fun x => cost ▸ bill_le w pos x _,?_⟩
  · rw [seq]
  · intro ne; have tree : (solve w keys).2 ≠ .nil := fun h => ne (h ▸ seq).symm
    obtain ⟨x,m,_,eq⟩ := peak_attained w pos ord tree
    exact ⟨x,seq ▸ m,eq.trans cost⟩

/-- **Attaining adversarial target.** Select an actual input key of largest traced toll,
not just an abstract most expensive branch. The empty list has no such target.

Source: certificate constructed here for the worst-target objective of Dereniowski and
Wrosz, [§1.1](https://arxiv.org/pdf/2401.13747v1#page=2). -/
def worstTarget (w : α → C) (keys : List α) (T : BinaryTree α) : Option α :=
  keys.maxOn? (bill w · T)

/-- **Operational certificate for the optimal bound.** For strictly increasing input keys
and nonnegative probe tolls, ordinary BST search finds any key returned by `worstTarget`
for the solver's tree and charges exactly the reported optimal cost.

Source: proved here for equality-confirmed search following Dereniowski and Wrosz,
[§1.1, p. 2](https://arxiv.org/pdf/2401.13747v1#page=2). -/
theorem worstTarget_spec (w : α → C) (pos : ∀ q, 0 ≤ w q) {keys : List α}
    (sorted : keys.Pairwise (· < ·)) {x} (h : worstTarget w keys (solve w keys).2 = some x) :
    x ∈ keys ∧ contains x (solve w keys).2 = true ∧
      bill w x (solve w keys).2 = (solve w keys).1 := by
  have ne : keys ≠ [] := by rintro rfl; simp [worstTarget] at h
  rw [worstTarget,List.maxOn?_eq_some_maxOn ne,Option.some.injEq] at h; subst x
  obtain ⟨_,ok,bound,att⟩ := search_spec w pos sorted
  obtain ⟨q,m,cost⟩ := att ne; have inKeys : keys.maxOn (bill w · (solve w keys).2) ne ∈ keys :=
    List.maxOn_mem
  have lower := List.le_apply_maxOn_of_mem (f := (bill w · (solve w keys).2)) m
  exact ⟨inKeys,(ok _).mpr inKeys,le_antisymm (bound _) (cost ▸ lower)⟩

end Cslib.Algorithms.Lean.MinimaxSearch
