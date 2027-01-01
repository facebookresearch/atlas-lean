/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch.Strategy
public import Mathlib.Data.List.FinRange

/-!
# Searching a sorted array with tolls indexed by position

Use the original array indices as keys. This gives the same `BinaryTree (Fin n)` and
inorder convention as the expected-cost BST interface, but minimizes maximum paid probe
cost on successful targets and has no unsuccessful dummies.
-/

public section

namespace Cslib.Algorithms.Lean.MinimaxSearch

open BinarySearchTree

variable {C : Type*} [AddCommMonoid C] [LinearOrder C] {n : ℕ}

/-- **Minimax search for a vector of probe tolls.** Key `i` is the original sorted-array
index `i : Fin n`, and querying it costs `toll[i]` on every target that reaches it.

Source: ordered-path specialization of the vertex-toll objective in Dereniowski and Wrosz,
[§1.1](https://arxiv.org/pdf/2401.13747v1#page=2), with an explicit final equality charge. -/
@[expose] def ranked (toll : Vector C n) : C × BinaryTree (Fin n) :=
  solve (fun i : Fin n => toll[i.val]) (List.finRange n)

private theorem increasing : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr; intro i j hi hj lt; simpa using lt

/-- **Ranked tree, worst target and operational lower bound.** For nonnegative probe tolls,
every original index is found within the reported bound. When the input is nonempty, every
finite adaptive comparison plan finding all indices has some target paying at least that
much. No ordering, balance or no-repetition promise on the competing plan is needed.

Source: worst-target criterion of Dereniowski and Wrosz, [§1.1, p. 2](https://arxiv.org/pdf/2401.13747v1#page=2).
The specialization to ordered indices and redundant-plan comparison are proved here. -/
theorem ranked_spec [IsOrderedAddMonoid C] (toll : Vector C n)
    (pos : ∀ i : Fin n, 0 ≤ toll[i.val]) :
    let w := fun i : Fin n => toll[i.val]
    let z := ranked toll
    inorder z.2 = List.finRange n ∧ Ordered z.2 ∧
      (∀ i, contains i z.2 = true ∧ bill w i z.2 ≤ z.1) ∧
      (∀ T : BinaryTree (Fin n), (∀ i, contains i T = true) → 0 < n → ∃ i, z.1 ≤ bill w i T) := by
  let xs := List.finRange n; let w := fun i : Fin n => toll[i.val]
  obtain ⟨seq,_,_⟩ := solve_spec w xs; obtain ⟨ord,found,upper,_⟩ := search_spec w pos increasing
  refine ⟨seq,ord,fun i => ⟨(found i).mpr (List.mem_finRange i),upper i⟩,?_⟩
  intro T success hn
  have ne : xs ≠ [] := List.ne_nil_of_mem (List.mem_finRange (⟨0,hn⟩ : Fin n))
  let i := xs.maxOn (bill w · T) ne
  have nonneg : 0 ≤ bill w i T := by
    unfold bill; induction probes i T with
    | nil => rfl
    | cons x l ih => simpa using add_nonneg (pos x) ih
  refine ⟨i,(strategy_iff w pos increasing nonneg).mp ⟨T,fun q _ => List.mem_finRange q,?_⟩⟩
  exact fun x m => ⟨success x,List.le_apply_maxOn_of_mem (f := (bill w · T)) m⟩

end Cslib.Algorithms.Lean.MinimaxSearch
