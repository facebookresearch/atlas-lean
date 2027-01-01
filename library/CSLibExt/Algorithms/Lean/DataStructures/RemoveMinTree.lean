/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Multiset.AddSub

/-!
# Minimum-root removal in a forest

The binomial and Fibonacci heaps expose their own recursion equations. Prove the common
specification from those equations without changing how either function unfolds.
-/

namespace Cslib.Algorithms.Lean

/-- For the minimum-root scan, failure implies the forest is empty. On success the selected
member and remaining sublist account for all elements, and the selected root is least.
Generalizes `BinomialForest.removeMinTree_spec` and `FibonacciForest.removeMinTree_spec`. -/
public theorem removeMinTree_spec_of_eq {α Tree : Type*} [order : LinearOrder α]
    (root : Tree → α) (elements : Tree → Multiset α)
    (remove : List Tree → Option (Tree × List Tree))
    (nil : remove [] = none)
    (cons : ∀ t ts, remove (t :: ts) = match remove ts with
      | none => some (t, [])
      | some (m, r) => if root m < root t then some (m, t :: r) else some (t, ts))
    {trees : List Tree} {out : Option (Tree × List Tree)} :
    remove trees = out → match out with
    | none => trees = []
    | some (m, r) =>
        elements m + (r.map elements).sum = (trees.map elements).sum ∧
          m ∈ trees ∧ r.Sublist trees ∧ ∀ t ∈ trees, root m ≤ root t := by
  rintro rfl
  induction trees with
  | nil => simp [nil]
  | cons t ts ih =>
      rw [cons]
      generalize remove ts = tail at ih ⊢
      rcases tail with _ | ⟨m, r⟩
      · have empty : ts = [] := ih
        subst ts
        simp
      · obtain ⟨sum, mem, sub, least⟩ := ih
        by_cases lt : root m < root t
        · simp only [lt, ↓reduceIte, List.map_cons, List.sum_cons, List.forall_mem_cons]
          refine ⟨?_, List.mem_cons_of_mem _ mem, sub.cons_cons t, lt.le, least⟩
          rw [← Multiset.add_assoc, Multiset.add_comm (elements m), Multiset.add_assoc, sum]
        · simp only [lt, ↓reduceIte, List.forall_mem_cons]
          exact ⟨rfl, by simp, by simp, le_rfl, fun x hx => (le_of_not_gt lt).trans (least x hx)⟩

end Cslib.Algorithms.Lean
