/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch

/-!
# Lower bound for adaptive, possibly redundant probes

A comparison decision plan is a binary tree of probes. It need not itself be ordered or
use each key once: the target controls the less, equal or greater answer, and equality
is the only success. For strictly increasing input keys and nonnegative probe tolls,
normalize the plan on a consecutive interval of possible keys. Outside probes have only
one possible answer there and can be skipped at no greater cost. At an inside probe,
recurse on the two surviving intervals.
-/

public section

namespace Cslib.Algorithms.Lean.MinimaxSearch

open BinarySearchTree

variable {α C : Type*} [LinearOrder α] [AddCommMonoid C] [LinearOrder C] [IsOrderedAddMonoid C]

private def Located (x : α) (keys : List α) := x ∈ keys ∨
  (∀ y ∈ keys, y < x) ∨ (∀ y ∈ keys, x < y)

private theorem located_split {q x : α} {L R : List α}
    (small : ∀ a ∈ L, a < q) (large : ∀ b ∈ R, q < b) (h : Located x (L ++ q::R)) :
    Located x L ∧ Located x R := by
  rcases h with m | gt | lt
  · rcases List.mem_append.mp m with l | r
    · exact ⟨.inl l,.inr (.inr (fun y m => (small x l).trans (large y m)))⟩
    · rcases List.mem_cons.mp r with rfl | r
      · exact ⟨.inr (.inl small),.inr (.inr large)⟩
      · exact ⟨.inr (.inl (fun y m => (small y m).trans (large x r))),.inl r⟩
  · exact ⟨.inr (.inl (fun y m => gt y (List.mem_append_left _ m))),
      .inr (.inl (fun y m => gt y (List.mem_append_right _ (.tail _ m))))⟩
  · exact ⟨.inr (.inr (fun y m => lt y (List.mem_append_left _ m))),
      .inr (.inr (fun y m => lt y (List.mem_append_right _ (.tail _ m))))⟩

private theorem normalize (w : α → C) (pos : ∀ q, 0 ≤ w q) (T : BinaryTree α) (keys : List α)
    (sorted : keys.Pairwise (· < ·)) (loc : ∀ x ∈ T, Located x keys)
    (paid cap : C) (le : paid ≤ cap)
    (legal : ∀ x ∈ keys, contains x T = true ∧ paid + bill w x T ≤ cap) :
    ∃ U, inorder U = keys ∧ paid + peak w U ≤ cap := by
  induction T generalizing keys paid with
  | nil =>
    have eq : keys = [] := by
      by_contra bad; obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil _ bad
      exact Bool.noConfusion (legal x h).1
    exact ⟨.nil,eq.symm,by simpa [peak] using le⟩
  | node q A B ia ib =>
    have lhs (x : α) (m : x ∈ keys) (lt : x < q) :
        contains x A = true ∧ (paid + w q) + bill w x A ≤ cap := by
      simpa [contains,bill,probes,lt,add_assoc] using legal x m
    have rhs (x : α) (m : x ∈ keys) (lt : q < x) :
        contains x B = true ∧ (paid + w q) + bill w x B ≤ cap := by
      simpa [contains,bill,probes,lt,not_lt_of_gt lt,add_assoc] using legal x m
    have split := loc q (mem_node.mpr (.inr (.inl rfl)))
    rcases split with queried | left | right
    · obtain ⟨L,R,rfl⟩ := List.append_of_mem queried
      obtain ⟨ol,ord,cross⟩ := List.pairwise_append.mp sorted
      obtain ⟨large,orr⟩ := List.pairwise_cons.mp ord
      have small := fun y m => cross y m q (.head _)
      have step : paid + w q ≤ cap := by
        simpa [bill,probes] using (legal q (by simp)).2
      obtain ⟨l,el,cl⟩ := ia L ol (fun x mx => (located_split small large
        (loc x (mem_node.mpr (.inl mx)))).1) (paid+w q) step
        (fun x m => lhs x (List.mem_append_left _ m) (small x m))
      obtain ⟨r,er,cr⟩ := ib R orr (fun x mx => (located_split small large
        (loc x (mem_node.mpr (.inr (.inr mx))))).2) (paid+w q) step
        (fun x m => rhs x (List.mem_append_right _ (.tail _ m)) (large x m))
      refine ⟨.node q l r,by simp [el,er],?_⟩; change paid + (w q + max _ _) ≤ cap
      rcases le_total (peak w l) (peak w r) with h | h
      · simpa [max_eq_right h,add_assoc] using cr
      · simpa [max_eq_left h,add_assoc] using cl
    · apply ia keys sorted (fun x m => loc x (mem_node.mpr (.inl m))) paid le
      intro x m; obtain ⟨found,b⟩ := lhs x m (left x m)
      exact ⟨found,(add_le_add_left (le_add_of_nonneg_right (pos q)) _).trans b⟩
    · apply ib keys sorted (fun x m => loc x (mem_node.mpr (.inr (.inr m)))) paid le
      intro x m; obtain ⟨found,b⟩ := rhs x m (right x m)
      exact ⟨found,(add_le_add_left (le_add_of_nonneg_right (pos q)) _).trans b⟩

/-- **Sharp budget for finite adaptive comparison strategies.** Assume strictly increasing
input keys and nonnegative probe tolls. A plan may repeat input keys and need not be an
ordered tree. It must find each target by an equality probe and may probe only input keys.
Such a plan exists within a given nonnegative budget for every target exactly when the
solver's minimax value fits. This includes the empty input.

Source: Dereniowski and Wrosz, [§1.1](https://arxiv.org/pdf/2401.13747v1#page=2), for
deterministic adaptive queries. The normalization of redundant comparisons is proved here. -/
theorem strategy_iff (w : α → C) (pos : ∀ q, 0 ≤ w q) {keys : List α} (ord : keys.Pairwise (· < ·))
    {cap : C} (nonneg : 0 ≤ cap) : (∃ T : BinaryTree α, (∀ q ∈ T, q ∈ keys) ∧
      ∀ x ∈ keys, contains x T = true ∧ bill w x T ≤ cap) ↔ (solve w keys).1 ≤ cap := by
  constructor
  · rintro ⟨T,allowed,ok⟩
    obtain ⟨U,seq,ub⟩ := normalize w pos T keys ord (fun x m => .inl (allowed x m)) 0 cap nonneg
      (by simpa using ok)
    exact ((solve_spec w keys).2.2.2 ⟨U,seq,rfl⟩).trans (by simpa using ub)
  · intro ub; obtain ⟨_,found,cost,_⟩ := search_spec w pos ord
    refine ⟨(solve w keys).2,?_,fun x m => ⟨(found x).mpr m,(cost x).trans ub⟩⟩
    intro q m; rw [← (solve_spec w keys).1]; exact mem_inorder.mpr m

end Cslib.Algorithms.Lean.MinimaxSearch
