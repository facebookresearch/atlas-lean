/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Basic.NNReal.Defs
public import MathlibExt.Combinatorics.Enumerative.CollessIndex
import Mathlib.Algebra.BigOperators.Fin

/-!
# The first-order balance value metaconcept

The balance value sequence of a rooted binary tree shape, the balance values of its inner
vertices in ascending order, and the first-order balance value metaconcept, the sum of a
function of the balance values. Both keep the names they had in
`WantedExt.Biology.BalanceValueMetaconceptWanted`.

## Main results

* `WantedExt.Biology.BalanceValueMetaconceptWanted.balanceValueMetaconcept`: the basic
  properties of the balance value sequence and of the metaconcept.
-/

@[expose] public section

namespace WantedExt.Biology.BalanceValueMetaconceptWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped BigOperators NNReal

/-- The balance values of the inner vertices in ascending order, retaining multiplicities. -/
def balanceValueSequence (t : PlaneTree Unit) : List ℕ :=
  t.balanceValues.sort (· ≤ ·)

/-- The first-order balance value metaconcept on finite rooted binary tree shapes with
`n ≥ 1` leaves. A representative is a `PlaneTree Unit`: `leaf ()` is a single vertex,
at once root and leaf, and `node l r` has exactly two nonempty child trees. There are
no unary vertices. `Relation.EqvGen PlaneTree.Swap` identifies drawings differing by
exchanges of children, so the sequence and statistic descend to unlabelled, unordered
rooted-tree isomorphism classes.

The existing `PlaneTree.balanceValues` contributes `Nat.dist l.leaves.card r.leaves.card`
at each inner vertex and nothing at a leaf. The ascending sequence retains all contributions
and has length `n - 1`. For arbitrary `f : ℝ≥0 → ℝ`, the statistic is both the sum over
inner vertices, enumerated with multiplicity by `balanceValues`, and the sum over the
sequence indices. A one-leaf tree has an empty sequence and statistic zero. Properties
such as increasingness or convexity, when imposed on `f`, concern its nonnegative-real domain.

Source: Mareike Fischer, Tom Niklas Hamann, and Kristina Wicke, "Metaconcepts of rooted tree
balance", Bulletin of Mathematical Biology 87(9) (2025), 134,
https://doi.org/10.1007/s11538-025-01509-y (arXiv:2506.08614), Section 2.1, pp. 3–4
(rooted trees and balance values), p. 7 (balance value sequence), and p. 8 (order one, `c = 0`). -/
theorem balanceValueMetaconcept :
    ∃ Φ : (ℝ≥0 → ℝ) → PlaneTree Unit → ℝ,
      (∀ (n : ℕ) (t : PlaneTree Unit), 1 ≤ n → t.leaves.card = n →
        (balanceValueSequence t : Multiset ℕ) = t.balanceValues ∧
        (balanceValueSequence t).Pairwise (· ≤ ·) ∧
        (balanceValueSequence t).length = n - 1 ∧
        ∀ f : ℝ≥0 → ℝ,
          Φ f t = (t.balanceValues.map (fun b : ℕ => f (b : ℝ≥0))).sum ∧
          Φ f t = ∑ i : Fin (balanceValueSequence t).length,
            f ((balanceValueSequence t).get i : ℝ≥0)) ∧
      (∀ s t : PlaneTree Unit, Relation.EqvGen PlaneTree.Swap s t →
        balanceValueSequence s = balanceValueSequence t ∧
        ∀ f : ℝ≥0 → ℝ, Φ f s = Φ f t) ∧
      (∀ t : PlaneTree Unit, t.leaves.card = 1 →
        balanceValueSequence t = [] ∧ ∀ f : ℝ≥0 → ℝ, Φ f t = 0) := by
  -- Exchanging the children of a vertex keeps the leaves and the balance values.
  have hswap : ∀ {s t : PlaneTree Unit}, PlaneTree.Swap s t →
      s.leaves = t.leaves ∧ s.balanceValues = t.balanceValues := by
    intro s t h
    induction h with
    | root l r =>
      exact ⟨by simp [PlaneTree.leaves, add_comm], by
        simp [PlaneTree.balanceValues, Nat.dist_comm, add_comm]⟩
    | left r _ ih =>
      exact ⟨by simp [PlaneTree.leaves, ih.1], by simp [PlaneTree.balanceValues, ih.1, ih.2]⟩
    | right l _ ih =>
      exact ⟨by simp [PlaneTree.leaves, ih.1], by simp [PlaneTree.balanceValues, ih.1, ih.2]⟩
  have hgen : ∀ {s t : PlaneTree Unit}, Relation.EqvGen PlaneTree.Swap s t →
      s.balanceValues = t.balanceValues := by
    intro s t h
    induction h with
    | rel _ _ h => exact (hswap h).2
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  -- A tree with `n` leaves has `n - 1` balance values, one per inner vertex.
  have hcard : ∀ t : PlaneTree Unit, t.balanceValues.card + 1 = t.leaves.card := by
    intro t
    induction t with
    | leaf a => simp [PlaneTree.balanceValues, PlaneTree.leaves]
    | node l r hl hr =>
      simp only [PlaneTree.balanceValues, PlaneTree.leaves, Multiset.card_cons,
        Multiset.card_add]
      omega
  refine ⟨fun f t => (t.balanceValues.map (fun b : ℕ => f (b : ℝ≥0))).sum, ?_, ?_, ?_⟩
  · intro n t _ hn
    refine ⟨Multiset.sort_eq _ _, Multiset.pairwise_sort _ _, ?_, fun f => ⟨rfl, ?_⟩⟩
    · rw [balanceValueSequence, Multiset.length_sort]
      have := hcard t
      omega
    · have key : ∀ l : List ℕ, ∑ i : Fin l.length, f (l.get i : ℝ≥0) =
          (l.map fun b : ℕ => f (b : ℝ≥0)).sum := fun l => by
        simpa using Fin.sum_univ_fun_getElem l (fun b : ℕ => f (b : ℝ≥0))
      rw [key, ← Multiset.sum_coe, ← Multiset.map_coe, balanceValueSequence, Multiset.sort_eq]
  · intro s t h
    have hb := hgen h
    exact ⟨by rw [balanceValueSequence, balanceValueSequence, hb], fun f => by simp only [hb]⟩
  · intro t ht
    cases t with
    | leaf a =>
      exact ⟨by simp [balanceValueSequence, PlaneTree.balanceValues], fun f => by
        simp [PlaneTree.balanceValues]⟩
    | node l r =>
      have := hcard (PlaneTree.node l r)
      have h1 := hcard l
      have h2 := hcard r
      simp only [PlaneTree.balanceValues, PlaneTree.leaves, Multiset.card_cons,
        Multiset.card_add] at this ht
      omega

end WantedExt.Biology.BalanceValueMetaconceptWanted
