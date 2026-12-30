/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Edge count of a 2d-tree

A 2d-tree on $n$ vertices has $2n-3$ edges. The two earlier neighbours of a vertex
need not be adjacent to one another.
-/

namespace SimpleGraph

variable {V : Type*}

/-- **2d-trees.** A 2d-tree has a vertex order starting with an edge, in which each subsequent
vertex has exactly two earlier neighbours. With positions starting at zero, the counts
of earlier neighbours are $0,1,2,2,\ldots$.

Source: [K. T. Huber and M. Steel, *Reconstructing fully-resolved trees from triplet
cover distances* (§4) (not read; unverified)][hubersteel2012triplet]. -/
public inductive IsTwoDTree (G : SimpleGraph V) : Prop where
  /-- A witnessing order of all vertices, with the prescribed earlier-neighbour counts. -/
  | ofOrder {n : ℕ} (v : Fin n ≃ V) (hn : 2 ≤ n)
      (count : ∀ i : Fin n, Nat.card {j : Fin n // j < i ∧ G.Adj (v j) (v i)} = min i.val 2)

/-- **Edge count of a 2d-tree.** A 2d-tree with $n$ vertices has exactly $2n-3$ edges. -/
public theorem IsTwoDTree.ncard_edgeSet {G : SimpleGraph V} (h : G.IsTwoDTree) :
    G.edgeSet.ncard = 2 * Nat.card V - 3 := by
  obtain @⟨n, v, hn, count⟩ := h
  -- Each edge belongs to the earlier-neighbour list of its later endpoint alone.
  let P (i : Fin n) := {j : Fin n // j < i ∧ G.Adj (v j) (v i)}
  let edge : (Σ i, P i) → G.edgeSet := fun ⟨i, j⟩ => ⟨s(v j.val, v i), j.property.2⟩
  have bij : Function.Bijective edge := by
    constructor
    · rintro ⟨i, j, hji, _⟩ ⟨a, b, hba, _⟩ he
      have he' : s(v j, v i) = s(v b, v a) := congrArg Subtype.val he
      simp only [Sym2.eq_iff, v.injective.eq_iff] at he'
      rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (lt_asymm hji hba).elim
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h x y =>
        obtain ⟨i, rfl⟩ := v.surjective x
        obtain ⟨j, rfl⟩ := v.surjective y
        change G.Adj (v i) (v j) at he
        rcases lt_or_gt_of_ne (fun hij => he.ne (congrArg v hij)) with hij | hji
        · exact ⟨⟨j, i, hij, he⟩, rfl⟩
        · exact ⟨⟨i, j, hji, he.symm⟩, Subtype.ext Sym2.eq_swap⟩
  have total (m : ℕ) (hm : 2 ≤ m) : ∑ i ∈ Finset.range m, min i 2 = 2 * m - 3 := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [Finset.sum_range_succ, ih, min_eq_right hm]; omega
  calc
    G.edgeSet.ncard = Nat.card (Σ i, P i) := Nat.card_congr (Equiv.ofBijective edge bij).symm
    _ = ∑ i : Fin n, min i.val 2 := by
      rw [Nat.card_sigma]
      exact Finset.sum_congr rfl (fun i _ => count i)
    _ = ∑ i ∈ Finset.range n, min i 2 := Fin.sum_univ_eq_sum_range (fun i => min i 2) n
    _ = 2 * Nat.card V - 3 := by rw [total n hn, ← Nat.card_congr v, Nat.card_fin]

end SimpleGraph
