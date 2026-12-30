/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.RamseySetup
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Internal edges of an augmenting petal

Adjoining a disjoint petal contributes its cross edges and its own internal edges. A subfamily
with fixed internal count costs at most a constant factor for bounded-size petals.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

open Classical in
private theorem edgesIn_induce {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    edgesIn G X = (G.induce (X : Set (Fin n))).edgeFinset.card := by
  rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G) X, edgesIn]
  congr 1
  apply filter_congr
  intro e _
  simp [subset_iff]

/-- Counting both orders of every internal edge gives the ordered adjacency count on `X × X`. -/
public theorem twice_edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) : 2 * edgesIn G X = entries G.Adj X X := by
  classical
  let H : SimpleGraph ↥X := G.induce (X : Set (Fin n))
  have hdeg (v : X) : H.degree v = (X.filter (G.Adj v.val)).card := by
    have hh := congrArg Finset.card
      (SimpleGraph.map_neighborFinset_induce (G := G) (s := (X : Set (Fin n))) v)
    rw [card_map, Finset.toFinset_coe] at hh
    rw [← H.card_neighborFinset_eq_degree]
    refine Eq.trans ?_ (hh.trans ?_)
    · apply congrArg Finset.card
      ext a
      simp only [H, SimpleGraph.mem_neighborFinset]
    · apply congrArg Finset.card
      ext w
      simp [and_comm]
  calc
    _ = 2 * H.edgeFinset.card := by
      apply congrArg (2 * ·)
      apply (edgesIn_induce G X).trans
      apply congrArg Finset.card
      ext e
      induction e using Sym2.inductionOn with
      | _ u v => simp [H]
    _ = ∑ v : X, H.degree v := H.sum_degrees_eq_twice_card_edges.symm
    _ = ∑ v : X, (X.filter (G.Adj v.val)).card := sum_congr rfl fun v _ => hdeg v
    _ = entries G.Adj X X := by
      rw [entries_eq_sum]
      exact (sum_subtype X (fun _ => Iff.rfl) (fun v => (X.filter (G.Adj v)).card)).symm

/-- Adjoining a disjoint `Y` to `X` adds its internal edge count as well as the edges between
`X` and `Y`. -/
public theorem edgesIn_union {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X Y : Finset (Fin n)) (hd : Disjoint X Y) :
    edgesIn G (X ∪ Y) = edgesIn G X + edgesIn G Y + entries G.Adj X Y := by
  have hs ⦃u v⦄ : G.Adj u v → G.Adj v u := G.adj_symm
  have h := twice_edgesIn G (X ∪ Y)
  rw [entries_union_left G.Adj hd, entries_swap G.Adj hs X (X ∪ Y), entries_union_left G.Adj hd,
    entries_swap G.Adj hs Y (X ∪ Y), entries_union_left G.Adj hd, entries_swap G.Adj hs Y X,
    ← twice_edgesIn, ← twice_edgesIn] at h
  omega

/-- For petals of size at most `k`, a subfamily with a common internal edge count retains at
least `F.card / (k² + 1)` members, expressed without rounding. -/
public theorem constant_internal_edges {n : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Finset (Fin n))) {k : ℕ} (hk : ∀ x ∈ F, x.card ≤ k) : ∃ T ⊆ F, ∃ e : ℕ,
      F.card ≤ (k ^ 2 + 1) * T.card ∧ ∀ x ∈ T, edgesIn G x = e := by
  classical
  let S := range (k ^ 2 + 1)
  have hmap : Set.MapsTo (edgesIn G) F S := by
    intro x hx
    apply mem_range.mpr
    have h := (twice_edgesIn G x).trans_le (Rel.card_interedges_le_mul G.Adj x x)
    have hbound := Nat.mul_le_mul (hk x hx) (hk x hx)
    rw [sq]
    omega
  let cls e := F.filter fun x => edgesIn G x = e
  obtain ⟨e, _, hmax⟩ := exists_max_image S (fun j => (cls j).card)
    (show S.Nonempty from ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩)
  refine ⟨cls e, filter_subset _ _, e, ?_, fun x hx => (mem_filter.mp hx).2⟩
  calc
    _ = ∑ j ∈ S, (cls j).card := card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _j ∈ S, (cls e).card := sum_le_sum hmax
    _ = _ := by simp [S]

end MathlibExt.GraphTheory.RamseyInducedSizes
