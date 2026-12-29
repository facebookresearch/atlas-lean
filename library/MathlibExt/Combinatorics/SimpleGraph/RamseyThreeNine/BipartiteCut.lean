/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.InducedCuts

/-!
# A dense eight-vertex subgraph

In a triangle-free graph, consider eight vertices of internal degree at most five carrying
at least fourteen edges. The neighbors of a vertex of maximum internal degree form one
independent part. An edge in the remainder would force fewer than fourteen edges.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {H A : Finset V}

private theorem add_edge [DecidableEq V] (ht : G.CliqueFree 3) (ha : G.IsIndepSet A)
    {x y : V} (hxy : G.Adj x y) (hd : Disjoint A {x, y}) :
    (Rel.interedges G.Adj (A ∪ {x, y}) (A ∪ {x, y})).card ≤ 2 * A.card + 2 := by
  let _ := G.symm
  let P : Finset V := {x, y}
  let U := A ∪ P
  have hp : P.card = 2 := Finset.card_pair hxy.ne
  have atMost (v : V) : (P.filter (G.Adj v)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha' b hb'
    obtain ⟨ha', hva⟩ := Finset.mem_filter.mp ha'
    obtain ⟨hb', hvb⟩ := Finset.mem_filter.mp hb'
    have h := G.isIndepSet_neighborSet_of_triangleFree ht v
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · rfl
    · exact False.elim (h hva hvb hxy.ne hxy)
    · exact False.elim (h hvb hva hxy.ne hxy)
    · rfl
  have pp := count_le (s := P) (fun v _ => atMost v)
  have ap := count_le (s := A) (fun v _ => atMost v)
  have h1 := partition_count G U (show A ⊆ U from Finset.subset_union_left)
  have h2 := partition_count G P (show A ⊆ U from Finset.subset_union_left)
  have h3 := partition_count G A (show A ⊆ U from Finset.subset_union_left)
  have hsub : U \ A = P := Finset.union_sdiff_cancel_left hd
  rw [hsub, Rel.card_interedges_comm P U, Rel.card_interedges_comm A U] at h1
  rw [hsub] at h2
  rw [hsub, independent_count ha, Rel.card_interedges_comm P A] at h3
  change (Rel.interedges G.Adj U U).card ≤ _
  omega

/-- If eight vertices in a triangle-free graph carry at least fourteen edges and have
internal degrees at most five, some independent three- or four-set among them is incident
to at least fourteen of these edges. -/
theorem dense_eight (ht : G.CliqueFree 3) (hn : H.card = 8)
    (hu : ∀ x ∈ H, (H.filter (G.Adj x)).card ≤ 5)
    (he : 28 ≤ (Rel.interedges G.Adj H H).card) :
    ∃ B ⊆ H, G.IsIndepSet B ∧ (B.card = 3 ∨ B.card = 4) ∧
      14 ≤ (Rel.interedges G.Adj B H).card := by
  classical
  let _ := G.symm
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image H (fun x => (H.filter (G.Adj x)).card)
    (Finset.card_pos.mp (by omega))
  let N := H.filter (G.Adj v)
  have hN : N ⊆ H := Finset.filter_subset ..
  have hI : G.IsIndepSet N :=
    (G.isIndepSet_neighborSet_of_triangleFree ht v).mono (fun _ h => (Finset.mem_filter.mp h).2)
  have hhi : N.card ≤ 5 := hu _ hv
  have hh : 28 ≤ H.card * N.card := he.trans (count_le hmax)
  rw [hn] at hh
  have hc : N.card = 4 ∨ N.card = 5 := by omega
  let B := H \ N
  have hB : B ⊆ H := Finset.sdiff_subset
  have cb : B.card + N.card = H.card := Finset.card_sdiff_add_card_eq_card hN
  have ib : G.IsIndepSet B := by
    intro x hx y hy hne hxy
    let P : Finset V := {x, y}
    have sub : P ⊆ B := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    have dis : Disjoint N P := Finset.disjoint_left.mpr fun a ha hp =>
      (Finset.mem_sdiff.mp (sub hp)).2 ha
    have hb := add_edge ht hI hxy dis
    have hU : N ∪ P ⊆ H := Finset.union_subset hN (sub.trans hB)
    have hu' : (N ∪ P).card = N.card + 2 := by
      rw [Finset.card_union_of_disjoint dis, show P.card = 2 from Finset.card_pair hne]
    have hcost := deletion_count (G := G) (m := N.card) hU (fun a ha =>
      hmax _ (Finset.mem_sdiff.mp ha).1)
    rw [Finset.card_sdiff_of_subset hU, hn, hu'] at hcost
    change (Rel.interedges G.Adj (N ∪ P) (N ∪ P)).card ≤ 2 * N.card + 2 at hb
    rcases hc with hc | hc <;> rw [hc] at hcost hb <;> omega
  refine ⟨B, hB, ib, by omega, ?_⟩
  have h1 := partition_count G H hN
  have h2 := partition_count G N hN
  rw [independent_count hI, add_zero, Rel.card_interedges_comm H N] at h2
  have h3 := partition_count G B hN
  rw [independent_count ib, zero_add, Rel.card_interedges_comm H B,
    Rel.card_interedges_comm N B] at h3
  change 14 ≤ (Rel.interedges G.Adj (H \ N) H).card
  unfold B at h3
  omega

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
