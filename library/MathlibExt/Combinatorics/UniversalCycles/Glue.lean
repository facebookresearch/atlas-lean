/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PlacedSwitch

/-!
# Gluing exclusive transformers without duplicating edges

Disjointness is needed separately on each side. A signed telescoping identity on its own
does not provide it. Fresh local gadgets avoid the supports of all boundaries in advance.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Gluing a finite schedule of exclusive transformers.** Let the two sides of each
switch be edge families $R_i,B_i$, pairwise disjoint within each side over the finite
index set $I$. Suppose their unions are $M\cup A$ and $M\cup B$. Given a forbidden
vertex set $O$, each edge of $M$ uses a vertex outside $O$. Suppose that, for each switch
and each finite set of vertices to avoid, one can choose an auxiliary family with a vertex
outside the avoided set in every edge such that adjoining either side gives an exact
partition into tight cycles of length $2k$. Then there is one such auxiliary family for
$A,B$ with a vertex outside $O$ in every edge.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: composition of transformers; explicit edge-family formulation)][glockKuhnLoOsthus2023]. -/
public theorem glue_exclusive_transformers {V I : Type*} [DecidableEq V] {k : ℕ} (index : Finset I)
    (red blue : I → Finset (Finset V)) (A B M : Finset (Finset V)) (O : Finset V)
    (hr : (↑index : Set I).PairwiseDisjoint red) (hb : (↑index : Set I).PairwiseDisjoint blue)
    (har : index.biUnion red = M ∪ A) (hab : index.biUnion blue = M ∪ B)
    (hM : ∀ e ∈ M, ∃ v ∈ e, v ∉ O) (ht : ∀ i ∈ index, ∀ W : Finset V,
      ∃ T : Finset (Finset V), (∀ e ∈ T, ∃ v ∈ e, v ∉ W) ∧
        HasCyclePartition k (T ∪ red i) ∧ HasCyclePartition k (T ∪ blue i)) :
    ∃ T : Finset (Finset V), (∀ e ∈ T, ∃ v ∈ e, v ∉ O) ∧
      HasCyclePartition k (T ∪ A) ∧ HasCyclePartition k (T ∪ B) := by
  classical
  let all := index.biUnion red ∪ index.biUnion blue
  let guard := O ∪ all.biUnion id
  have run (J : Finset I) (hJ : J ⊆ index) : ∃ T : Finset (Finset V),
      (∀ e ∈ T, ∃ v ∈ e, v ∉ guard) ∧ HasCyclePartition k (T ∪ J.biUnion red) ∧
        HasCyclePartition k (T ∪ J.biUnion blue) := by
    induction J using Finset.induction_on with
    | empty =>
      have empty : HasCyclePartition k (∅ : Finset (Finset V)) := ⟨∅, by simp, by simp⟩
      exact ⟨∅, by simp, by simpa using empty, by simpa using empty⟩
    | insert i J hi ih =>
      have hi' := hJ (Finset.mem_insert_self _ _)
      have hj' : J ⊆ index := fun j hj ↦ hJ (Finset.mem_insert_of_mem hj)
      obtain ⟨T, fresh, h₁, h₂⟩ := ih hj'
      let W := guard ∪ T.biUnion id
      obtain ⟨S, newV, s₁, s₂⟩ := ht i hi' W
      have dis (C : I → Finset (Finset V)) (hd : (↑index : Set I).PairwiseDisjoint C)
          (hall : index.biUnion C ⊆ all) : Disjoint (S ∪ C i) (T ∪ J.biUnion C) := by
        apply Finset.disjoint_left.mpr
        intro e hmem hmem'
        have inside (he : e ∈ all) : e ⊆ guard := fun v hv ↦ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, he, hv⟩)
        rcases Finset.mem_union.mp hmem with he | he
        · obtain ⟨v, hv, hn⟩ := newV e he
          apply hn
          rcases Finset.mem_union.mp hmem' with ht | hC
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ht, hv⟩)
          · obtain ⟨j, hj, hjc⟩ := Finset.mem_biUnion.mp hC
            exact Finset.mem_union_left _
              (inside (hall (Finset.mem_biUnion.mpr ⟨j, hj' hj, hjc⟩)) hv)
        · rcases Finset.mem_union.mp hmem' with ht | hC
          · obtain ⟨v, hv, hn⟩ := fresh e ht
            exact hn (inside (hall (Finset.mem_biUnion.mpr ⟨i, hi', he⟩)) hv)
          · obtain ⟨j, hj, hjc⟩ := Finset.mem_biUnion.mp hC
            exact Finset.disjoint_left.mp (hd hi' (hj' hj) (fun he ↦ hi (he ▸ hj))) he hjc
      refine ⟨S ∪ T, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with h | h
        · obtain ⟨v, hv, hn⟩ := newV e h
          exact ⟨v, hv, fun h ↦ hn (Finset.mem_union_left _ h)⟩
        · exact fresh e h
      · simpa only [Finset.biUnion_insert, Finset.union_assoc, Finset.union_left_comm,
          Finset.union_comm] using cycle_partition_pair s₁ h₁
            (dis red hr Finset.subset_union_left)
      · simpa only [Finset.biUnion_insert, Finset.union_assoc, Finset.union_left_comm,
          Finset.union_comm] using cycle_partition_pair s₂ h₂
            (dis blue hb Finset.subset_union_right)
  obtain ⟨T, fresh, ha, hb⟩ := run index Finset.Subset.rfl
  refine ⟨T ∪ M, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨v, hv, hnot⟩ := fresh e h
      exact ⟨v, hv, fun h ↦ hnot (Finset.mem_union_left _ h)⟩
    · exact hM e h
  · rwa [Finset.union_assoc, ← har]
  · rwa [Finset.union_assoc, ← hab]

end MathlibExt.Combinatorics.UniversalCycles
