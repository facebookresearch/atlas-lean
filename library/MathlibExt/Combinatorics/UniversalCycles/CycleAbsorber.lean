/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.SwitchSchedule
public import MathlibExt.Combinatorics.UniversalCycles.Balance

/-!
# Exact finite tight-cycle absorbers for arbitrary divisible leftovers
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Uniformity of a cycle-partitioned family.** Every member of an edge family partitioned
into tight $k$-cycles of length $2k$, with $k\ge2$, has size $k$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight
cycles)][glockJoosKuhnOsthus2020]. -/
public theorem cycle_partition_uniform {V : Type*} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    {H : Finset (Finset V)} (h : HasCyclePartition k H) : ∀ e ∈ H, e.card = k := by
  obtain ⟨C, _, rfl⟩ := h
  intro e he
  obtain ⟨f, _, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
  exact (Finset.card_image_of_injective _ f.injective).trans
    ((tight_double_cycle_parameters k hk).2.1 _ hs)

/-- **Exclusive absorber for any divisible family.** On an infinite alphabet let $H$ be
a finite family of $k$-sets, $k\ge2$, with $2k\mid |H|$ and all vertex degrees divisible
by $k$. For any finite set $O$ of forbidden vertices there is a finite edge family $A$
disjoint from $H$ such that each edge of $A$ uses a vertex outside $O$ and both $A$ and
$A\cup H$ partition into tight cycles of length $2k$. These are partitions by injective
copies, not representations with multiplicity or with signed coefficients.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: absorbers and transformers; explicit tight-cycle construction)][glockKuhnLoOsthus2023]. -/
public theorem divisible_cycle_absorber {V : Type*} [Infinite V] [DecidableEq V] {k : ℕ}
    (hk : 2 ≤ k) (H : Finset (Finset V)) (hu : ∀ e ∈ H, e.card = k) (hc : 2 * k ∣ H.card)
    (hd : ∀ x, k ∣ (H.filter (x ∈ ·)).card) (O : Finset V) :
    ∃ A : Finset (Finset V), Disjoint A H ∧ (∀ e ∈ A, ∃ v ∈ e, v ∉ O) ∧
      HasCyclePartition k A ∧ HasCyclePartition k (A ∪ H) := by
  classical
  obtain ⟨D, D', p, p', hd₁, hd₂, outside, equal⟩ := balanced_cycle_sides hk H hu hc hd O
  let all := H ∪ D ∪ D'
  let W := O ∪ all.biUnion id
  have hrs (e : Finset V) (he : e ∈ H ∪ D) : e.card = k :=
    (Finset.mem_union.mp he).elim (hu e) (cycle_partition_uniform hk p e)
  obtain ⟨T, fresh, h₁, h₂⟩ := equal_degree_transformer hk (H ∪ D) D' hrs
    (cycle_partition_uniform hk p') hd₂ equal W
  have sep : Disjoint T all := Finset.disjoint_left.mpr fun e ht he ↦ by
    obtain ⟨v, hv, hn⟩ := fresh e ht
    exact hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hv⟩))
  obtain ⟨ht₁, htD'⟩ := Finset.disjoint_union_right.mp sep
  obtain ⟨htH, htD⟩ := Finset.disjoint_union_right.mp ht₁
  obtain ⟨hHD', hDD'⟩ := Finset.disjoint_union_left.mp hd₂
  refine ⟨T ∪ (D ∪ D'), Finset.disjoint_union_left.mpr ⟨htH,
    Finset.disjoint_union_left.mpr ⟨hd₁.symm, hHD'.symm⟩⟩, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨v, hv, hn⟩ := fresh e he
      exact ⟨v, hv, fun h ↦ hn (Finset.mem_union_left _ h)⟩
    · exact outside e he
  · have h := cycle_partition_pair h₂ p (Finset.disjoint_union_left.mpr ⟨htD, hDD'.symm⟩)
    simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using h
  · have h := cycle_partition_pair h₁ p' (Finset.disjoint_union_left.mpr ⟨htD', hd₂⟩)
    simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using h

end MathlibExt.Combinatorics.UniversalCycles
