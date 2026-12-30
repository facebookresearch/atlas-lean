/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.UniformExposure

/-!
# Disjoint packing and restriction to the next active host
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Legal round and restricted next host.** Suppose every initially available tile indexed by
$L$ lies in $H$, all indices outside $L$ have marking weight zero, and the chosen outcome has
positive product weight. The isolated marked tiles are available and pairwise disjoint. The
untouched part $S$ of $H$ is disjoint from their union. The surviving available indices belong to
$L$, their tiles are contained in $S\subseteq H$, and the untouched part of every test contained
in $H$ lies in $S$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble)][glockKuhnLoOsthus2023]. -/
public theorem exposure_restriction {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (P : I → Finset E)
    (H : Finset E) (L : Finset I) (p : I → ℚ) (b : I → Bool)
    (inH : ∀ i ∈ L, P i ⊆ H) (off : ∀ i ∉ L, p i = 0) (pos : 0 < proposalMass p b) :
    let K := isolatedTiles P b
    let S := untouchedPart P H b
    let D := survivingTiles P L b
    K ⊆ L ∧ (↑K : Set I).PairwiseDisjoint P ∧ Disjoint S (K.biUnion P) ∧
      D ⊆ L ∧ (∀ i ∈ D, P i ⊆ S) ∧ S ⊆ H ∧ ∀ T ⊆ H, untouchedPart P T b ⊆ S := by
  classical
  intro K S D
  have marked (i) (hi : i ∈ K) := (Finset.mem_filter.mp hi).2.1
  have live (e) (he : e ∈ S) : e ∈ H ∧ ∀ j, e ∈ P j → b j = false := by
    simpa only [S, untouchedPart, Finset.mem_filter] using he
  refine ⟨fun i hi ↦ ?_,?_,?_,Finset.filter_subset ..,?_,fun e he ↦ (live e he).1,?_⟩
  · by_contra out; apply pos.ne'; apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ite_eq_left (marked i hi),off i out]
  · intro i hi j hj ne; by_contra overlap
    have forbid := (Finset.mem_filter.mp hi).2.2 j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ne.symm,overlap⟩)
    rw [marked j hj] at forbid; contradiction
  · apply Finset.disjoint_left.mpr; intro e he hit; obtain ⟨i,hi,ei⟩ := Finset.mem_biUnion.mp hit
    have no := (live e he).2 i ei; rw [marked i hi] at no; contradiction
  · intro i hi e ei; obtain ⟨il,clean⟩ := Finset.mem_filter.mp hi
    simp only [S,untouchedPart,Finset.mem_filter]; refine ⟨inH i il ei,fun j ej ↦ ?_⟩
    exact clean j (Finset.mem_biUnion.mpr ⟨e,ei,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ej⟩⟩)
  · intro T sub e he; simp only [untouchedPart,Finset.mem_filter] at he
    simp only [S,untouchedPart,Finset.mem_filter]; exact ⟨sub he.1,he.2⟩

end MathlibExt.Combinatorics.UniversalCycles
