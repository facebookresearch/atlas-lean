/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.BaseCases
public import MathlibExt.Combinatorics.UniversalCycles.Partition
public import MathlibExt.Combinatorics.UniversalCycles.Sparse

/-!
# Reduction to exact decompositions after bounded-codegree deletion

Only an actual partition into copies is used. Rooted copy counts, an approximate packing,
and an integer combination of copies do not have this type.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Reduction to bounded-deletion decompositions.** Assume that for each $k\ge3$ and
constant $C$, on every sufficiently large alphabet a family obtained by deleting $k$-sets
of maximum $(k-1)$-degree at most $C$ from the complete $k$-graph can be partitioned into
injective tight cycles of length $2k$ whenever its edge count is divisible by $2k$ and every
vertex degree is divisible by $k$. Then, for every $k$, all sufficiently large $n$ with
$k\mid\binom{n-1}{k-1}$ have a universal cycle of $k$-subsets. Subtraction in the binomial
coefficient is truncated at $0$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: reduction to a tight-cycle
decomposition)][glockJoosKuhnOsthus2020]. -/
public theorem universal_cycles_of_bounded_deletion_decompositions
    (partition : ∀ k : ℕ, 3 ≤ k → ∀ C : ℕ, ∃ M : ℕ, ∀ n ≥ M,
      ∀ B : Finset (Finset (Fin n)), B ⊆ Finset.univ.powersetCard k →
      (∀ s : Finset (Fin n), s.card = k - 1 → (B.filter (s ⊆ ·)).card ≤ C) →
      let R := Finset.univ.powersetCard k \ B
      2 * k ∣ R.card → (∀ v, k ∣ (R.filter (v ∈ ·)).card) →
      ∃ F : Finset (Fin (2 * k) ↪ Fin n),
        let copy := fun e : Fin (2 * k) ↪ Fin n ↦ (tightDoubleCycle k).image (Finset.image e)
        (↑F : Set (Fin (2 * k) ↪ Fin n)).PairwiseDisjoint copy ∧ F.biUnion copy = R) :
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k ∣ (n - 1).choose (k - 1) →
      ∃ c : Fin (n.choose k) → Fin n, ∀ hp : 0 < n.choose k,
        let W := fun i : Fin (n.choose k) ↦ Finset.univ.image fun j : Fin k ↦
          c ⟨(i.val + j.val) % n.choose k, Nat.mod_lt _ hp⟩
        (∀ i, (W i).card = k) ∧ ∀ S : Finset (Fin n), S.card = k → ∃! i, W i = S := by
  intro k
  by_cases hk : k ≤ 2
  · exact ⟨1, fun n hn hd ↦ exists_cycle_of_le_two n k hk hn hd⟩
  have h₃ : 3 ≤ k := by omega
  obtain ⟨C, N, walk⟩ := exists_sparse_spanning_walk k h₃
  obtain ⟨M, pack⟩ := partition k h₃ C
  refine ⟨max N M, ?_⟩
  intro n hn hd
  obtain ⟨p, hp, w, hpk, _, hs, hi, hu, hco, hsize, hv, _⟩ := walk n ((le_max_left _ _).trans hn)
  let E (i : Fin p) := Finset.univ.image fun j : Fin k ↦ w ⟨(i.val + j.val) % p, Nat.mod_lt _ hp⟩
  let B := Finset.univ.image E
  have hB : B ⊆ Finset.univ.powersetCard k := by
    intro s h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    dsimp only [E]
    rw [Finset.card_image_of_injective _ (hi i)]
    simp
  obtain ⟨F, hdis, hcov⟩ := pack n ((le_max_right _ _).trans hn) B hB hco hsize (hv hd)
  exact exists_cycle_of_residual_partition (by omega) hpk w F hs hi hu hdis hcov

end MathlibExt.Combinatorics.UniversalCycles
