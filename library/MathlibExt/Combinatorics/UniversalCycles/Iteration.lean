/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.TerminalReserve
public import MathlibExt.Combinatorics.UniversalCycles.Reduction

/-!
# Iteration of a one-level cover-down and final absorption

The one-level result is an explicit hypothesis in this module. The iteration does not
assume an exact decomposition, a transformer, a terminal absorber, or divisibility of the
packing leftover considered separately from the reserve.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Divisibility after a cycle packing.** Suppose a finite family $G$ has size divisible by
$2k$ and every vertex degree divisible by $k$, with $k\ge2$. If a subfamily $P\subseteq G$
is partitioned into tight cycles of length $2k$, then $G\setminus P$ satisfies the same two
divisibility conditions.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: divisibility of the
remainder)][glockJoosKuhnOsthus2020]. -/
public theorem divisibility_after_cycle_packing {n k : ℕ} (hk : 2 ≤ k)
    (G P : Finset (Finset (Fin n))) (hp : P ⊆ G)
    (h : HasCyclePartition k P) (he : 2 * k ∣ G.card) (hv : ∀ x, k ∣ (G.filter (x ∈ ·)).card) :
    2 * k ∣ (G \ P).card ∧ ∀ x, k ∣ ((G \ P).filter (x ∈ ·)).card := by
  obtain ⟨a, b⟩ := cycle_partition_degree_conditions hk h
  refine ⟨by rw [Finset.card_sdiff_of_subset hp]; exact Nat.dvd_sub he a, fun x ↦ ?_⟩
  have eq : (G \ P).filter (x ∈ ·) = G.filter (x ∈ ·) \ P.filter (x ∈ ·) := by ext; grind
  rw [eq, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hp)]
  exact Nat.dvd_sub (hv x) (b x)

end MathlibExt.Combinatorics.UniversalCycles
