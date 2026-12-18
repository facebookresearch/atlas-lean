/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.GreedySetPacking

/-!
# Greedy set packing is optimal on singleton bundles

When every bid asks for exactly one good, the greedy allocation `greedyPacking` of
`CSLibExt.Algorithms.Lean.Approximation.GreedySetPacking` is an optimal packing, for nonnegative
values in any linearly ordered field (`sum_le_sum_greedyPacking_of_card_eq_one`,
`isGreatest_sum_greedyPacking_of_card_eq_one`). Several bids may ask for the same good, and goods
that no bid asks for play no role; the set of goods need not be finite.

The proof specializes the charging groups of the `√m` argument instead of the `√m` bound. A bid
`j` of a packing `T` is charged to an accepted bid `w` whose bundle meets its own and whose
ranking key is at least its own (`exists_charge_greedyPacking`). For singleton bundles the two
bundles are equal, and the keys give `v j ^ 2 ≤ v w ^ 2`, so `v j ≤ v w`. The bids of `T` charged
to `w` all ask for the good of `w`, and `T` is a packing, so there is at most one of them. Hence
the bids charged to `w` are worth at most `v w`, and summing over the accepted bids gives the
bound. No optimal packing is assumed.

The nonnegativity of the values is needed: a single bid of negative value is accepted, while
the empty packing is worth more.

## References

* L. Blumrosen and N. Nisan, *Combinatorial Auctions*, Chapter 11 of N. Nisan, T. Roughgarden,
  É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press,
  2007, pp. 273–275: the greedy allocation of Figure 11.1 and the charging argument of
  Lemma 11.10, here for bundles of size one.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.GreedySetPacking

open Finset

variable {α K : Type*} {n : ℕ} [DecidableEq α] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Greedy set packing is optimal on singleton bundles.** If every bundle has exactly one good
and every value is nonnegative, every packing is worth at most the greedy allocation. -/
theorem sum_le_sum_greedyPacking_of_card_eq_one (S : Fin n → Finset α) (v : Fin n → K)
    (hS : ∀ i, (S i).card = 1) (hv : ∀ i, 0 ≤ v i) {T : Finset (Fin n)} (hT : IsPacking S T) :
    ∑ j ∈ T, v j ≤ ∑ w ∈ greedyPacking S v, v w := by
  have hne : ∀ i, (S i).Nonempty := fun i => card_pos.1 (by rw [hS i]; exact one_pos)
  choose ch hchW hchI hchK using exists_charge_greedyPacking S v hne
  -- A charged bid asks for the same good as its winner, and is worth at most the winner.
  have hsame : ∀ j, S j = S (ch j) := fun j => by
    obtain ⟨a, ha⟩ := card_eq_one.1 (hS j)
    obtain ⟨b, hb⟩ := card_eq_one.1 (hS (ch j))
    have h := hchI j
    rw [ha, hb, disjoint_singleton] at h
    rw [ha, hb, not_not.1 h]
  have hle : ∀ j, v j ≤ v (ch j) := fun j => by
    have h := hchK j
    rw [hS, hS, Nat.cast_one, mul_one, mul_one] at h
    exact (pow_le_pow_iff_left₀ (hv j) (hv (ch j)) two_ne_zero).1 h
  rw [← sum_fiberwise_of_maps_to (fun j _ => hchW j) v]
  refine sum_le_sum fun w _ => ?_
  rcases ({j ∈ T | ch j = w} : Finset (Fin n)).eq_empty_or_nonempty with h | ⟨j, hj⟩
  · rw [h]
    exact hv w
  · -- The group of `w` is `{j}`: two bids of `T` with the same good are equal.
    have hgroup : {j ∈ T | ch j = w} = {j} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hj, fun k hk => ?_⟩
      by_contra hkj
      have hjT := mem_filter.1 hj
      have hkT := mem_filter.1 hk
      have hdis : Disjoint (S k) (S j) := hT (mem_coe.2 hkT.1) (mem_coe.2 hjT.1) hkj
      rw [hsame k, hsame j, hkT.2, hjT.2, disjoint_self_iff_empty] at hdis
      exact (hne w).ne_empty hdis
    rw [hgroup, sum_singleton, ← (mem_filter.1 hj).2]
    exact hle j

/-- If every bundle contains exactly one good and every bid value is nonnegative, the greedy
packing attains the greatest total value among all feasible packings. -/
theorem isGreatest_sum_greedyPacking_of_card_eq_one (S : Fin n → Finset α) (v : Fin n → K)
    (hS : ∀ i, (S i).card = 1) (hv : ∀ i, 0 ≤ v i) :
    IsGreatest ((fun T => ∑ j ∈ T, v j) '' {T | IsPacking S T})
      (∑ w ∈ greedyPacking S v, v w) :=
  ⟨⟨greedyPacking S v, isPacking_greedyPacking S v, rfl⟩, by
    rintro _ ⟨T, hT, rfl⟩
    exact sum_le_sum_greedyPacking_of_card_eq_one S v hS hv hT⟩

/-- If bid `i` asks for the single good `g i` and every bid value is nonnegative, every feasible
packing has total value at most that of the greedy packing. -/
theorem sum_le_sum_greedyPacking_singleton (g : Fin n → α) (v : Fin n → K) (hv : ∀ i, 0 ≤ v i)
    {T : Finset (Fin n)} (hT : IsPacking (fun i => {g i}) T) :
    ∑ j ∈ T, v j ≤ ∑ w ∈ greedyPacking (fun i => {g i}) v, v w :=
  sum_le_sum_greedyPacking_of_card_eq_one _ v (fun _ => card_singleton _) hv hT

end Cslib.Algorithms.Lean.Approximation.GreedySetPacking
