/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionDemand
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionMatching
import Mathlib.Tactic.Linarith

/-!
# Unit-demand valuations have gross substitutes

`isGrossSubstitutes_unitDemand`: over a finite set of goods, the unit-demand valuation
`unitDemand w`, which values a bundle at its best item weight or at the outside option `0`,
satisfies gross substitutes for all real weights `w`.

At nonnegative prices `p`, let `S` be demanded, and let `U` be the items of `S` whose price does
not change when prices rise from `p` to `q`.

* If `U` is worth as much as `S` (in particular if `S` is worth only the outside option `0`),
  then `U` itself is demanded at `q`: it costs no more than `S` did, and no bundle became more
  attractive.
* Otherwise the value of `S` comes from an item `k` outside `U` with positive weight. Comparing
  `S` with `{k}` shows that every other item of `S`, so every item of `U`, has price zero. Any
  bundle demanded at `q` stays demanded when the free items of `U` are added to it, because the
  valuation is monotone.

Finiteness of the goods is needed for demand at the new prices to be nonempty.

## References

* Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of *Algorithmic Game
  Theory*, Cambridge University Press, 2007: Definitions 11.17 and 11.28, and §11.7.1, p. 291.
* Benny Lehmann, Daniel Lehmann and Noam Nisan, "Combinatorial auctions with decreasing
  marginal utilities", arXiv:cs/0202015v2, 2002: Theorem 6, part 1, citing Gul and Stacchetti.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

variable {M : Type*}

/-- If a subbundle `U` of a bundle `S` demanded at nonnegative prices `p` is worth at least as
much as `S` and its prices do not change, then `U` is demanded at any higher prices `q`. -/
private theorem mem_demand_of_subset_of_le {v : Finset M → ℝ} {p q : M → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hpq : p ≤ q) {S U : Finset M} (hS : S ∈ demand v p) (hUS : U ⊆ S)
    (hU : ∀ j ∈ U, p j = q j) (hle : v S ≤ v U) : U ∈ demand v q := by
  intro T
  have h1 : ∑ j ∈ U, q j = ∑ j ∈ U, p j := (sum_congr rfl hU).symm
  have h2 : ∑ j ∈ U, p j ≤ ∑ j ∈ S, p j := sum_le_sum_of_subset_of_nonneg hUS fun j _ _ => hp j
  have h3 : ∑ j ∈ T, p j ≤ ∑ j ∈ T, q j := sum_le_sum fun j _ => hpq j
  have := hS T
  linarith

/-- **Unit-demand valuations have gross substitutes.** For finitely many goods and arbitrary
real weights `w`, the unit-demand valuation `unitDemand w` satisfies gross substitutes: if a
bundle `S` is demanded at nonnegative prices `p`, then after any price increase to `q` some
bundle demanded at `q` contains every item of `S` whose price did not change.
Source: Blumrosen and Nisan (2007), §11.7.1, p. 291; Lehmann, Lehmann and Nisan,
arXiv:cs/0202015v2, Theorem 6, part 1. -/
theorem isGrossSubstitutes_unitDemand [Finite M] (w : M → ℝ) :
    IsGrossSubstitutes (unitDemand w) := by
  classical
  have := Fintype.ofFinite M
  intro p q hp hpq S hS
  set U := S.filter fun j => p j = q j with hU_def
  have hUS : U ⊆ S := filter_subset _ _
  have hUmem : ∀ j ∈ S, p j = q j → j ∈ U := fun j hj h => mem_filter.2 ⟨hj, h⟩
  by_cases hle : unitDemand w S ≤ unitDemand w U
  · exact ⟨U, mem_demand_of_subset_of_le hp hpq hS hUS (fun j hj => (mem_filter.1 hj).2) hle,
      hUmem⟩
  · rw [not_le] at hle
    have hpos : 0 < unitDemand w S := (unitDemand_nonneg w U).trans_lt hle
    -- The value of `S` comes from an item `k` of positive weight, which is not in `U`.
    obtain ⟨k, hkS, hk⟩ : ∃ k ∈ S, unitDemand w S ≤ w k := by
      rcases le_unitDemand_iff.1 (le_refl (unitDemand w S)) with h | h
      · exact absurd h (not_le.2 hpos)
      · exact h
    have hkU : k ∉ U := fun h => (not_le.2 hle) (hk.trans (le_unitDemand_of_mem w h))
    -- Every other item of `S` is free at `p`.
    have hfree : ∀ j ∈ S.erase k, p j = 0 := by
      have h1 := hS {k}
      have h2 : w k ≤ unitDemand w {k} := le_unitDemand_of_mem w (mem_singleton_self k)
      have h3 := add_sum_erase S p hkS
      rw [sum_singleton] at h1
      have h4 : ∑ j ∈ S.erase k, p j ≤ 0 := by linarith
      exact (sum_eq_zero_iff_of_nonneg fun j _ => hp j).1
        (le_antisymm h4 (sum_nonneg fun j _ => hp j))
    have hUfree : ∀ j ∈ U, q j = 0 := by
      intro j hj
      have hjk : j ≠ k := fun h => hkU (h ▸ hj)
      rw [← (mem_filter.1 hj).2]
      exact hfree j (mem_erase.2 ⟨hjk, hUS hj⟩)
    -- Adding the free items of `U` to a bundle demanded at `q` keeps it demanded.
    obtain ⟨T₀, hT₀⟩ := demand_nonempty (unitDemand w) q
    refine ⟨T₀ ∪ U, fun T => ?_, fun j hj hpj => mem_union_right _ (hUmem j hj hpj)⟩
    have hv : unitDemand w T₀ ≤ unitDemand w (T₀ ∪ U) := unitDemand_mono w subset_union_left
    have hq : ∑ j ∈ T₀ ∪ U, q j ≤ ∑ j ∈ T₀, q j := by
      have h1 := sum_union_inter (s₁ := T₀) (s₂ := U) (f := q)
      have h2 : ∑ j ∈ U, q j = 0 := sum_eq_zero hUfree
      have h3 : 0 ≤ ∑ j ∈ T₀ ∩ U, q j := sum_nonneg fun j _ => (hp j).trans (hpq j)
      linarith
    have := hT₀ T
    linarith

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
