/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FirstWelfare

@[expose] public section

/-!
# Competitive equilibrium in a finite pure exchange market

We use the existing `ExchangeEconomy` and the consumer's Marshallian demand predicate.
Demand is a set of optimal bundles at each price vector, not a chosen demand function.
Local nonsatiation uses the existing `Consumer.LocallyNonsatiated` on the set `{x | 0 ≤ x}`.
The equilibrium predicate includes nonnegative endowments and prices, feasibility with free
disposal, and the condition that every good with positive price clears exactly.
Unlike `IsWalrasianEquilibrium`, it does not require a nonzero price vector. For nonnegative
endowments and a nonzero price vector the two predicates are equivalent.

## References

- K. J. Arrow and G. Debreu, *Existence of an Equilibrium for a Competitive Economy*,
  Econometrica **22** (1954), 265–290, §1.4.1, Condition 4, pp. 271–272, for free disposal
  and coordinatewise price–excess complementarity. Here there is no production, and
  prices need not be normalized or nonzero as in their Condition 3.
- B. Codenotti and K. Varadarajan, *Computation of Market Equilibria by Convex Programming*,
  in *Algorithmic Game Theory* (2007), §6.1.1, pp. 136–137, for demand and excess demand.
-/

namespace MathlibExt.Economics.ExchangeEconomy

variable {I L : Type*} (E : ExchangeEconomy I L)

/-- The Marshallian demand set in the nonnegative orthant, with wealth given by the
value of the trader's endowment at prices `p`. -/
def demandSet [Fintype L] (i : I) (p : L → ℝ) : Set (L → ℝ) :=
  {x | _root_.Economics.Consumer.IsMarshallianDemand (E.utility i) {z | 0 ≤ z}
    p (p ⬝ᵥ E.endowment i) x}

/-- Aggregate consumption of an allocation minus aggregate endowments. This is
signed, so a negative coordinate represents excess supply of that good. -/
def allocationExcess [Fintype I] (x : I → L → ℝ) : L → ℝ :=
  (∑ i, x i) - ∑ i, E.endowment i

/-- The excess demand for one good is the sum of the traders' individual excess demands. -/
theorem allocationExcess_apply [Fintype I] (x : I → L → ℝ) (l : L) :
    E.allocationExcess x l = ∑ i, (x i l - E.endowment i l) := by
  simp only [allocationExcess, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]

/-- Competitive equilibrium with free disposal. Endowments and prices are nonnegative;
each trader demands their bundle. No good is overallocated, and the price of a good times
its excess demand is zero. No price normalization or nonzero-price condition is imposed. -/
def IsCompetitiveEquilibrium [Fintype I] [Fintype L] (p : L → ℝ) (x : I → L → ℝ) : Prop :=
  (∀ i, 0 ≤ E.endowment i) ∧ 0 ≤ p ∧ (∀ i, x i ∈ E.demandSet i p) ∧
    ∀ l, E.allocationExcess x l ≤ 0 ∧ p l * E.allocationExcess x l = 0

/-- At a competitive equilibrium a positively priced good has no excess demand or supply. -/
theorem allocationExcess_eq_zero_of_price_pos [Fintype I] [Fintype L] {p : L → ℝ}
    {x : I → L → ℝ} (h : E.IsCompetitiveEquilibrium p x) {l : L} (hp : 0 < p l) :
    E.allocationExcess x l = 0 :=
  (mul_eq_zero.mp (h.2.2.2 l).2).resolve_left hp.ne'

/-- For nonnegative endowments and a nonzero price vector, `(p, x)` is a competitive
equilibrium with free disposal if and only if it is a Walrasian equilibrium. -/
theorem isCompetitiveEquilibrium_iff_isWalrasianEquilibrium [Fintype I] [Fintype L]
    {p : L → ℝ} {x : I → L → ℝ} (he : ∀ i, 0 ≤ E.endowment i) (hp : p ≠ 0) :
    E.IsCompetitiveEquilibrium p x ↔ E.IsWalrasianEquilibrium p x := by
  constructor
  · intro h
    refine ⟨h.2.1, hp, ⟨fun i ↦ (h.2.2.1 i).1.1, ?_⟩, ?_, h.2.2.1⟩
    · intro l
      exact sub_nonpos.mp (h.2.2.2 l).1
    · intro l hl
      exact sub_eq_zero.mp (E.allocationExcess_eq_zero_of_price_pos h hl)
  · intro h
    refine ⟨he, h.1, h.2.2.2.2, fun l ↦ ⟨sub_nonpos.mpr (h.2.2.1.2 l), ?_⟩⟩
    rcases (h.1 l).eq_or_lt with hz | hl
    · have hz' : p l = 0 := hz.symm
      rw [hz', zero_mul]
    · have hclear : E.allocationExcess x l = 0 := sub_eq_zero.mpr (h.2.2.2.1 l hl)
      rw [hclear, mul_zero]

end MathlibExt.Economics.ExchangeEconomy
