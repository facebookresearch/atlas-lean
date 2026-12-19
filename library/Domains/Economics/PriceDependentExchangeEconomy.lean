/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.BudgetSet
public import Domains.Economics.ExchangeEquilibriumExistence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Exchange economy with price-dependent preferences

Finitely many agents share `l` goods; each has a consumption set, an endowment and a
preference correspondence that may depend on the whole allocation and on prices.
`freeDisposalWalrasianEquilibrium` is the free disposal Walrasian equilibrium of He and
Yannelis.

## References

* W. He and N. C. Yannelis, "Existence of Walrasian equilibria with discontinuous, non-ordered,
  interdependent and price-dependent preferences", Economic Theory 61(3):497–513, 2016,
  Section 4.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace WantedExt.Economics.PriceDependentExchangeEconomyWanted

-- An exchange economy: finitely many agents `I` and `l` goods, with the agents' consumption sets,
-- endowments and preference correspondences. It has no docstring, and so no page of its own: the
-- docstring of `freeDisposalWalrasianEquilibrium` states it.
@[nolint docBlame]
structure ExchangeEconomy (I : Type*) [Fintype I] (l : ℕ) where
  consumptionSet : I → Set (Fin l → ℝ)
  endowment : I → Fin l → ℝ
  preference : I → (I → Fin l → ℝ) → (Fin l → ℝ) → Set (Fin l → ℝ)
  consumption_nonneg : ∀ i, consumptionSet i ⊆ {x : Fin l → ℝ | ∀ k, 0 ≤ x k}
  endowment_mem : ∀ i, endowment i ∈ consumptionSet i
  endowment_ne_zero : ∑ i, endowment i ≠ 0
  preference_mem : ∀ i x p, preference i x p ⊆ consumptionSet i

-- The data fields of `ExchangeEconomy` have no docstrings either, for the same reason.
attribute [nolint docBlame] ExchangeEconomy.consumptionSet ExchangeEconomy.endowment
  ExchangeEconomy.preference

-- Agent `i`'s budget set at the prices `p`: the bundles of its consumption set whose cost at `p`
-- is at most that of its endowment. The docstring of `freeDisposalWalrasianEquilibrium` states it.
@[nolint docBlame]
def budget {I : Type*} [Fintype I] {l : ℕ} (E : ExchangeEconomy I l) (i : I)
    (p : Fin l → ℝ) : Set (Fin l → ℝ) :=
  MathlibExt.Economics.Consumer.budgetSet (E.consumptionSet i) p
    (p ⬝ᵥ E.endowment i)

-- The bundles of agent `i`'s budget set at the prices `p` that it strictly prefers at the
-- allocation `x` and the prices `p`. The docstring of `freeDisposalWalrasianEquilibrium` states it.
@[nolint docBlame]
def psi {I : Type*} [Fintype I] {l : ℕ} (E : ExchangeEconomy I l) (i : I)
    (p : Fin l → ℝ) (x : I → Fin l → ℝ) : Set (Fin l → ℝ) :=
  budget E i p ∩ E.preference i x p

/-- **Exchange economy with price-dependent preferences; free disposal Walrasian
equilibrium.** Finitely many agents `i : I` share `l` goods. Agent `i` has a
consumption set `E.consumptionSet i ⊆ {x : Fin l → ℝ | ∀ k, 0 ≤ x k}`, an
endowment `E.endowment i ∈ E.consumptionSet i`, and a preference correspondence
`E.preference i` assigning to each allocation `x` and price `p` the set
`E.preference i x p ⊆ E.consumptionSet i` of consumptions strictly preferred at
`(x, p)`; aggregate endowment is nonzero (`∑ i, E.endowment i ≠ 0`). The
correspondence is stated as a total function, applied only at allocations in
`X = ∏ i, E.consumptionSet i` and prices in `Δ`. The budget set is
`budget E i p = budgetSet (E.consumptionSet i) p (p ⬝ᵥ E.endowment i)` and
`psi E i p x = budget E i p ∩ E.preference i x p`.

`(p, x)` is a free disposal Walrasian equilibrium when `p ∈ Δ` (the price
simplex), `x i ∈ E.consumptionSet i` and `x i ∈ budget E i p` for every `i`,
`psi E i p x = ∅` for every `i`, and `∑ i, x i ≤ ∑ i, E.endowment i`.

Source: W. He and N. C. Yannelis, "Existence of Walrasian equilibria with
discontinuous, non-ordered, interdependent and price-dependent preferences",
Economic Theory 61(3):497–513, 2016, https://doi.org/10.1007/s00199-015-0875-x,
Section 4, the exchange economy, the budget sets, footnote 11 and the definition
of a free disposal Walrasian equilibrium (pp. 504–505). -/
def freeDisposalWalrasianEquilibrium (I : Type*) [Fintype I] (l : ℕ)
    (E : ExchangeEconomy I l) :
    { Eq : (Fin l → ℝ) → (I → Fin l → ℝ) → Prop //
      ∀ p x, Eq p x ↔
        p ∈ MathlibExt.Economics.ExchangeEquilibriumExistence.priceSimplex (Fin l) ∧
        (∀ i, x i ∈ E.consumptionSet i) ∧
        (∀ i, x i ∈ budget E i p) ∧
        (∀ i, psi E i p x = ∅) ∧
        ∑ i, x i ≤ ∑ i, E.endowment i } :=
  ⟨fun p x =>
      p ∈ MathlibExt.Economics.ExchangeEquilibriumExistence.priceSimplex (Fin l) ∧
      (∀ i, x i ∈ E.consumptionSet i) ∧
      (∀ i, x i ∈ budget E i p) ∧
      (∀ i, psi E i p x = ∅) ∧
      ∑ i, x i ≤ ∑ i, E.endowment i,
    fun _ _ => Iff.rfl⟩

end WantedExt.Economics.PriceDependentExchangeEconomyWanted
