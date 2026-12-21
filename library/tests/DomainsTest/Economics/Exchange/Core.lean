/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Exchange.Core
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the core of an exchange economy

In `economy`, two traders each own one unit of a single good and value a bundle by its quantity.
These utilities are locally nonsatiated, and at the price $1$ the endowments form a competitive
equilibrium with free disposal, so by `isInCore_of_isCompetitiveEquilibrium` they lie in the core,
and they are then Pareto efficient. Giving both units to the first trader is feasible but not in the
core: the second trader alone blocks it by keeping their endowment, and, by
`utility_endowment_le_of_isInCore`, a core allocation would leave that trader at least their
endowment's utility $1$, while this one leaves them $0$.
-/

namespace DomainsTest.Economics.Exchange.Core

open MathlibExt.Economics Domains.Economics.Exchange.Core

/-- Two traders and one good: each trader owns one unit and values a bundle by its quantity. -/
noncomputable def economy : ExchangeEconomy (Fin 2) Unit where
  endowment _ := fun _ => 1
  utility _ z := z ()

/-- Valuing a bundle by its quantity is locally nonsatiated on the nonnegative orthant. -/
theorem locallyNonsatiated_economy (i : Fin 2) :
    Consumer.LocallyNonsatiated (economy.utility i) {z | 0 ≤ z} := by
  intro x hx ε hε
  refine ⟨fun _ => x () + ε / 2, fun _ => ?_, ?_, ?_⟩
  · have := hx (); linarith
  · rw [dist_pi_lt_iff hε]
    intro u
    rw [Real.dist_eq]
    rw [abs_lt]
    constructor <;> linarith
  · change x () < x () + ε / 2
    linarith

/-- At the price $1$, the endowments form a competitive equilibrium with free disposal. -/
theorem isCompetitiveEquilibrium_endowment :
    economy.IsCompetitiveEquilibrium (fun _ => 1) economy.endowment := by
  refine ⟨fun i _ => by simp [economy], fun _ => by norm_num, fun i => ⟨⟨?_, ?_⟩, ?_⟩, fun l => ?_⟩
  · intro _
    simp [economy]
  · exact le_rfl
  · rintro y ⟨-, hy⟩
    simpa [economy, dotProduct] using hy
  · simp [ExchangeEconomy.allocationExcess]

/-- The endowments lie in the core and are Pareto efficient. -/
example : IsInCore economy economy.endowment ∧ economy.IsParetoEfficient economy.endowment := by
  have h := isInCore_of_isCompetitiveEquilibrium economy locallyNonsatiated_economy
    isCompetitiveEquilibrium_endowment
  exact ⟨h, isParetoEfficient_of_isInCore economy h⟩

/-- Giving both units to the first trader is feasible, but the second trader blocks it alone, so
it is not in the core. -/
example : economy.IsFeasible (fun i _ => if i = 0 then 2 else 0) ∧
    ¬ IsInCore economy (fun i _ => if i = 0 then 2 else 0) := by
  have hfeas : economy.IsFeasible (fun i _ => if i = 0 then 2 else 0) := by
    refine ⟨fun i _ => by fin_cases i <;> norm_num, fun _ => ?_⟩
    simp [economy]
  refine ⟨hfeas, fun h => h.2 {1} ⟨economy.endowment, fun _ _ _ => by simp [economy], le_rfl,
    fun k hk => ?_, 1, Finset.mem_singleton_self 1, ?_⟩⟩
  · rw [Finset.mem_singleton.mp hk]
    simp [economy]
  · simp [economy]

/-- A core allocation leaves every trader at least as well off as their endowment, so giving both
units to the first trader, which leaves the second trader with nothing, is not in the core. -/
example : ¬ IsInCore economy (fun i _ => if i = 0 then 2 else 0) := by
  intro h
  have h1 := utility_endowment_le_of_isInCore economy h 1 (fun _ => by simp [economy])
  simp [economy] at h1
  linarith

end DomainsTest.Economics.Exchange.Core
