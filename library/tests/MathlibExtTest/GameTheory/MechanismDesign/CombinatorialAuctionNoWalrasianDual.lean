/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionSeparationsNoWalrasian
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionWelfareLP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A dual certificate for the market with no Walrasian equilibrium

Solution to the configuration LP exercise for the market `noWalrasianValue` (Blumrosen and
Nisan 2007, Example 11.14): a unit-demand bidder worth `2` and a bidder worth `3` for the pair
only. The utilities `(1/2, 0)` and prices `(3/2, 3/2)` are dual feasible with objective `7/2`
(`noWalrasianDual_mem_dualFeasible`, `noWalrasianDual_objective`). By weak duality every
feasible fractional allocation has objective at most `7/2`
(`primalObjective_le_seven_halves`), so the fractional point `noWalrasianFractional`, half of
each singleton for the first bidder and half of the pair for the second, which has objective
`7/2`, is optimal, and so is the dual point (`noWalrasianFractional_isPrimalOptimal`,
`noWalrasianDual_isDualOptimal`).

## References

* L. Blumrosen and N. Nisan, "Combinatorial auctions", Chapter 11 of N. Nisan, T. Roughgarden,
  É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press,
  2007, §11.3.1, equations (11.3)–(11.9), and Example 11.14.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionNoWalrasianDual

open Finset
open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

/-- Every bundle of the two goods. -/
private theorem bundles (S : Finset (Fin 2)) : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  revert S
  decide

private theorem pair_eq_univ : ({0, 1} : Finset (Fin 2)) = univ := by decide

private theorem zero_ne_univ : ({0} : Finset (Fin 2)) ≠ univ := by decide

private theorem one_ne_univ : ({1} : Finset (Fin 2)) ≠ univ := by decide

private theorem empty_ne_univ : (∅ : Finset (Fin 2)) ≠ univ := by decide

/-- **The dual certificate.** Utilities `(1/2, 0)` and item prices `(3/2, 3/2)`. -/
noncomputable def noWalrasianDual : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![1 / 2, 0], ![3 / 2, 3 / 2])

/-- **The certificate is dual feasible.** The unit-demand bidder's net values are `1/2` for
each single good, `-1` for the pair and `0` for nothing; the pair bidder's are `0` for the pair
and at most `0` otherwise. -/
theorem noWalrasianDual_mem_dualFeasible :
    noWalrasianDual ∈ (configurationLP noWalrasianValue).dualFeasible := by
  rw [noWalrasianDual, mem_dualFeasible_iff]
  refine ⟨fun i => by fin_cases i <;> norm_num, fun j => by fin_cases j <;> norm_num,
    fun i S => ?_⟩
  rcases bundles S with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [noWalrasianValue, noWalrasianValueNat, pair_eq_univ, zero_ne_univ, one_ne_univ,
      empty_ne_univ]

/-- **The certificate's objective is `7/2`.** -/
theorem noWalrasianDual_objective :
    (configurationLP noWalrasianValue).dualObjective noWalrasianDual = 7 / 2 := by
  rw [noWalrasianDual, dualObjective_eq]
  norm_num [Fin.sum_univ_two]

/-- **Upper bound `7/2`.** By weak duality against the certificate, every feasible fractional
allocation of this market has objective at most `7/2`. -/
theorem primalObjective_le_seven_halves {x : Fin 2 → Finset (Fin 2) → ℝ}
    (hx : x ∈ (configurationLP noWalrasianValue).primalFeasible) :
    (configurationLP noWalrasianValue).primalObjective x ≤ 7 / 2 :=
  noWalrasianDual_objective ▸
    primalObjective_le_dualObjective (v := noWalrasianValue) hx noWalrasianDual_mem_dualFeasible

/-- **The half-half point is LP optimal.** -/
theorem noWalrasianFractional_isPrimalOptimal :
    IsPrimalOptimal noWalrasianValue noWalrasianFractional :=
  isPrimalOptimal_of_primalObjective_eq noWalrasianValue noWalrasianFractional_feasible
    noWalrasianDual_mem_dualFeasible
    (by rw [noWalrasianFractional_objective, noWalrasianDual_objective])

/-- **The certificate is dual optimal.** -/
theorem noWalrasianDual_isDualOptimal : IsDualOptimal noWalrasianValue noWalrasianDual :=
  ⟨noWalrasianDual_mem_dualFeasible, fun up hup => by
    rw [noWalrasianDual_objective, ← noWalrasianFractional_objective]
    exact primalObjective_le_dualObjective (v := noWalrasianValue) noWalrasianFractional_feasible hup⟩

end MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionNoWalrasianDual
