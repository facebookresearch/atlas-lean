/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PricedWardropOligopoly
import Mathlib.Tactic.NormNum

/-!
# Tests for oligopoly pricing on parallel links

* The source's Example 5.2 with two links, `ℓ₀ = 0` and `ℓ₁(t) = 3t/2`, demand and reservation
  utility `1`, each link its own provider: the prices `(1, 1/2)` and flows `(2/3, 1/3)` form an
  oligopoly equilibrium of social surplus `5/6`, while routing all demand on link `0` has surplus
  `1`.
* Applied to the same equilibrium, the lower bound compares it with that flow: `5 · 1 ≤ 6 · 5/6`,
  with equality.
* The per-link inequality of the bound is an equality at the tight values `c = ν = 1`, `t = 1/2`.
* With one link per provider, a provider's profit is the payment on its link.
-/

namespace MathlibExtTest.GameTheory.PricedWardropOligopoly

open MathlibExt.GameTheory.SelfishRouting Finset

example : tightFlow 2 0 = 2 / 3 ∧ tightFlow 2 1 = 1 / 3 := by
  norm_num [tightFlow]

example : tightPrice 2 0 = 1 ∧ tightPrice 2 1 = 1 / 2 := by
  norm_num [tightPrice]

example : IsOligopolyEquilibrium id (tightLatency 2) 1 1 (tightPrice 2) (tightFlow 2) :=
  (tight_isOligopolyEquilibrium 2 le_rfl).1

example : 6 * pricedSocialSurplus (tightLatency 2) 1 (tightFlow 2) = 5 :=
  (tight_isOligopolyEquilibrium 2 le_rfl).2.1

-- Routing all demand on the zero-latency link.
private def allOnZero : Fin 2 → ℝ := ![1, 0]

private theorem allOnZero_feasible : allOnZero ∈ pricedFeasible 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [allOnZero]
  · simp [allOnZero, Fin.sum_univ_two]

example : pricedSocialSurplus (tightLatency 2) 1 allOnZero = 1 := by
  simp [pricedSocialSurplus, allOnZero, tightLatency, Fin.sum_univ_two]

-- The lower bound at the tight equilibrium, against routing all demand on link `0`.
example :
    5 * pricedSocialSurplus (tightLatency 2) 1 allOnZero ≤
      6 * pricedSocialSurplus (tightLatency 2) 1 (tightFlow 2) := by
  have h := (oligopoly_pricedSocialSurplus_five_sixths (owner := (id : Fin 2 → Fin 2))
    (fun i => (tightLatency_props 2 (by norm_num) i).1)
    (fun i => (tightLatency_props 2 (by norm_num) i).2.1)
    (fun i t _ => (tightLatency_props 2 (by norm_num) i).2.2 t)
    (tight_isOligopolyEquilibrium 2 le_rfl).1
    (fun i _ _ j hj => hj)).1
  exact h allOnZero allOnZero_feasible

example : 5 * (1 : ℝ) ^ 2 ≤ 4 * (1 ^ 2 + 1 / 2 * (1 - 1) + (1 / 2) ^ 2) :=
  five_mul_sq_le (by norm_num) le_rfl (by norm_num)

example (p x : Fin 3 → ℝ) (s : Fin 3) : oligopolyProfit id s p x = x s * p s := by
  simp [oligopolyProfit, Finset.filter_eq']

end MathlibExtTest.GameTheory.PricedWardropOligopoly
