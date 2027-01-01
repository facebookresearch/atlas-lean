/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.EisenbergGaleProgram
import Mathlib.Tactic.NormNum

/-!
# Tests for the Eisenberg–Gale program

The optimal multipliers are exactly the equilibrium prices. In a market with one buyer of budget `3`
and one good, the only optimal multiplier is `3`.
-/

namespace EisenbergGaleProgramTest

open MathlibExt.Economics MathlibExt.Economics.LinearFisherMarket

/-- The program has an optimal solution and optimal multipliers, and a vector is an optimal
multiplier vector exactly when it is an equilibrium price vector. -/
theorem multiplier_iff {B G : Type*} [Fintype B] [Fintype G] (M : LinearFisherMarket B G) :
    (∃ x, M.IsEisenbergGaleOptimal x) ∧
      ∀ p, M.IsEisenbergGaleMultiplier p ↔ ∃ x, M.IsEquilibrium p x := by
  obtain ⟨⟨h₁, ⟨q, x, hq⟩, -⟩, ⟨h₂, -⟩, -⟩ := M.eisenbergGale_program
  exact ⟨⟨x, h₂ q x hq⟩, fun p => ⟨fun hp => ⟨x, h₁ x p (h₂ q x hq) hp⟩,
    fun ⟨_, h⟩ => h.isEisenbergGaleMultiplier⟩⟩

/-- One buyer with budget `3` and one good. -/
private def single : LinearFisherMarket Unit Unit where
  budget _ := 3
  utility _ _ := 1
  budget_pos _ := by norm_num
  utility_nonneg _ _ := zero_le_one
  exists_valued_good _ := ⟨(), one_pos⟩
  exists_valuing_buyer _ := ⟨(), one_pos⟩

/-- An equilibrium of `single` sells the good at price `3`. -/
private theorem single_price {p : Unit → ℝ} {x : Unit → Unit → ℝ}
    (h : single.IsEquilibrium p x) : p = fun _ => 3 := by
  have hsold := (single.eisenbergGale_program.1.2.2 p x h).2 ()
  have hcost := (single.isEquilibrium_iff_satisfiesEquilibriumConditions.1 h).2.2.2.2 ()
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hsold
  simp only [dotProduct, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hsold,
    mul_one] at hcost
  exact funext fun _ => hcost

example (p : Unit → ℝ) : single.IsEisenbergGaleMultiplier p ↔ p = fun _ => 3 := by
  constructor
  · intro hp
    obtain ⟨x, hx⟩ := ((multiplier_iff single).2 p).1 hp
    exact single_price hx
  · rintro rfl
    obtain ⟨q, x, hq⟩ := single.eisenbergGale_program.1.2.1
    exact single_price hq ▸ hq.isEisenbergGaleMultiplier

end EisenbergGaleProgramTest
