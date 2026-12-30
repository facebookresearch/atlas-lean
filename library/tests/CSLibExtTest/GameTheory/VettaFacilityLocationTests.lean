/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.VettaFacilityLocation
import Mathlib.Tactic.NormNum

/-!
# Tests for Vetta's competitive facility location game

Two providers, `false` and `true`, choose among two locations: provider `false` can only open
location `false`, provider `true` can open either. Client `false` has reservation value `10` and
connection costs `3` and `5` to the locations `false` and `true`; client `true` has reservation
value `4` and costs `4` and `1`.

* With provider `true` at location `true`, provider `false` is the cheapest provider of client
  `false` at the price `min 10 5 = 5` (profit `2`), and provider `true` is the cheapest provider
  of client `true` at the price `min 4 4 = 4` (profit `3`). The social value is `7 + 3 = 10`.
* With both providers at location `false`, they tie for every client: each price equals the
  common cost and both profits are `0`. The social value is `7 + 0 = 7`.

A one-provider game checks that the price is the reservation value when there is no other
provider.
-/

open Finset Cslib.GameTheory Cslib.GameTheory.CompetitiveFacilityLocation

namespace VettaFacilityLocationTests

/-- The two-provider, two-location, two-client game of the module docstring. -/
private noncomputable def F : CompetitiveFacilityLocation Bool Bool Bool where
  locations := fun i => if i then univ else {false}
  locations_nonempty := fun i => by cases i <;> simp
  reservation := fun j => if j then 4 else 10
  cost := fun j ℓ => if j then (if ℓ then 1 else 4) else (if ℓ then 5 else 3)
  cost_le_reservation := fun j ℓ => by cases j <;> cases ℓ <;> norm_num

/-- Provider `false` at location `false`, provider `true` at location `true`. -/
private def s₁ : F.game.Profile
  | false => ⟨false, by simp [game, F]⟩
  | true => ⟨true, by simp [game, F]⟩

/-- Both providers at location `false`. -/
private def s₂ : F.game.Profile
  | false => ⟨false, by simp [game, F]⟩
  | true => ⟨false, by simp [game, F]⟩

@[simp] private theorem erase_false : ({true, false} : Finset Bool).erase false = {true} := by
  decide

/-! ### Capped costs and social values -/

example : F.cappedCost {false, true} false = 3 := by
  norm_num [cappedCost, F]

example : F.cappedCost {false, true} true = 1 := by
  norm_num [cappedCost, F]

example : F.cappedCost {false} true = 4 := by
  norm_num [cappedCost, F]

example : F.cappedCost ∅ false = 10 := by
  simp [cappedCost, F]

example : F.socialValue {false, true} = 10 := by
  norm_num [socialValue, cappedCost, F]

example : F.socialValue {false} = 7 := by
  norm_num [socialValue, cappedCost, F]

example : F.socialValue ∅ = 0 := by
  simp [socialValue, cappedCost, F]

/-! ### The profile with provider `true` at location `true` -/

example : F.IsCheapest s₁ false false := by
  intro k
  cases k <;> norm_num [s₁, F]

example : ¬ F.IsCheapest s₁ false true := by
  intro h
  have := h false
  norm_num [s₁, F] at this

example : F.IsCheapest s₁ true true := by
  intro k
  cases k <;> norm_num [s₁, F]

example : ¬ F.IsCheapest s₁ true false := by
  intro h
  have := h true
  norm_num [s₁, F] at this

example : F.price s₁ false false = 5 := by
  norm_num [price, cappedCost, s₁, F]

example : F.price s₁ true true = 4 := by
  norm_num [price, cappedCost, s₁, F]

/-- Provider `false` earns `5 - 3 = 2` from client `false`. -/
example : F.profit s₁ false false = 2 := by
  norm_num [profit, IsCheapest, price, cappedCost, s₁, F]

example : F.profit s₁ false true = 0 := by
  norm_num [profit, IsCheapest, price, cappedCost, s₁, F]

example : F.profit s₁ true false = 0 := by
  norm_num [profit, IsCheapest, price, cappedCost, s₁, F]

/-- Provider `true` earns `4 - 1 = 3` from client `true`. -/
example : F.profit s₁ true true = 3 := by
  norm_num [profit, IsCheapest, price, cappedCost, s₁, F]

example : F.game.toStrategicGame.payoff false s₁ = 2 := by
  show ∑ j, F.profit s₁ false j = 2
  norm_num [profit, IsCheapest, price, cappedCost, s₁, F]

example : F.game.toStrategicGame.payoff true s₁ = 3 := by
  show ∑ j, F.profit s₁ true j = 3
  norm_num [profit, IsCheapest, price, cappedCost, s₁, F]

example : F.game.profileValue s₁ = 10 := by
  have h : F.game.chosen s₁ = {false, true} := by
    ext ℓ
    cases ℓ <;> simp [UtilityGame.chosen, game, s₁]
  show F.game.socialValue (F.game.chosen s₁) = 10
  rw [h]
  show F.socialValue {false, true} = 10
  norm_num [socialValue, cappedCost, F]

/-! ### The profile with both providers at location `false` -/

example : F.IsCheapest s₂ false false ∧ F.IsCheapest s₂ false true := by
  constructor <;> intro k <;> cases k <;> norm_num [s₂, F]

example : F.price s₂ false false = 3 ∧ F.price s₂ false true = 3 := by
  constructor <;> norm_num [price, cappedCost, s₂, F]

example : F.price s₂ true false = 4 ∧ F.price s₂ true true = 4 := by
  constructor <;> norm_num [price, cappedCost, s₂, F]

example (i j : Bool) : F.profit s₂ i j = 0 := by
  cases i <;> cases j <;> norm_num [profit, IsCheapest, price, cappedCost, s₂, F]

example : F.game.profileValue s₂ = 7 := by
  have h : F.game.chosen s₂ = {false} := by
    ext ℓ
    cases ℓ <;> simp [UtilityGame.chosen, game, s₂]
  show F.game.socialValue (F.game.chosen s₂) = 7
  rw [h]
  show F.socialValue {false} = 7
  norm_num [socialValue, cappedCost, F]

/-! ### One provider -/

/-- One provider, one location and one client with reservation value `10` and cost `3`. -/
private noncomputable def F₁ : CompetitiveFacilityLocation Unit Unit Unit where
  locations := fun _ => univ
  locations_nonempty := fun _ => univ_nonempty
  reservation := fun _ => 10
  cost := fun _ _ => 3
  cost_le_reservation := fun _ _ => by norm_num

/-- With no other provider, the price is the reservation value. -/
example (s : F₁.game.Profile) : F₁.price s () () = 10 := by
  simp [price, cappedCost, F₁]

example (s : F₁.game.Profile) : F₁.profit s () () = 7 := by
  norm_num [profit, IsCheapest, price, cappedCost, F₁]

end VettaFacilityLocationTests
