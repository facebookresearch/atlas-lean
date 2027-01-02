/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.ChineseRestaurantTables

/-! The tables opened by the first two customers of the Chinese restaurant process. -/

public section

open Finset

namespace MathlibExtTest.Biology.PopulationGenetics.ChineseRestaurantTables

open MathlibExt.Biology.PopulationGenetics.ChineseRestaurant

#print axioms card_parts_eq_card_opens_and_crp_map_opens

/-- Both of the first two customers open a table with probability `θ / (θ + 1)`: the first
always does, the second with probability `θ / (θ + 1)`. -/
example (θ : ℝ) (hθ : 0 < θ) :
    (crp θ hθ 2).map (fun π i ↦ decide (∀ j < i, j ∉ π.part i)) ![true, true] =
      ENNReal.ofReal (θ / (θ + 1)) := by
  rw [(card_parts_eq_card_opens_and_crp_map_opens hθ 2).2, Fin.prod_univ_two]
  simp [hθ.ne']

/-- The second customer joins the first one's table with probability `1 / (θ + 1)`. -/
example (θ : ℝ) (hθ : 0 < θ) :
    (crp θ hθ 2).map (fun π i ↦ decide (∀ j < i, j ∉ π.part i)) ![true, false] =
      ENNReal.ofReal (1 / (θ + 1)) := by
  rw [(card_parts_eq_card_opens_and_crp_map_opens hθ 2).2, Fin.prod_univ_two]
  simp [hθ.ne']

/-- With a single customer, the number of tables of any partition is the number of customers who
open a table. -/
example (π : Finpartition (univ : Finset (Fin 1))) :
    #π.parts = #(univ.filter fun i : Fin 1 ↦ decide (∀ j < i, j ∉ π.part i)) :=
  (card_parts_eq_card_opens_and_crp_map_opens one_pos 1).1 π

end MathlibExtTest.Biology.PopulationGenetics.ChineseRestaurantTables
