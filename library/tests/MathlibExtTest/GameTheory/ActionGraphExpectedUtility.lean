/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ActionGraphExpectedUtility
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.ActionGraph Convexity Finset

namespace MathlibExtTest.GameTheory.ActionGraphExpectedUtility

private def S : Finset Bool := {true}
private def menus : Fin 2 → Finset Bool := fun _ => univ

-- Four ordered profiles collapse to three occupancies. Layer 1 takes four arithmetic gates,
-- layer 2 takes eight, and reading the three payoffs takes six more.
example : (keys S 2 menus).card = 3 ∧ layerGates S 2 menus + 2 * (keys S 2 menus).card = 18 := by
  decide

-- With an empty neighborhood every profile maps to the sole empty vector. Restricted menus
-- whose only allowed name lies outside a nonempty neighborhood also leave just one key.
example : (keys (∅ : Finset Bool) 2 menus).card = 1 ∧
    (keys S 2 (fun _ => {false})).card = 1 := by decide

private noncomputable def mix (i : Fin 2) : StdSimplex ℝ Bool :=
  StdSimplex.ofWeights (fun b => if i = 0 then (if b then 1 / 4 else 3 / 4)
    else (if b then 1 / 3 else 2 / 3)) (fun b => by split <;> split <;> norm_num)
    (by by_cases h : i = 0 <;> norm_num [h])

-- The focal player chooses true, which is its own neighbor. Payoff is 1 exactly when one
-- opponent also chooses true, so the two distinct profiles contribute 1/4·2/3 + 3/4·1/3.
example : actionValue S true menus (fun i a => (mix i).weights a)
    (fun q => if q ⟨true, by decide⟩ = 2 then 1 else 0) = 5 / 12 := by
  rw [expectedUtility_eq_profiles S true menus mix (fun i => subset_univ _)]
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm, Fintype.sum_prod_type]
  have count (x : Fin 2 → Bool) : occupancy S x ⟨true, by decide⟩ =
      (if x 0 = true then 1 else 0) + (if x 1 = true then 1 else 0) := Fin.sum_univ_two _
  norm_num [mix, bump, count, Fin.prod_univ_two, Fintype.sum_bool, finTwoArrowEquiv]

end MathlibExtTest.GameTheory.ActionGraphExpectedUtility
