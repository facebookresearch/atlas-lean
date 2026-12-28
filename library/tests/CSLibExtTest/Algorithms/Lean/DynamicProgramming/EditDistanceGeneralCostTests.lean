/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.GeneralCost

@[expose] public section

namespace Cslib.Algorithms.Lean.EditDistanceGeneralCostTests

open Cslib.Algorithms.Lean
open scoped NNReal

/-- Unit deletion and insertion costs, substitution cost `0` between equal letters and `2`
between distinct ones. -/
def indelCosts : EditCosts Nat where
  delete _ := 1
  insert _ := 1
  substitute a b := if a = b then 0 else 2

-- Keeping a letter costs as much as substituting it by itself.
example (costs : EditCosts Nat) (a : Nat) :
    EditStep.weightedCost costs (.keep a) = costs.substitute a a := rfl

example (costs : EditCosts Nat) :
    EditScript.weightedCost costs [.delete 1, .insert 2, .substitute 3 4, .keep 5] =
      costs.delete 1 + costs.insert 2 + costs.substitute 3 4 + costs.substitute 5 5 := by
  simp [EditScript.weightedCost, EditStep.weightedCost, add_assoc]

-- The scripts of the examples transform their sources as stated.
example : EditScript.Transforms [.substitute 1 2] [1] [2] := by unfold EditScript.Transforms; decide
example : EditScript.Transforms [.delete 1, .insert 2] [1] [2] := by
  unfold EditScript.Transforms; decide
example : ¬ EditScript.Transforms [.keep 1] [1] [2] := by unfold EditScript.Transforms; decide
example : ¬ EditScript.Transforms [.delete 2] [1] [] := by unfold EditScript.Transforms; decide

-- Under `indelCosts`, replacing `1` by `2` costs at most `2`.
example : weightedEditDistance indelCosts [1] [2] ≤ 2 := by
  have h := weightedEditDistance_le indelCosts
    (show EditScript.Transforms [.delete 1, .insert 2] [1] [2] by
      unfold EditScript.Transforms; decide)
  simpa [EditScript.weightedCost, EditStep.weightedCost, indelCosts, one_add_one_eq_two]
    using h

-- Keeping every letter costs `0` under `indelCosts`, so a word is at distance `0` from itself.
example : weightedEditDistance indelCosts [1, 2] [1, 2] = 0 := by
  have h := weightedEditDistance_le indelCosts
    (show EditScript.Transforms [.keep 1, .keep 2] [1, 2] [1, 2] by
      unfold EditScript.Transforms; decide)
  simpa [EditScript.weightedCost, EditStep.weightedCost, indelCosts] using h

-- The distance is the cost of some script.
example (costs : EditCosts Nat) (source target : List Nat) :
    ∃ script : EditScript Nat, script.Transforms source target ∧
      script.weightedCost costs = weightedEditDistance costs source target :=
  exists_transforms_weightedCost_eq costs source target

end Cslib.Algorithms.Lean.EditDistanceGeneralCostTests
