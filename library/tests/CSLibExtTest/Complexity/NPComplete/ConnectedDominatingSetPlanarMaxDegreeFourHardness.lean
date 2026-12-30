/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFourHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to CONNECTED DOMINATING SET on planar graphs of maximum degree 4

The reduction maps a formula to a graph drawn on lattice points, given by a digit at every point.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFourHardness

open MetaMathlibExt.Complexity.NPComplete ConnectedDominatingSetPlanarMaxDegreeFour
open ConnectedDominatingSet (ConnectedDominatingSetFeasible)
open Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary Cslib.CookLevin

-- In the picture with the rows `6 5` and `8 1`, the leaf `6` and the switch `1` are joined to the
-- point `5`. The leaf `8` would only be joined to a point `5` above it.
example : drawnEdges 2 2 (fun p => [6, 5, 8, 1].getD (2 * p.2 + p.1) 0) = [(0, 1), (1, 3)] := by
  decide

-- In the tile of a clause, the left strand is joined to the horizontal piece above the tile at the
-- switch in row `6` only if the clause contains its literal.
example : Step (tile 1 true false) (2, 6) (3, 6) ∧ ¬ Step (tile 1 false true) (2, 6) (3, 6) := by
  decide +kernel

-- For one variable and no clause, there are 18 rows of 14 points, and 120 of them have the digit `5`
-- or `1`. A clause adds a tile, in which every literal of the clause adds one such point.
example : (inst 1 0 fun _ _ _ => false).1 = 252 ∧ (inst 1 0 fun _ _ _ => false).2.2 = 120 := by
  decide +kernel

example : (inst 1 1 fun _ _ _ => false).2.2 = 226 ∧ (inst 1 1 fun _ _ b => b).2.2 = 227 := by
  decide +kernel

-- For one variable, the clause `x` alone can be satisfied, but not together with the clause `¬x`.
example : ConnectedDominatingSetFeasible (inst 1 1 fun _ _ b => b) :=
  (feasible_inst_iff Nat.one_pos).2 ⟨fun _ => true, fun _ _ => ⟨0, Nat.one_pos, rfl⟩⟩

example : ¬ ConnectedDominatingSetFeasible (inst 1 2 fun i _ b => b == (i == 1)) := by
  rw [feasible_inst_iff Nat.one_pos]
  rintro ⟨α, hα⟩
  obtain ⟨j, hj, h₁⟩ := hα 0 (by decide)
  obtain ⟨k, hk, h₂⟩ := hα 1 (by decide)
  obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by omega
  simp_all

-- The formula `(x₀ ∨ x₁) ∧ ¬x₀` is mapped to a yes-instance. The formula `x₀ ∧ ¬x₀` and the empty
-- bit string, which encodes no formula, are mapped to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    connectedDominatingSetPlanarMaxDegreeFourDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    connectedDominatingSetPlanarMaxDegreeFourDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    connectedDominatingSetPlanarMaxDegreeFourDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_connectedDominatingSetPlanarMaxDegreeFour
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).2 ⟨fun n => n == 1, by simp⟩
  · rw [Bool.eq_false_iff, Ne, satDec_encodeCNF]
    simp [CNFSat]
  · exact satDec_of_decodeCNF_eq_none rfl

example : NPHard connectedDominatingSetPlanarMaxDegreeFourDec :=
  .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_connectedDominatingSetPlanarMaxDegreeFour

end CSLibExtTest.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFourHardness
