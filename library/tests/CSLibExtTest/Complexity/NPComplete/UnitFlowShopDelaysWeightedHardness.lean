/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitFlowShopDelaysWeightedHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to F2|p_ij=1;t_j|Σw_jC_j
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlowShopDelaysWeightedHardness

open Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopDelaysWeighted

-- The clause `x₀` with an empty second slot, then an unterminated `¬x₀`. A dangling bit is ignored.
example : rows [true, false, false, true, false, false, true, true] = [[1, 0], [2]] := rfl
example : rows [true] = [[]] := rfl

-- One class with one job and one slot. The job of the slot has the weight `2`. It uses the slot
-- if the slot is not free, and starts one time unit later on the second machine otherwise.
example : tableInstance 1 1 1 (fun _ _ => 0) (fun _ => true) = ([(3, 2), (1, 1)], 14) := by
  decide
example : tableInstance 1 1 1 (fun _ _ => 0) (fun _ => false) = ([(2, 2), (1, 1)], 12) := by
  decide

-- The two jobs complete at the times `5` and `4`.
example : UnitFlowShopDelaysWeightedFeasible ([(3, 2), (1, 1)], 14) :=
  ⟨![0, 1], ![4, 3], by decide, by decide, by decide, by decide⟩

-- Without a free slot the two jobs meet on the second machine.
example : ¬ UnitFlowShopDelaysWeightedFeasible
    (tableInstance 1 1 1 (fun _ _ => 0) (fun _ => false)) := by
  intro h
  obtain ⟨pos, H⟩ := timetable_of_feasible (by decide) h
  exact Bool.false_ne_true (H.free 0 (by decide) 0 (by decide))

-- The empty formula has no clause to satisfy, and an empty clause cannot be satisfied.
example : unitFlowShopDelaysWeightedDec (reduce []) = true := by
  classical
  rw [← reduce_correct, denseSatDec, decide_eq_true_eq]
  exact ⟨[], fun c hc => absurd hc List.not_mem_nil⟩

example : unitFlowShopDelaysWeightedDec (reduce [false, false]) = false := by
  rw [← reduce_correct, denseSatDec, decide_eq_false_iff_not]
  rintro ⟨a, ha⟩
  exact clauseSat_nil a (ha [] (by decide))

-- `x₀ ∧ ¬x₁` holds for one assignment, and `x₀ ∧ ¬x₀` for none.
example : unitFlowShopDelaysWeightedDec
    (reduce (encodeCNF [[some true], [none, some false]])) = true := by
  classical
  rw [← reduce_correct, denseSatDec, decide_eq_true_eq]
  exact ⟨[true, false], (check_iff _ _).mp (by decide)⟩

example : unitFlowShopDelaysWeightedDec
    (reduce (encodeCNF [[some true], [some false]])) = false := by
  rw [← reduce_correct, denseSatDec, decide_eq_false_iff_not, SAT, decodeCNF_encodeCNF]
  rintro ⟨a, ha⟩
  obtain ⟨j, b, hj, hb⟩ := ha [some true] (by simp)
  obtain ⟨k, c, hk, hc⟩ := ha [some false] (by simp)
  rcases j with _ | j <;> rcases k with _ | k <;> simp_all

-- One map answers SAT on all bit strings, such as `[true]`, which encodes no formula.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unitFlowShopDelaysWeightedDec ∘ f = Cslib.CookLevin.satDec ∧
    unitFlowShopDelaysWeightedDec (f [true]) = false :=
  let ⟨f, hf, h⟩ := satDec_polyManyOneRed_unitFlowShopDelaysWeighted
  ⟨f, hf, funext fun x => (h x).symm,
    (h [true]).symm.trans (ToBinary.satDec_of_decodeCNF_eq_none rfl)⟩

end CSLibExtTest.Complexity.NPComplete.UnitFlowShopDelaysWeightedHardness
