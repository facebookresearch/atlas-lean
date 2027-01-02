/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardinessHardness

/-!
# Tests for the reduction to unbounded parallel-batching weighted tardiness with release dates
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness

open BoundedParallelBatchingReleaseCompletion (IsBatchSequence batchLength)
open Cslib.Complexity Cslib.CookLevin

-- Together with membership in NP, the reduction gives NP-completeness.
example : NPComplete unboundedParallelBatchingReleaseWeightedTardinessDec :=
  NPComplete.mk unboundedParallelBatchingReleaseWeightedTardiness_mem_NP
    (NPHard.of_polyManyOneRed SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unboundedParallelBatchingReleaseWeightedTardiness)

-- A single reduction distinguishes the empty formula, a formula with an empty clause and a
-- malformed bit string.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    unboundedParallelBatchingReleaseWeightedTardinessDec (f (encodeCNF [])) = true ∧
    unboundedParallelBatchingReleaseWeightedTardinessDec (f (encodeCNF [[]])) = false ∧
    unboundedParallelBatchingReleaseWeightedTardinessDec (f []) = false := by
  classical
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unboundedParallelBatchingReleaseWeightedTardiness
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h, satDec]
  · exact ite_eq_left ⟨[], rfl, fun _ => false, by simp⟩
  · refine ite_eq_right ?_
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] List.mem_cons_self
  · refine ite_eq_right ?_
    rintro ⟨φ, he, -⟩
    have hd : decodeCNF [] = none := rfl
    simp [← he, decodeCNF_encodeCNF] at hd

/-! ### The jobs `(p, r, d, w)` -/

-- For the entries `1, 1` the unit is `u = 5`, and the jobs are the last job, two fixed jobs and
-- two items.
private abbrev ones : UnboundedParallelBatchingReleaseWeightedTardinessInstance :=
  ([(21, 22, 43, 3), (5, 15, 24, 3), (15, 0, 19, 3), (7, 15, 42, 2), (17, 0, 42, 2)], 2)

example : reduce [1, 1] = ones := by decide

-- The batches on `[0, 17)`, `[17, 22)` and `[22, 43)` hold the second fixed job with its item, the
-- first fixed job, and the last job with the first item, which is one unit late.
example : UnboundedParallelBatchingReleaseWeightedTardinessFeasible ones :=
  ⟨![2, 1, 0, 2, 0], fun k => [0, 17, 22].getD k 0,
    by unfold IsBatchSequence batchLength; decide, by decide, by decide⟩

-- With no entries, the last job alone is on time.
example : reduce [] = ([(1, 0, 1, 1)], 0) := by decide

example : UnboundedParallelBatchingReleaseWeightedTardinessFeasible (reduce []) :=
  ((reduce_correct []).mpr ⟨[], .slnil, rfl⟩).2

-- An entry `0` never costs anything, and `2, 1, 1` splits evenly.
example : UnboundedParallelBatchingReleaseWeightedTardinessFeasible (reduce [0]) :=
  ((reduce_correct [0]).mpr ⟨[], List.nil_sublist _, rfl⟩).2

example : UnboundedParallelBatchingReleaseWeightedTardinessFeasible (reduce [2, 1, 1]) :=
  ((reduce_correct [2, 1, 1]).mpr ⟨[2], by decide, rfl⟩).2

-- An odd sum has no half, and neither has `4, 1, 1`, whose sum is even.
example : ¬ UnboundedParallelBatchingReleaseWeightedTardinessFeasible (reduce [1]) := fun h => by
  obtain ⟨xs, -, hx⟩ := (reduce_correct [1]).mp ⟨by unfold WellFormed; decide, h⟩
  simp only [List.sum_cons, List.sum_nil] at hx
  omega

example : ¬ UnboundedParallelBatchingReleaseWeightedTardinessFeasible (reduce [4, 1, 1]) :=
  fun h => by
    obtain ⟨xs, hxs, hx⟩ := (reduce_correct [4, 1, 1]).mp ⟨by unfold WellFormed; decide, h⟩
    have : ∀ ys ∈ [4, 1, 1].sublists, ys.sum * 2 ≠ [4, 1, 1].sum := by decide
    exact this xs (List.mem_sublists.mpr hxs) hx

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness
