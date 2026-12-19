/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespanMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# THREE-PROCESSOR PARALLEL TASK SCHEDULING `P3|size_i|Cmax` NP membership tests

The tests extract the verifier that NP membership provides. On two unit-time tasks of size `2`, it
accepts a short certificate when the bound `2` lets the tasks run one after the other, and rejects
every short certificate when the bound `1` makes them run together, on `2 + 2 = 4` processors.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeProcessorParallelTaskMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespan

-- Two unit-time tasks of size `2`, with the bound `K`.
private abbrev wide (K : ℕ) : ThreeProcessorParallelTaskMakespanInstance := ([(1, 2), (1, 2)], K)

-- With the bound `2` the tasks run at times `0` and `1`.
private theorem wide_two_accepted :
    threeProcessorParallelTaskMakespanDec (bitEncode (wide 2)) = true := by
  have hw : WellFormed (wide 2) := by unfold WellFormed; decide
  have hf : ThreeProcessorParallelTaskMakespanFeasible (wide 2) := by
    refine ⟨fun j => j, by decide, fun t => ?_⟩
    by_cases ht : t < 2
    · interval_cases t <;> decide
    · rw [Finset.filter_false_of_mem fun j _ => by
        have hp : ([(1, 2), (1, 2)].get j).1 = 1 := by fin_cases j <;> rfl
        have hj : (j : ℕ) < 2 := j.isLt
        dsimp only
        omega]
      simp
  simp [threeProcessorParallelTaskMakespanDec, bitDecode_bitEncode, hw, hf]

-- With the bound `1` both tasks run at time `0`.
private theorem wide_one_rejected :
    threeProcessorParallelTaskMakespanDec (bitEncode (wide 1)) = false := by
  have hf : ¬ ThreeProcessorParallelTaskMakespanFeasible (wide 1) := by
    rintro ⟨s, hK, hcap⟩
    have hz : ∀ j, s j = 0 := fun j => by
      have h := hK j
      change s j + ([(1, 2), (1, 2)].get j).1 ≤ 1 at h
      have hp : ([(1, 2), (1, 2)].get j).1 = 1 := by fin_cases j <;> rfl
      omega
    have h := hcap 0
    simp only [hz] at h
    revert h
    decide
  simp [threeProcessorParallelTaskMakespanDec, bitDecode_bitEncode, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (wide 2)).length ∧
      R (bitEncode (wide 2), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (wide 1)).length →
      R (bitEncode (wide 1), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := threeProcessorParallelTaskMakespan_mem_NP
  refine ⟨p, R, hR, (h _).mp wide_two_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (wide 1), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [wide_one_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ThreeProcessorParallelTaskMakespanMemNP
