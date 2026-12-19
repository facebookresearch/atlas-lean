/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTimeUnitMultiprocessorTaskJobShopChainsCompletionTimeMemNP

/-!
# Certificate tests for unit multiprocessor-task job shops with chains

A single polynomial-time verifier must work for all encoded schedules, including
instances with cycles, and reject undecodable inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime

open MetaMathlibExt.BitstringEncoding Cslib.Complexity

private abbrev Instance := UnitMultiprocessorTaskJobShopChainsCompletionTimeInstance

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ i : Instance, WellFormed i → UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible i →
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w)) ∧
    (∀ (i : Instance) (w : List Bool), w.length ≤ p.eval (bitEncode i).length →
      R (bitEncode i, w) → WellFormed i ∧
        UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible i) ∧
    (∀ x, bitDecode (α := Instance) x = none →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false) := by
  classical
  obtain ⟨p, R, hr, h⟩ := unitMultiprocessorTaskJobShopChainsCompletionTime_mem_NP
  refine ⟨p, R, hr, ?_, ?_, ?_⟩
  · intro i hw hf
    apply (h (bitEncode i)).mp
    simp [unitMultiprocessorTaskJobShopChainsCompletionTimeDec, hw, hf]
  · intro i w hl ha
    have hy := (h (bitEncode i)).mpr ⟨w, hl, ha⟩
    simpa [unitMultiprocessorTaskJobShopChainsCompletionTimeDec] using hy
  · intro x hx w hl
    apply Bool.eq_false_iff.mpr
    intro ha
    have hy := (h x).mpr ⟨w, hl, ha⟩
    simp [unitMultiprocessorTaskJobShopChainsCompletionTimeDec, hx] at hy

private def cycle : Instance := ((2, [[[1, 2]], [[2]]], 5), [(0, 1), (1, 0)])

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧ (∀ x, unitMultiprocessorTaskJobShopChainsCompletionTimeDec x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode cycle).length →
      R (bitEncode cycle, w) = false := by
  obtain ⟨p, R, hr, h⟩ := unitMultiprocessorTaskJobShopChainsCompletionTime_mem_NP
  refine ⟨p, R, hr, h, fun w hl => Bool.eq_false_iff.mpr fun ha => ?_⟩
  have hy := (h (bitEncode cycle)).mpr ⟨w, hl, ha⟩
  simp only [unitMultiprocessorTaskJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
    decide_eq_true_eq] at hy
  let j : Fin cycle.1.2.1.length := ⟨0, by decide⟩
  let k : Fin cycle.1.2.1.length := ⟨1, by decide⟩
  have hj : Arc cycle j k := by simp [Arc, cycle, j, k]
  have hk : Arc cycle k j := by simp [Arc, cycle, j, k]
  exact hy.1.2.2.2.2 j (.tail (.single hj) hk)

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime
