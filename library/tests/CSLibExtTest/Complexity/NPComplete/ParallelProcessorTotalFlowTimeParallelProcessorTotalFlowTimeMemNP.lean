/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTimeParallelProcessorTotalFlowTimeMemNP
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTime

open BitstringEncoding
open TotalCompletionTimeWithReleaseTimes (taskLength releaseTime)

private abbrev instanceWith (m K : ℕ) : ParallelProcessorTotalFlowTimeInstance :=
  ([(2, 3), (1, 3)], m, K)

private theorem parallelYes : parallelProcessorTotalFlowTimeDec (bitEncode (instanceWith 2 3)) =
    true := by
  have hw : WellFormed (instanceWith 2 3) := by unfold WellFormed instanceWith; decide
  have hf : ParallelProcessorTotalFlowTimeFeasible (instanceWith 2 3) := by
    exact ⟨fun _ => 3, fun t => ⟨t, t.isLt⟩, by unfold taskLength; decide,
      by unfold releaseTime; decide, by unfold taskLength releaseTime; decide⟩
  simp [parallelProcessorTotalFlowTimeDec, hw, hf]

private theorem serialNo : parallelProcessorTotalFlowTimeDec (bitEncode (instanceWith 1 3)) =
    false := by
  have hf : ¬ ParallelProcessorTotalFlowTimeFeasible (instanceWith 1 3) := by
    rintro ⟨σ, p, hn, hr, hs⟩
    let a : Fin 2 := 0
    let b : Fin 2 := 1
    have he : p a = p b := Subsingleton.elim _ _
    have hd := hn a b (by decide) he
    have ha := hr a
    have hb := hr b
    change 3 ≤ σ a at ha
    change 3 ≤ σ b at hb
    change σ a + 2 ≤ σ b ∨ σ b + 1 ≤ σ a at hd
    change (∑ t : Fin 2, (σ t + taskLength (tasks (instanceWith 1 3)) t -
      releaseTime (tasks (instanceWith 1 3)) t)) ≤ 3 at hs
    rw [Fin.sum_univ_two] at hs
    change σ a + 2 - 3 + (σ b + 1 - 3) ≤ 3 at hs
    omega
  simp [parallelProcessorTotalFlowTimeDec, hf]

private theorem serialYes : parallelProcessorTotalFlowTimeDec (bitEncode (instanceWith 1 4)) =
    true := by
  have hw : WellFormed (instanceWith 1 4) := by unfold WellFormed instanceWith; decide
  have hf : ParallelProcessorTotalFlowTimeFeasible (instanceWith 1 4) := by
    exact ⟨fun t => if t.val = 0 then 4 else 3, fun _ => 0, by unfold taskLength; decide,
      by unfold releaseTime; decide, by unfold taskLength releaseTime; decide⟩
  simp [parallelProcessorTotalFlowTimeDec, hw, hf]

/-- A bounded verifier accepts feasible schedules and rejects over-budget or malformed inputs. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (instanceWith 2 3)).length ∧
      R (bitEncode (instanceWith 2 3), w) = true) ∧
    (∃ w, w.length ≤ p.eval (bitEncode (instanceWith 1 4)).length ∧
      R (bitEncode (instanceWith 1 4), w) = true) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (instanceWith 1 3)).length →
      R (bitEncode (instanceWith 1 3), w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (instanceWith 0 3)).length →
      R (bitEncode (instanceWith 0 3), w) = false) ∧
    (∀ w, w.length ≤ p.eval [true].length → R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := parallelProcessorTotalFlowTime_mem_NP
  have reject (x : List Bool) (hx : parallelProcessorTotalFlowTimeDec x = false)
      (w : List Bool) (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
    cases hv : R (x, w)
    · rfl
    · have ht := (h x).mpr ⟨w, hw, hv⟩
      simp [hx] at ht
  refine ⟨p, R, hR, (h _).mp parallelYes, (h _).mp serialYes,
    reject _ serialNo, reject _ ?_, reject _ ?_⟩
  · have hw : ¬ WellFormed (instanceWith 0 3) := by unfold WellFormed instanceWith; decide
    simp [parallelProcessorTotalFlowTimeDec, hw]
  · have hd : bitDecode (α := ParallelProcessorTotalFlowTimeInstance) [true] = none := rfl
    simp [parallelProcessorTotalFlowTimeDec, hd]

end MetaMathlibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTime
