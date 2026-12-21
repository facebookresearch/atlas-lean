/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.InteractingTrajectories.Algorithm
import Domains.Biology.PopulationGenetics.InteractingTrajectories.Kinks
import Domains.Biology.PopulationGenetics.InteractingTrajectories.Poisson
import Domains.Biology.PopulationGenetics.InteractingTrajectories.Slopes
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.PopulationGenetics.InteractingTrajectories`

* The quadratic-kinks input of size `3` is ordered and non-degenerate, with `k_3 = 3 · 4 = 12`
  kinks.
* The list of births `[(0, 1), (1/2, 2)]` is ordered. The residency computation costs at most
  `3 · 2 + 2 = 8` units on it and its residencies represent the resident type at all times
  `s ≥ 0`; the slopes lie in `(-4, 2]`, and there are at most `(3 · 2 - 1)(2 + 1) = 15` kinks.
* `slopeAt [(0, 1), (1, -1)]` is `1` at `1/2` and `-1` at `2`; `allSlopes []` returns `[[(0, 0)]]`
  at a cost of `1` unit.
* For any interarrival times `G`, slopes `A` and outcome `ω`, `pitBirth G ω 0 = 0` and
  `pitRenewalTime G A 0 ω = 0`.
-/

namespace DomainsTest.Biology.PopulationGenetics.InteractingTrajectories

open Domains.Biology.PopulationGenetics.InteractingTrajectories

example : IsOrderedInput 3 (exampleT 3) exampleA ∧ ¬IsDegenerate 3 (exampleT 3) exampleA ∧
    kinkCount 3 (exampleT 3) exampleA = 12 :=
  kinkCount_eq_quadratic (by norm_num)

private noncomputable def β₀ : List (ℝ × ℝ) := [(0, 1), (1 / 2, 2)]

private theorem length_β₀ : β₀.length = 2 := rfl

private theorem ordered_β₀ : IsOrderedInput β₀.length (inT β₀) (inA β₀) := by
  rw [length_β₀]
  refine ⟨fun _ => by simp [inT, β₀], fun i j hi hij hj => ?_, fun i hi hin => ?_⟩
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = 2 := by omega
    norm_num [inT, β₀]
  · interval_cases i <;> norm_num [inA, β₀]

private theorem slopes_β₀ :
    ∀ i, 1 ≤ i → i ≤ β₀.length → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 ∧ inA β₀ i = m := by
  intro i hi hin
  rw [length_β₀] at hin
  interval_cases i
  · exact ⟨1, le_rfl, by norm_num, by norm_num [inA, β₀]⟩
  · exact ⟨2, by norm_num, le_rfl, by norm_num [inA, β₀]⟩

example : (residencies β₀).time ≤ 8 := residencies_time_le β₀

example (s : ℝ) (hs : 0 ≤ s) :
    residencyAt (residencies β₀).ret.1.toList s = residentType 2 (inT β₀) (inA β₀) s :=
  (residencies_correct β₀ ordered_β₀).1 s hs

example {i : ℕ} (hi : i ≤ 2) {s : ℝ} (hs : 0 ≤ s) :
    -2 * 2 < slope 2 (inT β₀) (inA β₀) i s ∧ slope 2 (inT β₀) (inA β₀) i s ≤ 2 :=
  slope_mem_Ioc ordered_β₀ (by norm_num) (fun i hi hin => by
    obtain ⟨m, -, hm, e⟩ := slopes_β₀ i hi hin
    rw [e]; exact_mod_cast hm) hi hs

example : kinkCount 2 (inT β₀) (inA β₀) ≤ 15 :=
  kinkCount_le ordered_β₀ slopes_β₀

example : slopeAt [(0, 1), (1, -1)] (1 / 2) = 1 := by norm_num [slopeAt]

example : slopeAt [(0, 1), (1, -1)] 2 = -1 := by norm_num [slopeAt]

-- `walkSlopes` is unfolded once: its equation lemma recurs inside its own body, so `simp` with it
-- does not terminate.
set_option linter.unusedSimpArgs false in
example : (allSlopes []).ret = [[(0, 0)]] ∧ (allSlopes []).time = 1 := by
  have h0 : (default : HalfLine) = ⟨0, 0, 0, 1⟩ := rfl
  simp [allSlopes, residencies, residencyLoop, slopesLoop, advanceResidency, h0,
    Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind]
  unfold walkSlopes
  simp [h0, Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
    Cslib.Algorithms.Lean.TimeM.time_tick]

example {Ω : Type*} (G : ℕ → Ω → ℝ) (ω : Ω) : pitBirth G ω 0 = 0 := by
  simp [pitBirth, ProbabilityTheory.PoissonProcess.arrivalTime]

example {Ω : Type*} (G A : ℕ → Ω → ℝ) (ω : Ω) : pitRenewalTime G A 0 ω = 0 := by
  simp [pitRenewalTime]

end DomainsTest.Biology.PopulationGenetics.InteractingTrajectories
