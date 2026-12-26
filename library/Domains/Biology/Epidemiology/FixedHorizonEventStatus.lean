/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Survival.IdentifiableHazardContinuous

/-!
# Fixed-horizon event status from right-censored follow-up

The three-way classifier of a right-censored observation `(U, δ) = (T ∧ C, 1{T ≤ C})` against a
fixed horizon `h`: Yes (`some true`) when an event is observed by `h`, No (`some false`) when the
subject is known to be event-free through `h`, and Unknown (`none`) when follow-up ends before `h`
without an event.
-/

@[expose] public section

namespace WantedExt.Biology.FixedHorizonEventStatusWanted

open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime

/-- **Fixed-horizon event status from right-censored follow-up.**
For a nonnegative horizon `h`, first-event time `T`, and observation-end time `C`
measured from a common origin, classify the observation `censoredObsMap (T, C)`.
Write its time and flag as `U` and `δ`; the imported map gives `U = min T C`
and `δ = decide (T ≤ C)`, so an event wins a tie.

The classifier returns `some true` (Yes) exactly when `U ≤ h` and `δ = true`,
`some false` (No) exactly when `h < U` or `U = h` and `δ = false`, and
`none` (Unknown) exactly when `U < h` and `δ = false`.
Yes entails `T ≤ h`; No entails `h < T`, meaning event-free through `h`.
For Unknown, the same observation and censoring time are compatible with
nonnegative first-event times both by and beyond `h`. Thus `none` records
missing information about the binary endpoint `T ≤ h`, whose probability is
the estimand, rather than a third biological outcome.

Sources: Penn State, STAT 509 §5.2, “Special Considerations for Event Times”
(https://online.stat.psu.edu/stat509/lesson/5/5.2), and §11.5,
“Safety and Efficacy (Phase II) Studies: Survival Analysis”
(https://online.stat.psu.edu/stat509/lesson/11/11.5).
The equality cases follow from the specified event-wins-ties flag. -/
@[nolint unusedArguments]
noncomputable def fixedHorizonEventStatus :
    { classify : ℝ → (ℝ × Bool) → Option Bool //
      ∀ (h T C : ℝ) (_hh : 0 ≤ h) (_hT : 0 ≤ T) (_hC : 0 ≤ C),
        let obs := censoredObsMap (T, C)
        (classify h obs = some true ↔ obs.1 ≤ h ∧ obs.2 = true) ∧
        (classify h obs = some false ↔ h < obs.1 ∨ obs.1 = h ∧ obs.2 = false) ∧
        (classify h obs = none ↔ obs.1 < h ∧ obs.2 = false) ∧
        (classify h obs = some true → T ≤ h) ∧
        (classify h obs = some false → h < T) ∧
        (classify h obs = none →
          ∃ tYes tNo : ℝ, 0 ≤ tYes ∧ 0 ≤ tNo ∧
            censoredObsMap (tYes, C) = obs ∧ censoredObsMap (tNo, C) = obs ∧
            tYes ≤ h ∧ h < tNo) } :=
  ⟨fun h obs => if obs.2 then (if obs.1 ≤ h then some true else some false)
      else (if obs.1 < h then none else some false), by
    intro h T C hh _ _
    have hobs : ∀ t : ℝ, censoredObsMap (t, C) = (min t C, decide (t ≤ C)) := fun t => rfl
    simp only [hobs]
    rcases le_or_gt T C with hTC | hCT
    · have hmin : min T C = T := min_eq_left hTC
      simp only [hmin, hTC, decide_true]
      by_cases hTh : T ≤ h
      · simp [hTh]
      · simp [hTh, lt_of_not_ge hTh]
    · have hmin : min T C = C := min_eq_right hCT.le
      have hnot : ¬ T ≤ C := not_le.mpr hCT
      simp only [hmin, hnot, decide_false]
      by_cases hCh : C < h
      · refine ⟨by simp [hCh], by simp [hCh, not_lt_of_gt hCh, ne_of_lt hCh], by simp [hCh],
          by simp [hCh], by simp [hCh], ?_⟩
        intro _
        refine ⟨h, h + 1, hh, by linarith, ?_, ?_, le_rfl, by linarith⟩
        · simp [min_eq_right hCh.le, not_le.mpr hCh]
        · have hC1 : C < h + 1 := by linarith
          simp [min_eq_right hC1.le, not_le.mpr hC1]
      · have hhC : h ≤ C := not_lt.mp hCh
        refine ⟨by simp [hCh], ?_, by simp [hCh], by simp [hCh],
          fun _ => lt_of_le_of_lt hhC hCT, by simp [hCh]⟩
        rcases hhC.lt_or_eq with hlt | heq
        · simp [hCh, hlt]
        · subst heq
          simp⟩

end WantedExt.Biology.FixedHorizonEventStatusWanted
