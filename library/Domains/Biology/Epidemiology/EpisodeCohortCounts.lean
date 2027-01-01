/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.FixedHorizonEventStatus
public import Mathlib.Data.Fintype.Card

/-!
# Counts for a cohort of episodes with incomplete outcomes

A finite cohort of eligible episodes has one binary endpoint per episode, known only for the
episodes whose outcome was recorded. The counts of eligible episodes, known statuses and known
events give the coverage and the recorded event proportion, which can differ from the event
proportion among all episodes.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.EpisodeCohortCounts

open WantedExt.Biology.FixedHorizonEventStatusWanted

/-- **Eligible, recorded and event counts for an episode cohort.** Fix one period, a nonempty
finite set `E` of eligible episodes and, for each episode, a binary endpoint `event i` at the fixed
horizon `h`. The follow-up record `obs i` (an observed time and an event flag) gives the status
`fixedHorizonEventStatus.1 h (obs i)`: known positive (`some true`), known negative (`some false`)
or unknown (`none`). Known statuses are assumed to be correct.

The value is `((N, r, e), (coverage, recordedProportion, proportion))`, where:
* `N` is the number of eligible episodes, `r` the number whose status is known and `e` the number
  with a known positive status, so that `0 < N` and `0 ≤ e ≤ r ≤ N`;
* `coverage` is `r / N`;
* `recordedProportion` is the recorded event proportion `e / r`, defined only when `0 < r`; it is
  `none` when no status is known;
* `proportion` is the event proportion among all episodes: the number of true events divided by
  `N`, whether or not they were recorded.

Each episode counts once, and an unknown status is not a known negative. The assumption that known
statuses are correct gives `e` its meaning as a number of events; no clause below needs it.

Sources: Institute for Healthcare Improvement, *Measuring for Improvement*, Lesson 1, "Measurement
Fundamentals", on specifying a measure, its collection plan and baseline; J. L. Horowitz and
C. F. Manski, *Nonparametric Analysis of Randomized Experiments With Missing Covariate and Outcome
Data*, https://doi.org/10.1080/01621459.2000.10473902, §2.1, for the binary response and outcome
distinction, here with one fixed cohort and no covariates. -/
noncomputable def cohortCounts {E : Type*} [Fintype E] [Nonempty E] (h : ℝ) (obs : E → ℝ × Bool)
    (event : E → Bool)
    (_hcorrect : ∀ i b, fixedHorizonEventStatus.1 h (obs i) = some b → event i = b) :
    { c : (ℕ × ℕ × ℕ) × (ℝ × Option ℝ × ℝ) //
      let status : E → Option Bool := fun i => fixedHorizonEventStatus.1 h (obs i)
      let ((N, r, e), (coverage, recordedProportion, proportion)) := c
      N = Fintype.card E ∧
      r = Fintype.card {i // status i ≠ none} ∧
      e = Fintype.card {i // status i = some true} ∧
      0 < N ∧ e ≤ r ∧ r ≤ N ∧
      coverage = r / N ∧
      recordedProportion = (if 0 < r then some ((e : ℝ) / r) else none) ∧
      proportion = Fintype.card {i // event i = true} / N } :=
  let status : E → Option Bool := fun i => fixedHorizonEventStatus.1 h (obs i)
  let N := Fintype.card E
  let r := Fintype.card {i // status i ≠ none}
  let e := Fintype.card {i // status i = some true}
  ⟨((N, r, e), (r / N, if 0 < r then some ((e : ℝ) / r) else none,
      Fintype.card {i // event i = true} / N)),
    rfl, rfl, rfl, Fintype.card_pos,
    Fintype.card_subtype_mono _ _ fun i (hi : status i = some true) => by simp [hi],
    Fintype.card_subtype_le _, rfl, rfl, rfl⟩

end Domains.Biology.Epidemiology.EpisodeCohortCounts
