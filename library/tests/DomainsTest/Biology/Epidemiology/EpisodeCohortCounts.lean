/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.EpisodeCohortCounts
import Mathlib.Tactic.NormNum

/-! # Tests for `Domains.Biology.Epidemiology.EpisodeCohortCounts` -/

namespace DomainsTest.Biology.Epidemiology.EpisodeCohortCounts

open Domains.Biology.Epidemiology.EpisodeCohortCounts
open WantedExt.Biology.FixedHorizonEventStatusWanted
open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime

/-- Right-censored follow-up gives correct known statuses for the endpoint `T i ≤ h`. -/
private theorem correct_of_censored {E : Type*} {h : ℝ} (hh : 0 ≤ h) {T C : E → ℝ}
    (hT : ∀ i, 0 ≤ T i) (hC : ∀ i, 0 ≤ C i) (i : E) (b : Bool)
    (hb : fixedHorizonEventStatus.1 h (censoredObsMap (T i, C i)) = some b) :
    decide (T i ≤ h) = b := by
  obtain ⟨-, -, -, hyes, hno, -⟩ := fixedHorizonEventStatus.2 h (T i) (C i) hh (hT i) (hC i)
  cases b
  · simpa using hno hb
  · simpa using hyes hb

/-- Ten episodes with horizon `5`: a recorded event, seven known negatives (follow-up to `9`) and
two unresolved episodes (follow-up to `1`), of which one has an unrecorded event. -/
private def obs (i : Fin 10) : ℝ × Bool :=
  if i.val < 1 then (3, true) else if i.val < 8 then (9, false) else (1, false)

private def event (i : Fin 10) : Bool := decide (i.val = 0 ∨ i.val = 9)

private theorem status_obs (i : Fin 10) : fixedHorizonEventStatus.1 5 (obs i) =
    if i.val < 1 then some true else if i.val < 8 then some false else none := by
  unfold obs
  split_ifs <;> norm_num [fixedHorizonEventStatus]

private theorem correct_obs (i : Fin 10) (b : Bool)
    (hb : fixedHorizonEventStatus.1 5 (obs i) = some b) : event i = b := by
  rw [status_obs] at hb
  revert i b
  decide

-- Ten eligible, eight known, one known event: coverage `4 / 5`, recorded proportion `1 / 8`. The
-- event proportion among all episodes is `1 / 5`, neither `1 / 8` nor `1 / 10`.
example : (cohortCounts 5 obs event correct_obs).1 = ((10, 8, 1), (4 / 5, some (1 / 8), 1 / 5)) := by
  have hr : Fintype.card {i // fixedHorizonEventStatus.1 5 (obs i) ≠ none} = 8 := by
    simp only [status_obs]
    decide
  have he : Fintype.card {i // fixedHorizonEventStatus.1 5 (obs i) = some true} = 1 := by
    simp only [status_obs]
    decide
  have ht : Fintype.card {i // event i = true} = 2 := by decide
  simp only [cohortCounts, hr, he, ht, Fintype.card_fin]
  norm_num

-- If no status is known, coverage is zero and the recorded event proportion is undefined.
example (event : Fin 3 → Bool) (hc) :
    (cohortCounts 5 (fun _ : Fin 3 => (1, false)) event hc).1.1 = (3, 0, 0) ∧
      (cohortCounts 5 (fun _ : Fin 3 => (1, false)) event hc).1.2.1 = 0 ∧
      (cohortCounts 5 (fun _ : Fin 3 => (1, false)) event hc).1.2.2.1 = none := by
  norm_num [cohortCounts, fixedHorizonEventStatus]

-- Under full recording the recorded and all-episode proportions agree. The first event is at the
-- horizon and ties with the end of follow-up, which counts as a known event.
example : (cohortCounts 5 (fun i : Fin 2 => censoredObsMap (![5, 7] i, ![5, 5] i))
    (fun i => decide ((![5, 7] : Fin 2 → ℝ) i ≤ 5))
    (correct_of_censored (by norm_num) (by simp [Fin.forall_fin_two])
      (by simp [Fin.forall_fin_two]))).1 = ((2, 2, 1), (1, some (1 / 2), 1 / 2)) := by
  have hs : ∀ i : Fin 2, fixedHorizonEventStatus.1 5 (censoredObsMap (![5, 7] i, ![5, 5] i)) =
      if i = 0 then some true else some false := by
    rw [Fin.forall_fin_two]
    constructor <;> norm_num [fixedHorizonEventStatus, censoredObsMap, obsTime]
  have hv : ∀ i : Fin 2, decide ((![5, 7] : Fin 2 → ℝ) i ≤ 5) = decide (i = 0) := by
    rw [Fin.forall_fin_two]
    constructor <;> norm_num
  have hr : Fintype.card {i : Fin 2 //
      fixedHorizonEventStatus.1 5 (censoredObsMap (![5, 7] i, ![5, 5] i)) ≠ none} = 2 := by
    simp only [hs]
    decide
  have he : Fintype.card {i : Fin 2 //
      fixedHorizonEventStatus.1 5 (censoredObsMap (![5, 7] i, ![5, 5] i)) = some true} = 1 := by
    simp only [hs]
    decide
  have ht : Fintype.card {i : Fin 2 // decide ((![5, 7] : Fin 2 → ℝ) i ≤ 5) = true} = 1 := by
    simp only [hv]
    decide
  simp only [cohortCounts, hr, he, ht, Fintype.card_fin]
  norm_num

end DomainsTest.Biology.Epidemiology.EpisodeCohortCounts
