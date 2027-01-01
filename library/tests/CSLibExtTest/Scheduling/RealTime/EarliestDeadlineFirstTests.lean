/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.RealTime.EarliestDeadlineFirst
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Examples of earliest-deadline-first schedules

With no jobs every schedule is earliest-deadline-first. For one job released at `0` with one unit
of work, running it on `[0, 1)` is earliest-deadline-first, while never running it is not: the
job stays active at every nonnegative time while the processor idles.
-/

open MeasureTheory Set Cslib.Scheduling.RealTime
open scoped NNReal

namespace EarliestDeadlineFirstTests

-- With no jobs, every schedule is earliest-deadline-first.
example (jobs : Fin 0 → Job) (σ : JobSchedule jobs) : σ.IsEDF :=
  Filter.Eventually.of_forall fun _ _ ⟨j, _⟩ => j.elim0

/-- A job released at `0` that needs one unit of work by its deadline `2`. -/
private noncomputable def unitJob : Job :=
  ⟨0, 1, 2, by change (0 : ℝ) ≤ 2; norm_num⟩

/-- Run the job on `[0, 1)` and idle at every other time. -/
private noncomputable def runFirst : JobSchedule (fun _ : Fin 1 ↦ unitJob) := by
  classical
  letI : MeasurableSpace (Option (Fin 1)) := ⊤
  exact {
    assign := fun t ↦ if t ∈ Ico (0 : ℝ) 1 then some 0 else none
    measurable_assign := (measurable_const.ite measurableSet_Ico measurable_const).nullMeasurable
    released := by
      intro t j hj
      split at hj
      · exact (show (0 : ℝ) ≤ t from (‹t ∈ Ico (0 : ℝ) 1›).1)
      · contradiction }

private theorem runFirst_service (t : ℝ≥0) : runFirst.service 0 t = min (t : ℝ) 1 := by
  classical
  unfold JobSchedule.service
  have hset : Ico 0 (t : ℝ) ∩ runFirst.assign ⁻¹' {some 0} = Ico 0 (min (t : ℝ) 1) := by
    ext x
    by_cases hx : x ∈ Ico (0 : ℝ) 1 <;> simp_all [runFirst, lt_min_iff]
  rw [hset, Real.volume_real_Ico]
  simp

-- Running the job until it completes is earliest-deadline-first.
example : runFirst.IsEDF := by
  refine Filter.Eventually.of_forall fun t ht ⟨j, hj⟩ => ⟨0, ?_, ?_, fun k _ => le_rfl⟩
  · have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have hlt := ((runFirst.active_iff 0).1 hj).2
    have hs := runFirst_service t.toNNReal
    rw [Real.coe_toNNReal t ht] at hs
    have h2 : min t 1 < (1 : ℝ) := by
      rw [← hs]
      simpa [unitJob] using hlt
    have ht1 : t < 1 := (min_lt_iff.1 h2).resolve_right (lt_irrefl 1)
    simp [runFirst, ht, ht1]
  · have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    exact hj

/-- Never run the job. -/
private def neverRun : JobSchedule (fun _ : Fin 1 ↦ unitJob) where
  assign _ := none
  measurable_assign := by
    let _ : MeasurableSpace (Option (Fin 1)) := ⊤
    exact measurable_const.nullMeasurable
  released := by simp

-- Idling while the job is active is not earliest-deadline-first.
example : ¬neverRun.IsEDF := by
  intro h
  rw [JobSchedule.IsEDF, ae_iff] at h
  have hact : ∀ t : ℝ, neverRun.Active 0 t.toNNReal := by
    intro t
    rw [neverRun.active_iff]
    refine ⟨by simp [unitJob], ?_⟩
    simp [JobSchedule.service, neverRun, unitJob]
  have hsub : Ici (0 : ℝ) ⊆ {t | ¬(0 ≤ t → (∃ j, neverRun.Active j t.toNNReal) →
      ∃ j, neverRun.assign t = some j ∧ neverRun.Active j t.toNNReal ∧
        ∀ k, neverRun.Active k t.toNNReal → unitJob.deadline ≤ unitJob.deadline)} := by
    intro t ht hP
    obtain ⟨j, hj, -⟩ := hP ht ⟨0, hact t⟩
    simp [neverRun] at hj
  have h0 := measure_mono_null hsub h
  simp at h0

end EarliestDeadlineFirstTests
