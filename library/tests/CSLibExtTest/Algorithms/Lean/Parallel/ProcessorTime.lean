/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.ProcessorTime
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Processor time examples
-/

open MeasureTheory Set
open Cslib.Scheduling.RealTime

namespace Cslib.Algorithms.Lean.Parallel

-- The first processor runs consecutive tasks during [0, 1) and [1, 3).
-- The second works throughout [0, 3), and the unused third supplies all three idle units.
example :
    let s := ![(0 : ℝ), 1, 0]
    let p := ![(1 : ℝ), 2, 3]
    let cpu := ![(0 : Fin 3), 0, 1]
    let busy (i : Fin 3) := ⋃ u ∈ Finset.univ.filter (fun u => cpu u = i), Ico (s u) (s u + p u)
    ∑ i, processorIdleTime 3 (busy i) = 3 := by
  intro s p cpu busy
  have h := (processor_time_accounting s p cpu
    (by intro u; fin_cases u <;> norm_num [s])
    (by intro u; fin_cases u <;> norm_num [p])
    (by
      intro u v hne hs
      fin_cases u <;> fin_cases v <;> norm_num [s, p, cpu, Ico_disjoint_Ico] at *)).1
  have finish : Finset.univ.sup' Finset.univ_nonempty (fun u => s u + p u) = 3 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro u _
      fin_cases u <;> norm_num [s, p]
    · exact le_trans (show (3 : ℝ) ≤ s 2 + p 2 by norm_num [s, p])
        (Finset.le_sup' (fun u => s u + p u) (Finset.mem_univ 2))
  rw [finish] at h
  change (3 : ℕ) * (3 : ℝ) = (∑ u, p u) + ∑ i, processorIdleTime 3 (busy i) at h
  rw [← sub_eq_iff_eq_add', show (∑ u, p u) = 6 by norm_num [p, Fin.sum_univ_succ]] at h
  norm_num at h
  exact h.symm

-- A task with zero duration at time 5 still sets the closing time.
example : processorIdleTime 5 (Ico 5 5) = 5 := by
  have h := (processor_time_accounting (fun _ : Fin 1 => 5) (fun _ => 0)
    (fun _ => (0 : Fin 1)) (by intro; norm_num) (by simp) (by simp)).1
  simpa using h.symm

-- All tasks can finish at zero. The interval decomposition has zero total length.
example : ∃ F : Finset (Set ℝ), (F : Set (Set ℝ)).PairwiseDisjoint id ∧
    ⋃₀ (F : Set (Set ℝ)) = ∅ ∧ ∑ S ∈ F, volume.real S = 0 := by
  obtain ⟨F, hd, _, hc, hv⟩ := (processor_time_accounting (fun _ : Fin 1 => 0)
    (fun _ => 0) (fun _ => (0 : Fin 1)) (by simp) (by simp) (by simp)).2 0
  exact ⟨F, hd, by simpa using hc.symm, by simpa [processorIdleTime] using hv.symm⟩

-- No jobs means no service.
example : processorIdleTime 2 ∅ = 2 := by
  let : MeasurableSpace (Option (Fin 0)) := ⊤
  let σ : JobSchedule (n := 0) Fin.elim0 :=
    { assign := fun _ => none
      measurable_assign := measurable_const.nullMeasurable
      released := by simp }
  simpa [σ] using processorIdleTime_eq_sub_sum_service σ 2

end Cslib.Algorithms.Lean.Parallel
