/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.IdleCoveringChain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Idle coverage at a fractional handoff -/

namespace Cslib.Algorithms.Lean.Parallel

open Finset PrecedenceSchedule

private noncomputable def starts : Fin 2 → ℝ := ![0, 1 / 2]
private noncomputable def duration (_ : Fin 2) : ℝ := 1 / 2
private def cpu (_ : Fin 2) : Fin 2 := 0

-- Job 1 has priority, but at zero its predecessor 0 has not finished.
private theorem fixed : FollowsPriorityList [1, 0] (· < ·) duration starts cpu := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro v
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr ⟨by norm_num [starts], 0, by norm_num [starts, duration]⟩
  · intro t he
    have hfr : List.finRange 2 = [0, 1] := by decide
    rcases he with rfl | ⟨_, u, rfl⟩
    · norm_num [hfr, List.filter_cons, Fin.forall_fin_two, Fin.exists_fin_two,
        starts, duration, cpu]
    · fin_cases u <;> norm_num [hfr, List.filter_cons, Fin.forall_fin_two, Fin.exists_fin_two,
        starts, duration, cpu]

-- Processor 1 is always idle. Coverage at 0 and 1/2 forces both jobs into the chain.
example : ∃ c : Finset (Fin 2), IsChain (· < ·) (c : Set (Fin 2)) ∧ 0 ∈ c ∧ 1 ∈ c := by
  have hp (u) : 0 < duration u := by norm_num [duration]
  obtain ⟨c, _, _, hc, cover⟩ := fixed.exists_idle_covering_chain (by decide) hp
  have hmax := le_sup' (s := univ) (fun u => starts u + duration u) (mem_univ (1 : Fin 2))
  have idle (t : ℝ) : ¬ ∃ u, cpu u = 1 ∧ t ∈ Set.Ico (starts u) (starts u + duration u) := by
    simp [cpu]
  refine ⟨c, hc, ?_, ?_⟩
  · obtain ⟨u, hu, ht⟩ := cover 0 ⟨le_rfl, lt_of_lt_of_le (by norm_num [starts, duration]) hmax⟩
      1 (idle 0)
    fin_cases u
    · exact hu
    · norm_num [starts] at ht
  · have hlt : (1 / 2 : ℝ) < starts 1 + duration 1 := by norm_num [starts, duration]
    obtain ⟨u, hu, ht⟩ := cover (1 / 2) ⟨by norm_num, hlt.trans_le hmax⟩ 1 (idle _)
    fin_cases u
    · norm_num [starts, duration] at ht
    · exact hu

-- Removing the precedence constraint makes task 1 ready at zero, ahead of task 0.
example : EventFull (fun _ _ => False) duration starts (fun _ => (0 : Fin 1)) ∧
    ¬ FollowsPriorityList [1, 0] (fun _ _ => False) duration starts (fun _ => (0 : Fin 1)) := by
  constructor
  · intro t he v hv _ i
    have ht : 0 ≤ t := he.elim (fun h => h.ge) fun h => h.1.le
    refine ⟨0, Subsingleton.elim _ _, ht, ?_⟩
    fin_cases v
    · exact (hv.not_ge ht).elim
    · simpa [starts, duration] using hv
  · rintro ⟨_, _, _, assign⟩
    have pair := assign 0 (Or.inl rfl) 0 0
    have hfr : List.finRange 1 = [0] := by decide
    norm_num [hfr, List.filter_cons, Fin.exists_fin_two, starts, duration] at pair

-- Starting the only task on processor 1 leaves the lower index 0 unused.
example : EventFull (fun _ _ : Fin 1 => False) (fun _ => 1) (fun _ => 0) (fun _ => (1 : Fin 2)) ∧
    ¬ FollowsPriorityList [0] (fun _ _ : Fin 1 => False) (fun _ => 1) (fun _ => 0)
      (fun _ => (1 : Fin 2)) := by
  constructor
  · intro t he v hv
    exact (hv.not_ge (he.elim (fun h => h.ge) fun h => h.1.le)).elim
  · rintro ⟨_, _, _, assign⟩
    have pair := assign 0 (Or.inl rfl) 0 0
    have hfr : List.finRange 2 = [0, 1] := by decide
    norm_num [hfr, List.filter_cons] at pair

-- With no predecessors, delaying both jobs leaves a ready job and a free processor at zero.
example : ¬EventFull (fun _ _ => False) duration (fun _ => 1) cpu := by
  intro h
  obtain ⟨u, hu, _⟩ := h 0 (Or.inl rfl) 0 zero_lt_one (by simp) 1
  simp [cpu] at hu

end Cslib.Algorithms.Lean.Parallel
