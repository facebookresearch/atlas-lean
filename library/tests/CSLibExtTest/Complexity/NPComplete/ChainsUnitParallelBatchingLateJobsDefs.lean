/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobsDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobs

open MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains
  (TardyTasksUnitChainsInstance Task deadline Prec ImmediatePredecessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Three unit jobs in the chain `0 → 1 → 2` (the order lists the implied pair `0 → 2` too),
due dates `d`, at most one late job, and batch capacity `b`. -/
private abbrev chain (d : List ℕ) (b : ℕ) : ChainsUnitParallelBatchingLateJobsInstance :=
  ((d, [(0, 1), (1, 2), (0, 2)], 1), b)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : ChainsUnitParallelBatchingLateJobsInstance) :
    chainsUnitParallelBatchingLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ ChainsUnitParallelBatchingLateJobsFeasible i := by
  simp [chainsUnitParallelBatchingLateJobsDec, bitDecode_bitEncode]

/-- The chain with due dates `[1, 2, 3]` or `[1, 1, 1]` and capacity `1` is well formed. -/
private theorem chain_wellFormed (d : List ℕ) (hd : d = [1, 2, 3] ∨ d = [1, 1, 1]) :
    WellFormed (chain d 1) := by
  rcases hd with rfl | rfl <;>
  · refine ⟨⟨by decide, by decide, by decide, by decide, { irrefl := ?_, trans := ?_ }, ?_,
      ?_⟩, by decide, by decide⟩
    · unfold Prec; decide
    · unfold Prec; decide
    · unfold ImmediatePredecessor Prec; decide
    · unfold ImmediatePredecessor Prec; decide

/-- One job per batch, at times `0`, `1`, `2`: every job meets its due date. -/
private theorem chain_feasible :
    ChainsUnitParallelBatchingLateJobsFeasible (chain [1, 2, 3] 1) := by
  refine ⟨fun t => t.1, fun u => ?_, by unfold Prec; decide, by decide⟩
  by_cases hu : u < 3
  · interval_cases u <;> decide
  · rw [Finset.filter_false_of_mem fun t _ => by
      have ht : t.1 < 3 := t.2; dsimp only; omega]
    simp

/-- With all due dates `1`, the chain starts job `1` at `1` or later and job `2` at `2` or later,
so two jobs are late. -/
private theorem chain_infeasible :
    ¬ ChainsUnitParallelBatchingLateJobsFeasible (chain [1, 1, 1] 1) := by
  rintro ⟨σ, -, hprec, hlate⟩
  have h01 := hprec 0 1 (by unfold Prec; decide)
  have h12 := hprec 1 2 (by unfold Prec; decide)
  have hsub : ({1, 2} : Finset (Task (chain [1, 1, 1] 1).1)) ⊆
      Finset.univ.filter fun t => deadline (chain [1, 1, 1] 1).1 t < σ t + 1 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ht with rfl | rfl
    · change 1 < σ 1 + 1; omega
    · change 1 < σ 2 + 1; omega
  have := Finset.card_le_card hsub
  rw [Finset.card_pair (by decide)] at this
  change _ ≤ 1 at hlate
  omega

/-- Capacity `1` forbids two jobs in one batch, even unrelated ones. -/
example : ¬ ∀ u, (Finset.univ.filter fun t : Fin 2 => (fun _ => 0) t = u).card ≤ 1 :=
  fun h => absurd (h 0) (by decide)

/-- The decision problem accepts the encoding of the chain with due dates `[1, 2, 3]`. -/
example : chainsUnitParallelBatchingLateJobsDec (bitEncode (chain [1, 2, 3] 1)) = true := by
  simp [chainsUnitParallelBatchingLateJobsDec, bitDecode_bitEncode,
    chain_wellFormed [1, 2, 3] (by decide), chain_feasible]

/-- It rejects the encoding of the well-formed chain with due dates `[1, 1, 1]`. -/
example : WellFormed (chain [1, 1, 1] 1) ∧
    chainsUnitParallelBatchingLateJobsDec (bitEncode (chain [1, 1, 1] 1)) = false :=
  ⟨chain_wellFormed [1, 1, 1] (by decide), by
    simp [chainsUnitParallelBatchingLateJobsDec, bitDecode_bitEncode, chain_infeasible]⟩

/-- Malformed but feasible: capacity `3` is not below the number of jobs; the schedule above
still works, and the decision problem rejects the instance only through `WellFormed`. -/
example : ChainsUnitParallelBatchingLateJobsFeasible (chain [1, 2, 3] 3) ∧
    chainsUnitParallelBatchingLateJobsDec (bitEncode (chain [1, 2, 3] 3)) = false := by
  have hw : ¬ WellFormed (chain [1, 2, 3] 3) := fun h => absurd h.2.2 (by decide)
  obtain ⟨σ, hcap, hprec, hlate⟩ := chain_feasible
  refine ⟨⟨σ, fun u => (hcap u).trans (by decide), hprec, hlate⟩, ?_⟩
  simp [chainsUnitParallelBatchingLateJobsDec, bitDecode_bitEncode, hw]

/-- Malformed: capacity `0`, a due date `0`, or the chain without its implied pair `0 → 2` (not
transitive). -/
example : ¬ WellFormed (chain [1, 2, 3] 0) ∧ ¬ WellFormed (chain [0, 2, 3] 1) ∧
    ¬ WellFormed ((([1, 2, 3], [(0, 1), (1, 2)], 1), 1) :
      ChainsUnitParallelBatchingLateJobsInstance) := by
  refine ⟨fun h => absurd h.2.1 (by decide), fun h => absurd (h.1.1 0 (by decide)) (by decide),
    fun h => ?_⟩
  have := h.1.2.2.2.2.1.trans (a := ⟨0, by decide⟩) (b := ⟨1, by decide⟩) (c := ⟨2, by decide⟩)
    (by unfold Prec; decide) (by unfold Prec; decide)
  exact absurd this (by unfold Prec; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : chainsUnitParallelBatchingLateJobsDec [true] = false := by
  have h : bitDecode (α := ChainsUnitParallelBatchingLateJobsInstance) [true] = none := rfl
  simp [chainsUnitParallelBatchingLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobs
