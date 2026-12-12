/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsDefs

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TardyTasksUnitChainsInstance) :
    tardyTasksUnitChainsDec (bitEncode i) = true ↔
      WellFormed i ∧ TardyTasksUnitChainsFeasible i := by
  simp [tardyTasksUnitChainsDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := TardyTasksUnitChainsInstance

/-- Deadlines `1` and `2`, task `0` before task `1`, at most `1` tardy task. -/
private abbrev yes : Inst := ([1, 2], [(0, 1)], 1)

/-- Deadlines `1, 1, 1`, the chain `0 < 1 < 2` (listed with its transitive pair), at most `1`
tardy task. -/
private abbrev no : Inst := ([1, 1, 1], [(0, 1), (1, 2), (0, 2)], 1)

/-- Three tasks in the out-tree `0 < 1`, `0 < 2`, generous deadlines, bound `1`. -/
private abbrev tree : Inst := ([5, 5, 5], [(0, 1), (0, 2)], 1)

/-- The listed pair is a strict order. -/
private theorem yes_strict : IsStrictOrder (Task yes) (Prec yes) :=
  { irrefl := by unfold Prec; decide, trans := by unfold Prec; decide }

/-- The chain with its transitive pair is a strict order. -/
private theorem no_strict : IsStrictOrder (Task no) (Prec no) :=
  { irrefl := by unfold Prec; decide, trans := by unfold Prec; decide }

/-- `yes` is well formed: positive deadlines, `K = 1`, one chain. -/
private theorem yes_wellFormed : WellFormed yes :=
  ⟨by decide, by decide, by decide, by decide, yes_strict,
    by unfold ImmediatePredecessor Prec; decide, by unfold ImmediatePredecessor Prec; decide⟩

/-- Running the tasks at times `0` and `1` makes neither tardy. -/
private theorem yes_feasible : TardyTasksUnitChainsFeasible yes :=
  ⟨fun t => t, by unfold IsOneProcessorSchedule; decide, by unfold Prec; decide, by decide⟩

/-- The decision problem accepts `yes`. -/
example : tardyTasksUnitChainsDec (bitEncode yes) = true := by
  simp [tardyTasksUnitChainsDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- In the chain, task `1` starts at `1` or later and task `2` at `2` or later, so both miss the
deadline `1`: two tardy tasks. -/
private theorem no_infeasible : ¬ TardyTasksUnitChainsFeasible no := by
  rintro ⟨σ, -, hprec, hcard⟩
  have h01 := hprec 0 1 (by unfold Prec; decide)
  have h12 := hprec 1 2 (by unfold Prec; decide)
  have hsub : ({1, 2} : Finset (Task no)) ⊆
      Finset.univ.filter fun t => deadline no t < σ t + 1 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    have e : ∀ t, deadline no t = 1 := by decide
    rcases ht with rfl | rfl <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, e] <;>
      omega
  have := Finset.card_le_card hsub
  have h2 : ({1, 2} : Finset (Task no)).card = 2 := by decide
  have hK : no.2.2 = 1 := rfl
  omega

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ tardyTasksUnitChainsDec (bitEncode no) = false := by
  refine ⟨⟨by decide, by decide, by decide, by decide, no_strict,
    by unfold ImmediatePredecessor Prec; decide, by unfold ImmediatePredecessor Prec; decide⟩, ?_⟩
  simp [tardyTasksUnitChainsDec, bitDecode_bitEncode, no_infeasible]

/-- Task `0` has two immediate successors, so the order is not a set of chains: the instance is
feasible (times `0, 1, 2`, nothing tardy) but malformed. -/
example : TardyTasksUnitChainsFeasible tree ∧ ¬ WellFormed tree := by
  refine ⟨⟨fun t => t, by unfold IsOneProcessorSchedule; decide, by unfold Prec; decide,
    by decide⟩, fun h => ?_⟩
  have := h.2.2.2.2.2.2 0 1 2 (by unfold ImmediatePredecessor Prec; decide)
    (by unfold ImmediatePredecessor Prec; decide)
  exact absurd this (by decide)

/-- A bound above the number of tasks is malformed, although every schedule meets it. -/
example : TardyTasksUnitChainsFeasible (([1], [], 5) : Inst) ∧
    ¬ WellFormed (([1], [], 5) : Inst) :=
  ⟨⟨fun _ => 0, by unfold IsOneProcessorSchedule; decide, by unfold Prec; decide, by decide⟩,
    fun h => absurd h.2.2.1 (by decide)⟩

/-- A deadline `0` is malformed, although one tardy task is within the bound `1`. -/
example : TardyTasksUnitChainsFeasible (([0], [], 1) : Inst) ∧
    ¬ WellFormed (([0], [], 1) : Inst) :=
  ⟨⟨fun _ => 0, by unfold IsOneProcessorSchedule; decide, by unfold Prec; decide, by decide⟩,
    fun h => absurd h.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : tardyTasksUnitChainsDec [true] = false := by
  have h : bitDecode (α := TardyTasksUnitChainsInstance) [true] = none := rfl
  simp [tardyTasksUnitChainsDec, h]

end MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains
