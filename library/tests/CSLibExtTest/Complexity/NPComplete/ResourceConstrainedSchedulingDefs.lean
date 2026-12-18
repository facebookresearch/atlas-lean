/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ResourceConstrainedSchedulingInstance) :
    resourceConstrainedSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ ResourceConstrainedSchedulingFeasible i := by
  simp [resourceConstrainedSchedulingDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := ResourceConstrainedSchedulingInstance

/-- If every task ends by the deadline and the processor and resource limits hold at each time
before it, the schedule is feasible: nothing runs later. -/
private theorem feasible_of (i : Inst) (σ : Task i → ℕ) (hD : ∀ t, σ t + 1 ≤ i.2.2.2.2)
    (hsmall : ∀ u < i.2.2.2.2, (running i σ u).card ≤ i.1 ∧
      ∀ k < i.2.1, ∑ t ∈ running i σ u, req i t k ≤ bound i k) :
    ResourceConstrainedSchedulingFeasible i := by
  have hempty : ∀ u, ¬ u < i.2.2.2.2 → running i σ u = ∅ := fun u hu =>
    Finset.filter_eq_empty_iff.2 fun t _ h => by have := hD t; omega
  refine ⟨σ, hD, fun u => ?_, fun u k hk => ?_⟩
  · by_cases hu : u < i.2.2.2.2
    · exact (hsmall u hu).1
    · simp [hempty u hu]
  · by_cases hu : u < i.2.2.2.2
    · exact (hsmall u hu).2 k hk
    · simp [hempty u hu]

/-- With deadline `1` every task runs at time `0`. -/
private theorem all_at_zero (i : Inst) (hD : i.2.2.2.2 = 1) (σ : Task i → ℕ)
    (h : ∀ t, σ t + 1 ≤ i.2.2.2.2) : running i σ 0 = Finset.univ := by
  ext t
  have := h t
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  omega

/-- One processor, one resource of size `1`, two unit tasks each needing `1`, deadline `2`. -/
private abbrev yes : Inst := (1, 1, [1], [[1], [1]], 2)

/-- The same with deadline `1`. -/
private abbrev late : Inst := (1, 1, [1], [[1], [1]], 1)

/-- Two processors, the same tasks, deadline `1`. -/
private abbrev short : Inst := (2, 1, [1], [[1], [1]], 1)

/-- `req` reads a missing resource or task as needing `0`. -/
example : req yes 0 5 = 0 ∧ bound yes 5 = 0 := by decide

/-- Tasks at times `0` and `1`. -/
private theorem yes_feasible : ResourceConstrainedSchedulingFeasible yes :=
  feasible_of _ (fun t => t) (by decide) (by decide)

/-- The decision problem accepts `yes`. -/
example : resourceConstrainedSchedulingDec (bitEncode yes) = true := by
  have hw : WellFormed yes := by unfold WellFormed; decide
  simp [resourceConstrainedSchedulingDec, bitDecode_bitEncode, hw, yes_feasible]

/-- With deadline `1` both tasks run at time `0`, but there is one processor. -/
private theorem late_infeasible : ¬ ResourceConstrainedSchedulingFeasible late := by
  rintro ⟨σ, hD, hcap, -⟩
  have h := hcap 0
  rw [all_at_zero late rfl σ hD] at h
  revert h
  decide

/-- It rejects the well-formed instance `late`. -/
example : WellFormed late ∧ resourceConstrainedSchedulingDec (bitEncode late) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [resourceConstrainedSchedulingDec, bitDecode_bitEncode, late_infeasible]

/-- With two processors both tasks fit at time `0`, but together they need `2` of the resource
of size `1`. -/
private theorem short_infeasible : ¬ ResourceConstrainedSchedulingFeasible short := by
  rintro ⟨σ, hD, -, hres⟩
  have h := hres 0 0 (by decide)
  rw [all_at_zero short rfl σ hD] at h
  revert h
  decide

/-- It rejects the well-formed instance `short`. -/
example : WellFormed short ∧ resourceConstrainedSchedulingDec (bitEncode short) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [resourceConstrainedSchedulingDec, bitDecode_bitEncode, short_infeasible]

/-- A row with an extra requirement for a resource that does not exist: the instance is feasible
(only resource `0` is checked), but malformed. -/
example : ResourceConstrainedSchedulingFeasible ((1, 1, [1], [[1, 7]], 1) : Inst) ∧
    ¬ WellFormed ((1, 1, [1], [[1, 7]], 1) : Inst) := by
  refine ⟨feasible_of _ (fun _ => 0) (by decide) (by decide), ?_⟩
  unfold WellFormed; decide

/-- Malformed: no processors, no resources, a bound `0`, a requirement above its bound, or the
deadline `0`. -/
example : ¬ WellFormed ((0, 1, [1], [[1]], 1) : Inst) ∧ ¬ WellFormed ((1, 0, [], [[]], 1) : Inst) ∧
    ¬ WellFormed ((1, 1, [0], [[0]], 1) : Inst) ∧ ¬ WellFormed ((1, 1, [1], [[2]], 1) : Inst) ∧
    ¬ WellFormed ((1, 1, [1], [[1]], 0) : Inst) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : resourceConstrainedSchedulingDec [true] = false := by
  have h : bitDecode (α := ResourceConstrainedSchedulingInstance) [true] = none := rfl
  simp [resourceConstrainedSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling
