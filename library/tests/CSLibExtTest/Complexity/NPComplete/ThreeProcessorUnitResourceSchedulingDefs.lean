/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitResourceSchedulingDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitResourceScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open ResourceConstrainedScheduling (ResourceConstrainedSchedulingInstance)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ResourceConstrainedSchedulingInstance) :
    threeProcessorUnitResourceSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ ResourceConstrainedScheduling.ResourceConstrainedSchedulingFeasible i := by
  simp [threeProcessorUnitResourceSchedulingDec, bitDecode_bitEncode]

open ResourceConstrainedScheduling (ResourceConstrainedSchedulingInstance Task req bound running
  ResourceConstrainedSchedulingFeasible)

/-- Short name for the instance type. -/
private abbrev Inst : Type := ResourceConstrainedScheduling.ResourceConstrainedSchedulingInstance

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

/-- Three processors, one resource of size `1`, tasks needing `1`, `0` and `0`, deadline `1`. -/
private abbrev yes : Inst := (3, 1, [1], [[1], [0], [0]], 1)

/-- Three processors, one resource of size `1`, two tasks each needing `1`, deadline `1`. -/
private abbrev no : Inst := (3, 1, [1], [[1], [1]], 1)

/-- All three tasks at time `0`: three processors, resource use `1`. -/
private theorem yes_feasible : ResourceConstrainedSchedulingFeasible yes :=
  feasible_of _ (fun _ => 0) (by decide) (by decide)

/-- The decision problem accepts `yes`. -/
example : threeProcessorUnitResourceSchedulingDec (bitEncode yes) = true := by
  have hw : WellFormed yes :=
    ⟨by unfold ResourceConstrainedScheduling.WellFormed; decide, rfl, by decide⟩
  simp [threeProcessorUnitResourceSchedulingDec, bitDecode_bitEncode, hw, yes_feasible]

/-- With deadline `1` both tasks run at time `0` and need `2` of the resource of size `1`. -/
private theorem no_infeasible : ¬ ResourceConstrainedSchedulingFeasible no := by
  rintro ⟨σ, hD, -, hres⟩
  have h := hres 0 0 (by decide)
  rw [all_at_zero no rfl σ hD] at h
  revert h
  decide

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ threeProcessorUnitResourceSchedulingDec (bitEncode no) = false := by
  refine ⟨⟨by unfold ResourceConstrainedScheduling.WellFormed; decide, rfl, by decide⟩, ?_⟩
  simp [threeProcessorUnitResourceSchedulingDec, bitDecode_bitEncode, no_infeasible]

/-- A resource of size `2` is not a unit resource: the instance is feasible and a well-formed
RESOURCE CONSTRAINED SCHEDULING instance, but rejected. -/
example : ResourceConstrainedScheduling.WellFormed ((3, 1, [2], [[1], [1]], 1) : Inst) ∧
    ResourceConstrainedSchedulingFeasible ((3, 1, [2], [[1], [1]], 1) : Inst) ∧
    threeProcessorUnitResourceSchedulingDec (bitEncode ((3, 1, [2], [[1], [1]], 1) : Inst)) =
      false := by
  have hw : ¬ WellFormed ((3, 1, [2], [[1], [1]], 1) : Inst) := fun h => absurd h.2.2 (by decide)
  refine ⟨by unfold ResourceConstrainedScheduling.WellFormed; decide,
    feasible_of _ (fun _ => 0) (by decide) (by decide), ?_⟩
  simp [threeProcessorUnitResourceSchedulingDec, bitDecode_bitEncode, hw]

/-- Two processors are not three. -/
example : ¬ WellFormed ((2, 1, [1], [[1]], 1) : Inst) := fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeProcessorUnitResourceSchedulingDec [true] = false := by
  have h : bitDecode (α := ResourceConstrainedSchedulingInstance) [true] = none := rfl
  simp [threeProcessorUnitResourceSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitResourceScheduling
