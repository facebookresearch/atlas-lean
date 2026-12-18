/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MPMOpenShopThreeMachinesDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopThreeMachines

open MPMFlowShopThreeMachines (MPMFlowShopInstance WellFormed MPMWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MPMFlowShopInstance) :
    mpmOpenShopThreeMachinesDec (bitEncode i) = true ↔
      WellFormed i ∧ MPMOpenShopThreeMachinesFeasible i := by
  simp [mpmOpenShopThreeMachinesDec, bitDecode_bitEncode]

/-- A job completes no earlier than the end of any of its operations. -/
private theorem le_completion {n r : ℕ} (p σ : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    σ j s + p j s ≤ completionTime p σ j :=
  Finset.le_sup (f := fun s => σ j s + p j s) (Finset.mem_univ s)

/-- One job of length `2` on machine `0` completes at `2`: accepted with `K = 2`. -/
example : mpmOpenShopThreeMachinesDec (bitEncode (((1, [[2]], 2), [[0]]) : MPMFlowShopInstance)) =
    true := by
  have hw : WellFormed (((1, [[2]], 2), [[0]]) : MPMFlowShopInstance) := by
    unfold WellFormed MPMWellFormed FlowShopScheduling.WellFormed; decide
  have hf : MPMOpenShopThreeMachinesFeasible ((1, [[2]], 2), [[0]]) :=
    ⟨fun _ _ => 0, fun _ _ => 0, by unfold IsMPMOpenShopSchedule; decide,
      by unfold completionTime; decide⟩
  simp [mpmOpenShopThreeMachinesDec, bitDecode_bitEncode, hw, hf]

/-- The two unit operations of one job may not overlap, even on different machines: the job
needs `2 > 1` time units. -/
private theorem job_ops_infeasible :
    ¬ MPMOpenShopThreeMachinesFeasible ((2, [[1, 1]], 1), [[0], [1]]) := by
  rintro ⟨σ, a, ⟨-, hjob, -⟩, h⟩
  have c0 := (le_completion _ σ ⟨0, by decide⟩ ⟨0, by decide⟩).trans (h ⟨0, by decide⟩)
  have c1 := (le_completion _ σ ⟨0, by decide⟩ ⟨1, by decide⟩).trans (h ⟨0, by decide⟩)
  have hd := hjob ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  simp at c0 c1 hd
  omega

/-- The decision problem rejects the well-formed two-stage job with `K = 1`. -/
example : WellFormed (((2, [[1, 1]], 1), [[0], [1]]) : MPMFlowShopInstance) ∧
    mpmOpenShopThreeMachinesDec
      (bitEncode (((2, [[1, 1]], 1), [[0], [1]]) : MPMFlowShopInstance)) = false :=
  ⟨by unfold WellFormed MPMWellFormed FlowShopScheduling.WellFormed; decide,
    by simp [mpmOpenShopThreeMachinesDec, bitDecode_bitEncode, job_ops_infeasible]⟩

/-- In an open shop the stages may run in either order: stage `1` first, then stage `0`. -/
example : MPMOpenShopThreeMachinesFeasible ((2, [[1, 1]], 2), [[0], [1]]) :=
  ⟨![![1, 0]], ![![0, 1]], by unfold IsMPMOpenShopSchedule; decide,
    by unfold completionTime; decide⟩

/-- Machine `3` is outside `0, 1, 2`: malformed, although the job can use machine `0`. -/
example : MPMOpenShopThreeMachinesFeasible ((1, [[2]], 2), [[0, 3]]) ∧
    ¬ WellFormed (((1, [[2]], 2), [[0, 3]]) : MPMFlowShopInstance) := by
  refine ⟨⟨fun _ _ => 0, fun _ _ => 0, by unfold IsMPMOpenShopSchedule; decide,
    by unfold completionTime; decide⟩, ?_⟩
  unfold WellFormed MPMWellFormed FlowShopScheduling.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : mpmOpenShopThreeMachinesDec [true] = false := by
  have h : bitDecode (α := MPMFlowShopInstance) [true] = none := rfl
  simp [mpmOpenShopThreeMachinesDec, h]

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopThreeMachines
