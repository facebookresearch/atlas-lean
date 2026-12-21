/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsMultipurposeParallelTwoMachinesUnitChainsLateJobsMemNP

/-!
# Tests for two-machine unit-chain scheduling membership in NP

The tests extract the verifier and exercise bounded acceptance and rejection.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobs

private abbrev Instance := MultipurposeParallelTwoMachinesUnitChainsLateJobsInstance

-- The verifier is polynomial-time, and every well-formed feasible input has a bounded witness.
example : ∃ p : Polynomial ℕ, ∃ V : List Bool × List Bool → Bool,
    IsPolyTime V ∧ ∀ i : Instance, WellFormed i →
      MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i →
      ∃ w, w.length ≤ p.eval (bitEncode i).length ∧ V (bitEncode i, w) := by
  obtain ⟨p, V, hV, h⟩ := multipurposeParallelTwoMachinesUnitChainsLateJobs_mem_NP
  refine ⟨p, V, hV, fun i hw hf => (h (bitEncode i)).mp ?_⟩
  simp [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode, hw, hf]

-- An accepting bounded witness on any raw input certifies successful decoding and feasibility.
example : ∃ p : Polynomial ℕ, ∃ V : List Bool × List Bool → Bool,
    IsPolyTime V ∧ ∀ x w, w.length ≤ p.eval x.length → V (x, w) →
      ∃ i : Instance, bitDecode x = some i ∧ WellFormed i ∧
        MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i := by
  obtain ⟨p, V, hV, h⟩ := multipurposeParallelTwoMachinesUnitChainsLateJobs_mem_NP
  refine ⟨p, V, hV, fun x w hw hv => ?_⟩
  have ha := (h x).mpr ⟨w, hw, hv⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, hx] at ha
  | some i =>
    exact ⟨i, rfl, by simpa [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, hx] using ha⟩

private def malformed : Instance :=
  (((3, [[(1, [1])], [(1, [2])]], 1), [(0, 1)]), [1, 1])

-- A two-job chain with an invalid machine count has no accepting bounded certificate.
example : ∃ p : Polynomial ℕ, ∃ V : List Bool × List Bool → Bool,
    IsPolyTime V ∧ ∀ w, w.length ≤ p.eval (bitEncode malformed).length →
      V (bitEncode malformed, w) = false := by
  obtain ⟨p, V, hV, h⟩ := multipurposeParallelTwoMachinesUnitChainsLateJobs_mem_NP
  refine ⟨p, V, hV, fun w hw => Bool.eq_false_iff.mpr ?_⟩
  intro hv
  have ha := (h (bitEncode malformed)).mpr ⟨w, hw, hv⟩
  have hn : ¬ WellFormed malformed := fun hf =>
    (by decide : malformed.1.1.1 ≠ 2) hf.1.1.1
  simp [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode, hn] at ha

-- The empty bitstring cannot decode the two required product fields.
example : ∃ p : Polynomial ℕ, ∃ V : List Bool × List Bool → Bool,
    IsPolyTime V ∧ ∀ w, w.length ≤ p.eval 0 → V ([], w) = false := by
  obtain ⟨p, V, hV, h⟩ := multipurposeParallelTwoMachinesUnitChainsLateJobs_mem_NP
  refine ⟨p, V, hV, fun w hw => Bool.eq_false_iff.mpr ?_⟩
  intro hv
  have ha := (h []).mpr ⟨w, hw, hv⟩
  have hn : bitDecode (α := Instance) [] = none := rfl
  simp [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, hn] at ha

-- Even a well-formed instance has no accepting bounded witness when its late-job bound
-- cannot be attained.
example : ∃ p : Polynomial ℕ, ∃ V : List Bool × List Bool → Bool,
    IsPolyTime V ∧ ∀ i : Instance,
      ¬ MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i →
      ∀ w, w.length ≤ p.eval (bitEncode i).length → V (bitEncode i, w) = false := by
  obtain ⟨p, V, hV, h⟩ := multipurposeParallelTwoMachinesUnitChainsLateJobs_mem_NP
  refine ⟨p, V, hV, fun i hf w hw => Bool.eq_false_iff.mpr ?_⟩
  intro hv
  have ha := (h (bitEncode i)).mpr ⟨w, hw, hv⟩
  simp [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode, hf] at ha

end CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsMemNP
