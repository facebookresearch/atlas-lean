/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTimeMemNP

/-!
# Tests for the two-machine MPM flow-shop verifier

Two simultaneous operations can meet the total completion bound on different machines.
The prefix sum must include both jobs, even if the certificate omits a job index.
-/

namespace CSLibExtTest.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTimeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTime
open MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines (MPMFlowShopInstance)

private def parallel : MPMFlowShopInstance := ((1, [[1], [1]], 2), [[0, 1]])

private def witness : Cert := ([0, 1, 2], [[(0, 1, 0), (0, 1, 1)]], [0, 1, 2])

private theorem checked : check parallel witness := by
  simp [check, parallel, witness, covers, valid, distinctSets, localCheck, compatible, cell,
    MetaMathlibExt.Complexity.NPComplete.FlowShopScheduling.WellFormed]

-- A sum of one rather than two misses a completion.
example : ¬check parallel (witness.1, witness.2.1, [0, 1, 1]) := by
  intro h
  have e := (h.2.2.2.2.2 0 (by decide) (by decide) 1 (by decide) (by decide)).2.2.2.1
    rfl 2 (by decide) rfl
  exact absurd e (by decide)

example : ¬check parallel ([0, 2], witness.2) := by
  intro h
  exact absurd (h.2.1.mem (j := 1) (by decide)) (by decide)

-- Even empty intervals on one machine cannot start together.
example : ¬check ((1, [[0], [0]], 1), [[0]])
    ([0, 1, 2], [[(0, 0, 0), (0, 0, 0)]], [0, 0, 0]) := by
  intro h
  have e := (h.2.2.2.2.2 0 (by decide) (by decide) 0 (by decide) (by decide)).2.2.2.2
    0 (by decide) (by decide) 1 (by decide) (by decide)
  simp [compatible, cell] at e

-- The second stage starts too early, even though it uses another machine.
example : ¬check ((2, [[2, 1]], 4), [[0], [1]])
    ([0, 1, 2], [[(0, 2, 0)], [(1, 2, 1)]], [0, 2]) := by
  intro h
  have e := (h.2.2.2.2.2 0 (by decide) (by decide) 0 (by decide) (by decide)).2.2.1
    1 (by decide) (by decide) rfl
  exact absurd e (by decide)

-- Machine lists are compared as sets, even for a shop with no jobs.
example : mpmFlowShopTwoMachinesMeanFlowTimeDec
    (bitEncode (((2, [], 1), [[0, 1], [1, 0, 1]]) : MPMFlowShopInstance)) = false := by
  classical
  simp only [mpmFlowShopTwoMachinesMeanFlowTimeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1.2.2.2 (by decide)

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w, w.length ≤ p.eval (bitEncode parallel).length ∧ v (bitEncode parallel, w) = true) ∧
    ∀ w : List Bool, w.length ≤ p.eval [true].length → v ([true], w) ≠ true := by
  obtain ⟨p, v, hp, hv⟩ := mpmFlowShopTwoMachinesMeanFlowTime_mem_NP
  refine ⟨p, v, hp, (hv _).mp ?_, fun w hw h => ?_⟩
  · simp only [mpmFlowShopTwoMachinesMeanFlowTimeDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact sound checked
  · have e := (hv _).mpr ⟨w, hw, h⟩
    have bad : bitDecode (α := MPMFlowShopInstance) [true] = none := rfl
    simp [mpmFlowShopTwoMachinesMeanFlowTimeDec, bad] at e

end CSLibExtTest.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTimeMemNP
