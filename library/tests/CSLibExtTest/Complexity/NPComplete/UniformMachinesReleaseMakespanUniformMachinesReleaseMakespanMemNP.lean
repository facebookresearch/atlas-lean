/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UniformMachinesReleaseMakespanUniformMachinesReleaseMakespanMemNP
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for uniform parallel machines with release dates

Extract a verifier at the two-machine boundary and use both directions of its specification.
Also test the family with additional machines.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan

open MetaMathlibExt.BitstringEncoding

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime V ∧
    ∀ i : UniformMachinesReleaseMakespanInstance,
      (WellFormed 2 i ∧ UniformMachinesReleaseMakespanFeasible i ↔
        ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ V (bitEncode i, w)) := by
  classical
  obtain ⟨p, V, hv, hs⟩ := uniformMachinesReleaseMakespan_mem_NP 2 le_rfl
  refine ⟨p, V, hv, fun i => ?_⟩
  simpa only [uniformMachinesReleaseMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
    using hs (bitEncode i)

example (n : ℕ) : uniformMachinesReleaseMakespanDec (n + 3) ∈ Cslib.Complexity.NP :=
  uniformMachinesReleaseMakespan_mem_NP _ (by omega)

private def sample : UniformMachinesReleaseMakespanInstance :=
  (([3, 2], [(3, 2), (1, 1)], 4), [1, 2])

-- Both jobs take two time units. They run concurrently on different machines.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime V ∧
    ∃ w : List Bool, w.length ≤ p.eval (bitEncode sample).length ∧ V (bitEncode sample, w) := by
  classical
  obtain ⟨p, V, hv, hs⟩ := uniformMachinesReleaseMakespan_mem_NP 2 le_rfl
  refine ⟨p, V, hv, (hs _).mp ?_⟩
  simp only [uniformMachinesReleaseMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [sample, WellFormed], fun t => t, fun t => t.val + (1 : ℚ), ?_, ?_⟩
  · exact fun _ _ ne e => (ne e).elim
  · change ∀ t : Fin 2, _
    intro t
    fin_cases t
    · change (1 : ℚ) ≤ 0 + 1 ∧ 0 + 1 + 3 / (3 / 2) ≤ (4 : ℚ)
      norm_num
    · change (2 : ℚ) ≤ 1 + 1 ∧ 1 + 1 + 2 / (1 / 1) ≤ (4 : ℚ)
      norm_num

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime V ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode sample).length →
      V (bitEncode sample, w) = false := by
  classical
  obtain ⟨p, V, hv, hs⟩ := uniformMachinesReleaseMakespan_mem_NP 3 (by decide)
  refine ⟨p, V, hv, fun w hw => Bool.eq_false_iff.mpr fun h => ?_⟩
  have bad := (hs _).mpr ⟨w, hw, h⟩
  simp [uniformMachinesReleaseMakespanDec, WellFormed, sample] at bad

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan
