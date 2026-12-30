/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiModeRcpspFeasibilityMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# MULTI-MODE RCPSP FEASIBILITY NP membership tests

The tests decide a feasible instance, an infeasible one and an instance without activities, and
on the first two they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiModeRcpspFeasibilityMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultiModeRcpspFeasibility

-- Two resources; two activities, each with a mode consuming one unit of resource `0` and a mode
-- consuming one unit of resource `1`; availabilities `R`. The fixture and the infeasibility proof
-- in `twoActs_rejected` follow the private `twoActs` and `twoActs_infeasible` of the module
-- `CSLibExtTest.Complexity.NPComplete.MultiModeRcpspFeasibilityDefs`.
private abbrev twoActs (R : List ℕ) : MultiModeRcpspFeasibilityInstance :=
  (2, [[[1, 0], [0, 1]], [[1, 0], [0, 1]]], R)

-- Activity `j` in mode `j` uses each resource once, within availability `1`.
private theorem twoActs_accepted :
    multiModeRcpspFeasibilityDec (bitEncode (twoActs [1, 1])) = true := by
  have hw : WellFormed (twoActs [1, 1]) := by unfold WellFormed; decide
  have hf : MultiModeRcpspFeasibilityFeasible (twoActs [1, 1]) :=
    ⟨fun j => j.1, by decide, by decide⟩
  simp [multiModeRcpspFeasibilityDec, bitDecode_bitEncode, hw, hf]

-- The two activities need two units in total, and the availabilities `1` and `0` give one.
private theorem twoActs_rejected :
    multiModeRcpspFeasibilityDec (bitEncode (twoActs [1, 0])) = false := by
  have hf : ¬ MultiModeRcpspFeasibilityFeasible (twoActs [1, 0]) := by
    rintro ⟨μ, hμ, hR⟩
    have h0 := hR 0 (by decide)
    have h1 := hR 1 (by decide)
    change ∑ j : Fin 2, _ ≤ _ at h0 h1
    rw [Fin.sum_univ_two] at h0 h1
    have a := hμ 0
    have b := hμ 1
    change μ 0 < 2 at a
    change μ 1 < 2 at b
    generalize μ 0 = x at *
    generalize μ 1 = y at *
    interval_cases x <;> interval_cases y <;> revert h0 h1 <;> decide
  simp [multiModeRcpspFeasibilityDec, bitDecode_bitEncode, hf]

-- Without activities, every total is `0`.
example : multiModeRcpspFeasibilityDec
    (bitEncode ((2, [], [0, 0]) : MultiModeRcpspFeasibilityInstance)) = true := by
  have hw : WellFormed ((2, [], [0, 0]) : MultiModeRcpspFeasibilityInstance) := by
    unfold WellFormed; decide
  have hf : MultiModeRcpspFeasibilityFeasible ((2, [], [0, 0]) :
      MultiModeRcpspFeasibilityInstance) := ⟨fun j => j.elim0, fun j => j.elim0, by simp⟩
  simp [multiModeRcpspFeasibilityDec, bitDecode_bitEncode, hw, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (twoActs [1, 1])).length ∧
      R (bitEncode (twoActs [1, 1]), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (twoActs [1, 0])).length →
      R (bitEncode (twoActs [1, 0]), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := multiModeRcpspFeasibility_mem_NP
  refine ⟨p, R, hR, (h _).mp twoActs_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (twoActs [1, 0]), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [twoActs_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MultiModeRcpspFeasibilityMemNP
