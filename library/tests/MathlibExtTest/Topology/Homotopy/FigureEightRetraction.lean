/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.FigureEightRetraction
import Mathlib.Tactic

/-! Nonlinear and negative-winding retractions on the two marked circles. -/

open FigureEightRetraction Set unitInterval
noncomputable section
namespace FigureEightRetractionTest

private def bump : Bridge :=
  ⟨⟨fun t ↦ 4 * t.val * (1 - t.val), by fun_prop⟩, by simp, by simp⟩
private def mid : I := ⟨1/2, by norm_num, by norm_num⟩
private def quarter : I := ⟨1/4, by norm_num, by norm_num⟩
private def bent := assemble (0, bump)

-- The first axis and the midpoint on the second are unchanged from the projection.
-- A quarter turn, in contrast, is sent to three quarters rather than zero.
example : (∀ c, bent.val (first c) = c) ∧
    bent.val (second (mid.val : UnitAddCircle)) = 0 ∧
    bent.val (second (quarter.val : UnitAddCircle)) = (((3/4 : ℝ)) : UnitAddCircle) := by
  refine ⟨bent.property, ?_, ?_⟩
  · rw [bent, assemble_second]
    convert AddCircle.coe_period (1 : ℝ) using 2; norm_num [bump, mid]
  · rw [bent, assemble_second]; congr 1; norm_num [bump, quarter]

example : bent ≠ model 0 ∧ bent.val.HomotopicRel (model 0).val (range first) := by
  constructor
  · intro h
    have eq := congrArg (fun r : Ret ↦ r.val (second (quarter.val : UnitAddCircle))) h
    rw [bent, assemble_second, model_formula] at eq
    have hc : (((3 / 4 : ℝ)) : UnitAddCircle) = 0 := by
      convert eq using 1
      · congr 1; norm_num [bump, quarter]
      · simp
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hc
    rw [zsmul_eq_mul, mul_one] at hn
    have h₀ : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have h₁ : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  · exact (relative_iff ..).mpr ((index_assemble (0, bump)).trans (index_model 0).symm)

-- Straightening does not forget a negative winding. No free homotopy can turn it positive.
example (u : I) : index (straighten (u, assemble (-3, bump))) = -3 ∧
    ¬ (assemble (-3, bump)).val.Homotopic (model 3).val := by
  refine ⟨(straighten_index ..).trans (index_assemble ..), fun h ↦ ?_⟩
  have eq := (homotopic_iff ..).mp h
  rw [index_assemble, index_model] at eq
  norm_num at eq

end FigureEightRetractionTest
