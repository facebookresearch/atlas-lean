/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeFormula
import Mathlib.Tactic.NormNum

/-!
# Tests for the shape polynomial of a fixed genus

`shapeSeries_eq_shapeFormula` gives the generating function of shapes of genus `1` and the numbers
of shapes of genus `1`, `2` and `3` with few arcs. The three shapes of genus `1` with three arcs
are also counted from the definition.
-/

namespace DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructuresShapeFormula

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures MetaMathlibExt
open WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted
open Polynomial Finset

example : shapeSeries 1 = ((X ^ 2 * (1 + X) ^ 3 : ℚ[X]) : PowerSeries ℚ) := by
  rw [shapeSeries_eq_shapeFormula le_rfl]
  simp [shapeFormula, show HarerZagier.kappa 1 2 = 1 by decide +kernel]

private theorem shapeCount_eq {g : ℕ} (hg : 1 ≤ g) (m : ℕ) :
    (shapeCount g m : ℚ) = ∑ n ∈ Ico (2 * g) (3 * g),
      HarerZagier.kappa g n * if n ≤ m then ((n + 1).choose (m - n) : ℚ) else 0 := by
  have h := congrArg (PowerSeries.coeff m) (shapeSeries_eq_shapeFormula hg)
  rw [shapeSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe, shapeFormula,
    finsetSum_coeff] at h
  simpa only [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_one_add_X_pow] using h

example : shapeCount 1 3 = 3 := by
  exact_mod_cast (shapeCount_eq le_rfl 3).trans (show _ = ((3 : ℕ) : ℚ) by decide +kernel)

example : shapeCount 1 3 = 3 := by decide +kernel

example : shapeCount 1 6 = 0 := by
  exact_mod_cast (shapeCount_eq le_rfl 6).trans (show _ = ((0 : ℕ) : ℚ) by decide +kernel)

example : shapeCount 2 3 = 0 := by
  exact_mod_cast (shapeCount_eq (by norm_num : 1 ≤ 2) 3).trans
    (show _ = ((0 : ℕ) : ℚ) by decide +kernel)

example : shapeCount 2 5 = 210 := by
  exact_mod_cast (shapeCount_eq (by norm_num : 1 ≤ 2) 5).trans
    (show _ = ((210 : ℕ) : ℚ) by decide +kernel)

example : shapeCount 3 7 = 28413 := by
  exact_mod_cast (shapeCount_eq (by norm_num : 1 ≤ 3) 7).trans
    (show _ = ((28413 : ℕ) : ℚ) by decide +kernel)

end DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructuresShapeFormula
