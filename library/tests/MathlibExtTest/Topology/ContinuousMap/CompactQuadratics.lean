/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.CompactQuadratics

/-! # Boundary tests for the compact family of bounded quadratic functions -/

open Real Set

namespace CompactQuadraticsTest

private abbrev U := Icc (0 : ℝ) 1

private def family : Set C(U, ℝ) := {f | (∃ a b c : ℝ,
  ∀ x, f x = a + b * (x : ℝ) + c * (x : ℝ) ^ 2) ∧ ∀ x, |f x| ≤ 1}

private lemma bounded_shifted_chebyshev (x : ℝ) (hx : x ∈ Icc 0 1) :
    |1 + (-8) * x + 8 * x ^ 2| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (2 * x - 1)]
  · nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

-- Source: Compactness is posed as an exercise in Jiří Lebl, Basic Analysis I, v6.3, §7.4,
-- Exercise 7.4.11, p. 286, https://www.jirka.org/ra/. The sharpness test is derived here;
-- the witness is the second Chebyshev polynomial evaluated at 1 − 2x.
example : ∃ a b c : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, |a + b * x + c * x ^ 2| ≤ 1) ∧
    |a| = 1 ∧ |b| = 8 ∧ |c| = 8 :=
  ⟨1, -8, 8, bounded_shifted_chebyshev, by norm_num, by norm_num, by norm_num⟩

-- A genuine quadratic in the family, on the boundary of the uniform unit ball.
example : ∃ f ∈ family, ‖f‖ = 1 ∧ f ⟨1 / 2, by norm_num⟩ = -1 := by
  let f : C(U, ℝ) := ⟨fun x ↦ 1 + (-8) * (x : ℝ) + 8 * (x : ℝ) ^ 2, by fun_prop⟩
  have hb (x : U) : |f x| ≤ 1 := bounded_shifted_chebyshev x x.2
  refine ⟨f, ⟨⟨1, -8, 8, fun _ ↦ rfl⟩, hb⟩, le_antisymm ?_ ?_, ?_⟩
  · exact (f.norm_le zero_le_one).mpr fun x ↦ by simpa only [Real.norm_eq_abs] using hb x
  · have h := f.norm_coe_le_norm (⟨0, by norm_num⟩ : U)
    simpa [f] using h
  · norm_num [f]

-- Lower-degree members are included, while constants outside the unit ball are not.
example : IsClosed family ∧ ContinuousMap.const U (-1 : ℝ) ∈ family ∧
    ContinuousMap.const U (2 : ℝ) ∉ family := by
  refine ⟨isCompact_bounded_quadratics_unitInterval.isClosed, ?_, ?_⟩
  · refine ⟨⟨-1, 0, 0, fun x ↦ by simp⟩, fun x ↦ by norm_num⟩
  · intro h
    have hh := h.2 (⟨0, by norm_num⟩ : U)
    norm_num at hh

end CompactQuadraticsTest
