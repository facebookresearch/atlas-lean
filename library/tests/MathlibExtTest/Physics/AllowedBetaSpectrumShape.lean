/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.AllowedBetaSpectrumShape
import Mathlib.Tactic.NormNum

/-!
# Allowed beta spectrum checks

For endpoint `3`, these checks extract continuity, support, normalization, both endpoint
behaviors and Kurie linearity. They also check affine extrapolation and the unique zero, and
extract the normalization and the Kurie identity from
`WantedExt.Physics.allowedBetaSpectrum_shape`.
-/

open MeasureTheory Filter Topology Set

namespace MathlibExtTest.Physics.AllowedBetaSpectrumShape

private noncomputable def density (W : ℝ) : ℝ :=
  if 1 ≤ W ∧ W ≤ 3 then Real.sqrt (W ^ 2 - 1) * W * (3 - W) ^ 2 else 0

private noncomputable def normalized (W : ℝ) : ℝ := density W / ∫ V, density V

private noncomputable def kurie (W : ℝ) : ℝ :=
  Real.sqrt (density W / (Real.sqrt (W ^ 2 - 1) * W))

example : Continuous density ∧ Integrable density ∧ 0 < ∫ W, density W := by
  have h := MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3) (by norm_num)
  exact ⟨h.1.1, h.1.2.2.2.1, h.1.2.2.2.2⟩

example : (∀ W, 0 ≤ density W) ∧ (∀ W, 0 < density W ↔ W ∈ Ioo 1 3) := by
  have h := MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3) (by norm_num)
  exact ⟨h.1.2.1, h.1.2.2.1⟩

example : 0 < density 2 := by
  have h := MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3) (by norm_num)
  exact (h.1.2.2.1 2).2 (by norm_num)

example : density 1 = 0 ∧ density 3 = 0 := by
  have h := MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3) (by norm_num)
  exact ⟨h.2.2.2.1.1, h.2.2.1.1⟩

example : density 0 = 0 ∧ density 4 = 0 := by
  have h := MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3) (by norm_num)
  constructor
  · apply le_antisymm _ (h.1.2.1 0)
    exact le_of_not_gt ((h.1.2.2.1 0).not.mpr (by norm_num))
  · apply le_antisymm _ (h.1.2.1 4)
    exact le_of_not_gt ((h.1.2.2.1 4).not.mpr (by norm_num))

example : Integrable normalized ∧ (∀ W, 0 ≤ normalized W) ∧
    (∫ W, normalized W) = 1 :=
  (MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3) (by norm_num)).2.1

example : Tendsto (fun W => density W / (3 - W) ^ 2) (𝓝[<] (3 : ℝ))
    (𝓝 (Real.sqrt ((3 : ℝ) ^ 2 - 1) * 3)) ∧
    0 < Real.sqrt ((3 : ℝ) ^ 2 - 1) * 3 ∧ HasDerivAt density 0 3 :=
  (MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3) (by norm_num)).2.2.1.2

example : Tendsto (fun W => density W / Real.sqrt (W - 1)) (𝓝[>] (1 : ℝ))
    (𝓝 (Real.sqrt 2 * ((3 : ℝ) - 1) ^ 2)) ∧
    0 < Real.sqrt 2 * ((3 : ℝ) - 1) ^ 2 ∧
    Tendsto (fun W => (density W - density 1) / (W - 1)) (𝓝[>] (1 : ℝ)) atTop :=
  (MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3) (by norm_num)).2.2.2.1.2

example : ∀ W ∈ Ioo (1 : ℝ) 3, kurie W = 3 - W :=
  (MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3) (by norm_num)).2.2.2.2.1

example : kurie 2 = 1 := by
  have h := MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3) (by norm_num)
  calc
    kurie 2 = (3 : ℝ) - 2 := h.2.2.2.2.1 2 (by norm_num)
    _ = 1 := by norm_num

example : (3 : ℝ) - ((1 - 2) * 2 + 2 * 4) = (1 - 2) * (3 - 2) + 2 * (3 - 4) :=
  (MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3)
    (by norm_num)).2.2.2.2.2.1 2 4 2

example : ∀ W : ℝ, 3 - W = 0 ↔ W = 3 :=
  (MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3) (by norm_num)).2.2.2.2.2.2

example : (3 : ℝ) - 3 = 0 ∧ (3 : ℝ) - 2 ≠ 0 := by
  have h := MathlibExt.Physics.allowedBetaSpectrum_shape_endpoints (W₀ := 3) (by norm_num)
  exact ⟨(h.2.2.2.2.2.2 3).2 rfl,
    fun hz => (by norm_num : (2 : ℝ) ≠ 3) ((h.2.2.2.2.2.2 2).1 hz)⟩

example : (∀ W, 0 ≤ normalized W) ∧ ∫ W, normalized W = 1 := by
  have h := WantedExt.Physics.allowedBetaSpectrum_shape (W₀ := 3) (by norm_num)
  exact ⟨h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2⟩

example : ∀ W ∈ Ioo (1 : ℝ) 3, kurie W = 3 - W :=
  (WantedExt.Physics.allowedBetaSpectrum_shape (W₀ := 3) (by norm_num)).2.2.2

end MathlibExtTest.Physics.AllowedBetaSpectrumShape
