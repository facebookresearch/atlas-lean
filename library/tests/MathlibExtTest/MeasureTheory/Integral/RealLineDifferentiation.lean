/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.RealLineDifferentiation

open MeasureTheory Set

-- The primitive from negative infinity of an integrable indicator is locally differentiable
-- inside the interval, even though the integrand is discontinuous at both endpoints.
example {a x b : ℝ} (ha : a < x) (hb : x < b) :
    HasDerivAt (fun t ↦ ∫ y in Iic t, (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) y) 1 x := by
  have hx := Ioo_mem_nhds ha hb
  have heq : (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) =ᶠ[nhds x] fun _ ↦ 1 :=
    Filter.mem_of_superset hx fun y hy ↦ indicator_of_mem hy _
  have hi := Real.hasDerivAt_integral_Iic_of_continuousAt
    ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (C := (1 : ℝ))
    (measure_Ioo_lt_top.ne))) ((continuousAt_congr heq).2 continuousAt_const)
  simpa [ha, hb] using hi

-- The obstruction applies to Lebesgue measurable subsets, without a Borel hypothesis.
example {E : Set ℝ} (hE : E ⊆ Icc 0 1) (hm : NullMeasurableSet E volume) :
    ∃ b ∈ Icc (0 : ℝ) 1, volume.real (E ∩ Icc 0 b) ≠ b / 2 := by
  by_contra! h
  exact Real.not_exists_measure_inter_Icc_eq_half ⟨E, hE, hm, h⟩
