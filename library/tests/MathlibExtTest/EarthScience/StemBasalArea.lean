/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.EarthScience.StemBasalArea

/-!
# Tests for stem basal area from a diameter tape

This module tests `WantedExt.EarthScience.stem_basal_area_spec` on the non-degenerate
diameter-tape reading `d = 30` cm and circumference `C = 100` cm: the definitional identity,
the centimeter-to-meter radius conversion, the area through the meter radius, the
circumference-input identity, the second-division-by-π factor and the disequality, and the
positivity corollary `0 < stem_basal_area 30`.
-/

namespace MathlibExtTest.EarthScience.StemBasalArea

example : WantedExt.EarthScience.stem_basal_area 30 = Real.pi * (30 / 200) ^ 2 := by
  have h := WantedExt.EarthScience.stem_basal_area_spec 30 (by norm_num)
  simp only at h
  exact h.1
example : (30 : ℝ) / 200 = (30 : ℝ) / 2 / 100 := by
  have h := WantedExt.EarthScience.stem_basal_area_spec 30 (by norm_num)
  simp only at h
  exact h.2.1
example : WantedExt.EarthScience.stem_basal_area 30 = Real.pi * ((30 : ℝ) / 200) ^ 2 := by
  have h := WantedExt.EarthScience.stem_basal_area_spec 30 (by norm_num)
  simp only at h
  exact h.2.2.1
example : WantedExt.EarthScience.stem_basal_area (100 / Real.pi) = ((100 : ℝ) / 200) ^ 2 / Real.pi := by
  have h := WantedExt.EarthScience.stem_basal_area_spec 30 (by norm_num)
  simp only at h
  exact h.2.2.2.1 100 (by norm_num)
example : WantedExt.EarthScience.stem_basal_area (30 / Real.pi) = WantedExt.EarthScience.stem_basal_area 30 / Real.pi ^ 2 := by
  have h := WantedExt.EarthScience.stem_basal_area_spec 30 (by norm_num)
  simp only at h
  exact h.2.2.2.2.1
example : WantedExt.EarthScience.stem_basal_area (30 / Real.pi) ≠ WantedExt.EarthScience.stem_basal_area 30 := by
  have h := WantedExt.EarthScience.stem_basal_area_spec 30 (by norm_num)
  simp only at h
  exact h.2.2.2.2.2
example : 0 < WantedExt.EarthScience.stem_basal_area 30 := by
  have h := WantedExt.EarthScience.stem_basal_area_spec 30 (by norm_num)
  simp only at h
  rw [h.1]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < ((30 : ℝ) / 200) ^ 2 := by positivity
  exact mul_pos hpi hsq

end MathlibExtTest.EarthScience.StemBasalArea
