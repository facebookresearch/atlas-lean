/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

/-!
# Microsphere surface coverage

The readout is a percentage of the analysed area. It does not measure an absolute amine
count or determine a physical affinity.
-/

namespace Domains.Biology.Biochemistry.MicrosphereSurfaceCoverage

variable (surface : Set.Ioi (0 : ℝ)) (covered : Set.Icc (0 : ℝ) surface.val)

/-- The percentage of an imaged tissue surface scored as covered by immobilized fluorescent
aldehyde-coated microspheres. The analysed area `surface` is positive, and `covered` ranges
from zero to that area. The assay reports `covered / surface` times 100 as a proxy for
comparing apparent aldehyde affinity, not an amine density.

Sources:

- N. Artzi, T. Shazly, A. B. Baker, A. Bon and E. R. Edelman, “Aldehyde-Amine Chemistry
  Enables Modulated Biosealants with Tissue-Specific Adhesion,” Advanced Materials 21,
  3399–3403 (2009), <https://doi.org/10.1002/adma.200900340>; Figure 3A and Experimental,
  “Aldehyde affinity of soft tissue surfaces.”
- N. Oliva, S. Shitreet, E. Abraham, B. Stanley, E. R. Edelman and N. Artzi, “Natural Tissue
  Microenvironmental Conditions Modulate Adhesive Material Performance,” Langmuir 28,
  15402–15409 (2012), <https://doi.org/10.1021/la303155p>; Figure 6A and Experimental Details,
  “Aldehyde Affinity of Soft-Tissue Surfaces.” -/
@[expose] public noncomputable def microsphereSurfaceCoveragePercent : ℝ :=
  covered.val / surface.val * 100

/-- For positive analysed area and covered area between zero and that area, microsphere
coverage lies between 0 and 100 percent, inclusive. -/
public theorem microsphereSurfaceCoveragePercent_mem_Icc :
    microsphereSurfaceCoveragePercent surface covered ∈ Set.Icc (0 : ℝ) 100 := by
  have hs : 0 < surface.val := surface.property
  have h100 : (0 : ℝ) ≤ 100 := by norm_num
  refine ⟨mul_nonneg (div_nonneg covered.property.1 hs.le) h100, ?_⟩
  exact mul_le_of_le_one_left h100 ((div_le_one hs).mpr covered.property.2)

/-- With positive analysed area and covered area in its allowed interval, microsphere
coverage is zero percent exactly when the covered area is zero. -/
public theorem microsphereSurfaceCoveragePercent_eq_zero_iff :
    microsphereSurfaceCoveragePercent surface covered = 0 ↔ covered.val = 0 := by
  have hs : 0 < surface.val := surface.property
  norm_num [microsphereSurfaceCoveragePercent, div_eq_zero_iff, hs.ne']

/-- With positive analysed area and covered area in its allowed interval, microsphere
coverage is 100 percent exactly when the whole analysed area is covered. -/
public theorem microsphereSurfaceCoveragePercent_eq_hundred_iff :
    microsphereSurfaceCoveragePercent surface covered = 100 ↔ covered.val = surface.val := by
  have hs : 0 < surface.val := surface.property
  rw [microsphereSurfaceCoveragePercent, mul_eq_right₀ (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_one_iff_eq hs.ne']

end Domains.Biology.Biochemistry.MicrosphereSurfaceCoverage
