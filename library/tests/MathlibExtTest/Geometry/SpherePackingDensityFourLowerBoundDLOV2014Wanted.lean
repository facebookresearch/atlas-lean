/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDensityFourLowerBoundDLOV2014Wanted

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Consequences of the four-dimensional sphere-packing lower bound

The examples derive the center-density bound `1/8` and the existence of a packing
whose upper density exceeds `1/2` from
`MathlibExt.Geometry.SpherePackingDensityFourWanted.lowerBound_dLOV2014_wanted`.

## Main results

The examples in
`MathlibExtTest.Geometry.SpherePackingDensityFourLowerBoundDLOV2014Wanted`
check these two consequences.

Source: optimizationproblems `constants/36a.md`, frozen catalogue SHA256
`5be76ae842abb1b5154ab2fd538c4c5c4cebd91ee72b0fc009bd6ba99fd9b89b`;
H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of
Mathematics 157 (2003), 689--714, arXiv:math/0110009, Appendix A and Table 3;
D. de Laat, F. M. de Oliveira Filho and F. Vallentin, *Upper bounds for packings
of spheres of several radii*, Forum of Mathematics, Sigma 2 (2014),
DOI 10.1017/fms.2014.24, arXiv:1206.2608, Section 1.4 and Table 1.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDensityFourLowerBoundDLOV2014Wanted

open Filter MeasureTheory
open MathlibExt.Geometry.SpherePackingDensityFourWanted

noncomputable section

example : ENNReal.ofReal (1 / 8 : ℝ) ≤ centerDensity4 := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl unitBallVolume4_ne_zero)
    (Or.inl unitBallVolume4_ne_top)).mpr
  have h : ENNReal.ofReal (1 / 8 : ℝ) * unitBallVolume4 =
      ENNReal.ofReal (Real.pi ^ 2 / 16) := by
    rw [unitBallVolume4_eq, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [h]
  exact lowerBound_dLOV2014_wanted

example : ∃ P : Packing, ENNReal.ofReal (1 / 2 : ℝ) < upperDensity P := by
  have hpi : (1 / 2 : ℝ) < Real.pi ^ 2 / 16 := by
    nlinarith [Real.pi_gt_three]
  have h : ENNReal.ofReal (1 / 2 : ℝ) < spherePackingDensity4 :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hpi |>.trans_le
      lowerBound_dLOV2014_wanted
  exact lt_iSup_iff.mp h

end
end MathlibExtTest.Geometry.SpherePackingDensityFourLowerBoundDLOV2014Wanted
