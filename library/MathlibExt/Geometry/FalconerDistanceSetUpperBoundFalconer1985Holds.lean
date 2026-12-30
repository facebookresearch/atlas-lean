/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Falconer1985
public import MathlibExt.Geometry.FalconerDistanceSetLowerBound
public import MathlibExt.Geometry.FalconerLatticeExamples

/-!
# Falconer's planar distance threshold bound

`FalconerDistanceSetWanted.upperBound_Falconer1985_holds` specializes Falconer's distance set
theorem to dimension two and uses the resulting admissible threshold to bound the infimum.
-/

@[expose] public section

open scoped ENNReal

namespace FalconerDistanceSetWanted

/-- **Statement of the upper bound $3/2$ for the planar distance threshold.** This is the
proposition that the planar distance threshold, the infimum of all $s \in [0, 2]$ such that
every compact set $E \subseteq \mathbb{R}^2$ of Hausdorff dimension strictly greater than $s$
has a distance set $\{\|x - y\| : x, y \in E\}$ of positive one-dimensional Lebesgue measure,
is at most $3/2$.

Source: optimization catalogue C34a, Falconer (1985) upper row. -/
def upperBound_Falconer1985 : Prop :=
  FalconerDistanceSet.planarDistanceThreshold ≤ (3 : ℝ≥0∞) / 2

/-- **Falconer's upper bound for the planar distance threshold.** The planar distance
threshold, the infimum of all $s \in [0, 2]$ such that every compact set
$E \subseteq \mathbb{R}^2$ of Hausdorff dimension strictly greater than $s$ has a distance set
$\{\|x - y\| : x, y \in E\}$ of positive one-dimensional Lebesgue measure, is at most $3/2$.

Source: optimization catalogue C34a, Falconer (1985) upper row. -/
public theorem upperBound_Falconer1985_holds : upperBound_Falconer1985
    := by
  unfold upperBound_Falconer1985
  apply FalconerDistanceSet.planarDistanceThreshold_le_of_property
  · rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  · intro E hE hdim
    apply falconer1985GeneralSufficiency_holds 2 le_rfl E hE
    have hthree : (2 : ℝ≥0∞) + 1 = 3 := by norm_num
    simpa only [Nat.cast_ofNat, hthree] using hdim

end FalconerDistanceSetWanted
