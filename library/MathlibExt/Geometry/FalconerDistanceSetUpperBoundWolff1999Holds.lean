/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FalconerDistanceSet
import MathlibExt.Geometry.FalconerDistanceSetWolff1999PlanarSufficiencyHolds

/-!
# Wolff's planar distance threshold bound

The planar distance threshold is at most `4 / 3`. By Wolff's planar distance set theorem,
`FalconerDistanceSetWanted.wolff1999PlanarSufficiency_holds`, every compact planar set of
Hausdorff dimension greater than `4 / 3` has a distance set of positive Lebesgue measure. Since
`4 / 3` lies in `[0, 2]`, it is an admissible planar threshold, and the planar distance threshold
is the infimum of the admissible ones.

## Main definitions

* `FalconerDistanceSetWanted.upperBound_Wolff1999`: the bound as a proposition.

## Main results

* `FalconerDistanceSetWanted.upperBound_Wolff1999_holds`: the proposition holds.

The result is due to Wolff (1999) and is formalized here. This formalization makes no claim of
independence or priority.

Source: Guth, Iosevich, Ou, and Wang, arXiv:1808.09346v1, introduction line 78, reporting
Wolff (1999) (not read; unverified).
-/

@[expose] public section

open scoped ENNReal

namespace FalconerDistanceSetWanted

/-- **The Wolff bound, as a proposition.** The proposition that the planar Falconer distance
threshold is at most $4/3$. Here the planar Falconer distance threshold is the infimum of the
$s \in [0, 2]$ such that every compact set $E \subseteq \mathbb{R}^2$ with Hausdorff dimension
greater than $s$ has a distance set $\{|x - y| : x, y \in E\}$ of positive Lebesgue measure.

Source: optimization catalogue C34a, Wolff (1999) upper row. -/
def upperBound_Wolff1999 : Prop :=
  FalconerDistanceSet.planarDistanceThreshold ≤ (4 : ℝ≥0∞) / 3

/-- **Wolff's upper bound for the planar Falconer threshold.** The planar Falconer distance
threshold, the infimum of the $s \in [0, 2]$ such that every compact set
$E \subseteq \mathbb{R}^2$ with Hausdorff dimension greater than $s$ has a distance set
$\{|x - y| : x, y \in E\}$ of positive Lebesgue measure, is at most $4/3$.

Source: optimization catalogue C34a, Wolff (1999) upper row. -/
theorem upperBound_Wolff1999_holds : upperBound_Wolff1999 :=
  FalconerDistanceSet.planarDistanceThreshold_le_of_property
    (ENNReal.div_le_of_le_mul (by norm_num)) wolff1999PlanarSufficiency_holds

end FalconerDistanceSetWanted
