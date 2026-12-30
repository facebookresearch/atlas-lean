/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PointsInHalfCircle
import Mathlib.Tactic.NormNum

/-!
# Tests for random points in a half circle

* $1$ point and $2$ points lie in one half circle with probability $1$.
* $3$ points lie in one half circle with probability $3/4$, and $4$ points with probability $1/2$.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.PointsInHalfCircle

open MeasureTheory AddCircle MathlibExt.Probability.PointsInHalfCircle

/-- $1$ point and $2$ points lie in one half circle with probability $1$. -/
example : (volume : Measure (Fin 1 → UnitAddCircle)).real
      {x | ∃ y : UnitAddCircle, ∀ i, (equivIco 1 0 (x i - y) : ℝ) < 1 / 2} = 1 ∧
    (volume : Measure (Fin 2 → UnitAddCircle)).real
      {x | ∃ y : UnitAddCircle, ∀ i, (equivIco 1 0 (x i - y) : ℝ) < 1 / 2} = 1 := by
  rw [volume_exists_halfCircle le_rfl, volume_exists_halfCircle (by norm_num)]
  norm_num

/-- $3$ points lie in one half circle with probability $3/4$, and $4$ points with probability
$1/2$. -/
example : (volume : Measure (Fin 3 → UnitAddCircle)).real
      {x | ∃ y : UnitAddCircle, ∀ i, (equivIco 1 0 (x i - y) : ℝ) < 1 / 2} = 3 / 4 ∧
    (volume : Measure (Fin 4 → UnitAddCircle)).real
      {x | ∃ y : UnitAddCircle, ∀ i, (equivIco 1 0 (x i - y) : ℝ) < 1 / 2} = 1 / 2 := by
  rw [volume_exists_halfCircle (by norm_num), volume_exists_halfCircle (by norm_num)]
  norm_num

end MathlibExtTest.Probability.PointsInHalfCircle
