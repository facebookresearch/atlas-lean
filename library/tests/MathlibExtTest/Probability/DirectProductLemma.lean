/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DirectProductLemma
import Mathlib.Tactic.NormNum

/-!
# Tests for the direct product lemma

* With no copies, the upper bound gives distance at most `0`.
* For `δ_true` and `δ_false` on `Bool`, at distance `1`, four copies are at distance at least
  `1 - 2 e^{-2}`, and at most `1`.
-/

open MeasureTheory Real
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.Probability.DirectProductLemma

namespace MathlibExtTest.Probability.DirectProductLemma

/-- With `k = 0` the upper bound reads `TV ≤ 0 · TV(μ, ν) = 0`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    totalVariationDist (Measure.pi fun _ : Fin 0 => μ) (Measure.pi fun _ : Fin 0 => ν) ≤ 0 := by
  simpa using (direct_product_lemma μ ν 0).2

/-- Four copies of `δ_true` and of `δ_false` are at distance at least `1 - 2 e^{-2}`, the lower
bound with `δ = 1` and `k = 4`. -/
example : 1 - 2 * exp (-2) ≤ totalVariationDist (Measure.pi fun _ : Fin 4 => Measure.dirac true)
    (Measure.pi fun _ : Fin 4 => Measure.dirac false) := by
  have h := (direct_product_lemma (Measure.dirac true) (Measure.dirac false) 4).1
  rw [totalVariationDist_dirac] at h
  norm_num at h ⊢
  exact h

/-- The same distance is at most `1`, which is below the upper bound `4 δ = 4`. -/
example : totalVariationDist (Measure.pi fun _ : Fin 4 => Measure.dirac true)
    (Measure.pi fun _ : Fin 4 => Measure.dirac false) ≤ 1 :=
  totalVariationDist_le_one

end MathlibExtTest.Probability.DirectProductLemma
