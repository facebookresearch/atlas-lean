/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.CutDistanceEqZeroIff
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.IntervalGrid

namespace MathlibExtTest.Combinatorics.SimpleGraph.GraphLimits.CutDistanceEqZeroIff

open MathlibExt.Combinatorics.SimpleGraph.GraphLimits
open MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)

-- Swapping the two halves preserves the offset and sends their shared boundary to zero.
example : IntervalGrid.shuffle 1 (Equiv.swap 0 1) (1 / 4) = 3 / 4 ∧
    IntervalGrid.shuffle 1 (Equiv.swap 0 1) (1 / 2) = 0 := by
  norm_num [IntervalGrid.shuffle, IntervalGrid.gridIdx, Equiv.swap_apply_def, Int.fract]

-- One edge distinguishes any two different constant graphons, including the endpoints 0 and 1.
example {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    cutDistance (fun _ _ => p) (fun _ _ => q) = 0 ↔ p = q := by
  have graphon (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) : IsGraphon (fun _ _ => c) :=
    ⟨measurable_const, fun _ _ => rfl, fun _ _ => hc⟩
  rw [cutDistance_eq_zero_iff (graphon p hp) (graphon q hq)]
  constructor
  · intro h
    simpa (config := { decide := true }) [graphonHomDensity, Fin.prod_univ_two,
      MeasureTheory.measureReal_def, Real.volume_Icc_pi] using h 2 (⊤ : SimpleGraph (Fin 2))
  · rintro rfl k F _
    rfl

-- Zero distance is transitive even when the three representatives are different functions.
example {U V W : ℝ → ℝ → ℝ} (hU : IsGraphon U) (hV : IsGraphon V) (hW : IsGraphon W)
    (huv : cutDistance U V = 0) (hvw : cutDistance V W = 0) : cutDistance U W = 0 := by
  apply (cutDistance_eq_zero_iff hU hW).mpr
  intro k F _
  exact ((cutDistance_eq_zero_iff hU hV).mp huv k F).trans
    ((cutDistance_eq_zero_iff hV hW).mp hvw k F)

end MathlibExtTest.Combinatorics.SimpleGraph.GraphLimits.CutDistanceEqZeroIff
