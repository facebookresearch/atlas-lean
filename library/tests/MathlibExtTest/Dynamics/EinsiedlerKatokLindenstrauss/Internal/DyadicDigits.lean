/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.DyadicDigits

import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.DyadicDigits

namespace MathlibExtTest.Dynamics.EinsiedlerKatokLindenstrauss.Internal.DyadicDigits

-- If all digits are zero, the point is the left end of the interval.
example (k : ℤ) : pos k (fun _ ↦ false) = 0 := by simp [pos, dig]

-- If all digits are one, the point is the right end of the interval.
example (k : ℤ) : pos k (fun _ ↦ true) = (2 : ℝ) ^ k := by
  have h := pos_succ k fun _ ↦ true
  have h' : pos (k + 1) (fun _ ↦ true) = (2 : ℝ) ^ (1 : ℤ) * pos k fun _ ↦ true :=
    pos_shiftBy k 1 fun _ ↦ true
  rw [h', zpow_one] at h
  simp only [dig, ↓reduceIte, one_mul] at h
  linarith

-- The position in the unit interval is uniformly distributed.
example : digitMeasure.map (pos 0) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hm : Measurable fun z : (ℤ → Bool) × ℝ ↦ ((2 : ℝ) ^ (0 : ℤ) * z.2, trunc 0 z.1) :=
    (measurable_snd.const_mul _).prodMk ((measurable_trunc 0).comp measurable_fst)
  have h := congrArg (Measure.map Prod.fst) (map_pos_trunc 0)
  rw [Measure.map_map measurable_fst ((measurable_pos 0).prodMk (measurable_trunc 0)),
    Measure.map_map measurable_fst hm] at h
  have h2 : (Prod.fst ∘ fun z : (ℤ → Bool) × ℝ ↦ ((2 : ℝ) ^ (0 : ℤ) * z.2, trunc 0 z.1)) =
      Prod.snd := by
    funext z
    simp
  rw [h2, Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

end MathlibExtTest.Dynamics.EinsiedlerKatokLindenstrauss.Internal.DyadicDigits
