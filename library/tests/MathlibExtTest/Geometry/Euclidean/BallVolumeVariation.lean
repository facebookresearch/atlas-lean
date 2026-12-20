/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.BallVolumeVariation
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for ball volumes with a common squared-radius increment

An increment `s = 16` turns the base radius `3` into `5`; with one ball the union and the
intersection volumes agree; and the intersection volume is at most the union volume.

Source: K. Bezdek and R. Connelly, *Pushing disks apart—the Kneser–Poulsen conjecture in the
plane*, J. reine angew. Math. 553 (2002), 221–236, §6, p. 228.
-/

namespace MathlibExtTest.Geometry.Euclidean.BallVolumeVariation

open MeasureTheory Metric MetaMathlibExt.BallVolumeVariation

noncomputable section

example : incrementedRadius ![(3 : ℝ)] 16 0 = 5 := by
  rw [incrementedRadius, show (![(3 : ℝ)] 0) ^ 2 + 16 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

example (c : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2)) (r : Fin 1 → ℝ) (t s : ℝ) :
    unionVolume c r t s = interVolume c r t s := by
  rw [unionVolume, interVolume]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_iInter, Fin.exists_fin_one, Fin.forall_fin_one]

example {m N : ℕ} [NeZero N] (c : ℝ → Fin N → EuclideanSpace ℝ (Fin m)) (r : Fin N → ℝ)
    (t s : ℝ) : interVolume c r t s ≤ unionVolume c r t s := by
  apply measureReal_mono
  · exact (Set.iInter_subset _ 0).trans
      (Set.subset_iUnion (fun i => closedBall (c t i) (incrementedRadius r s i)) 0)
  · exact (Bornology.isBounded_iUnion.mpr fun _ => isBounded_closedBall).measure_lt_top.ne

end

end MathlibExtTest.Geometry.Euclidean.BallVolumeVariation
