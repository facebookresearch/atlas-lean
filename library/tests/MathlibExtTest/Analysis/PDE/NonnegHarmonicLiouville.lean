/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.PDE.NonnegHarmonicLiouville
import MathlibExt.Analysis.PDE.LaplaceHarnack
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open InnerProductSpace Set

-- A harmonic function on `ℝ³` bounded below by `-5` is constant.
example {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : HarmonicOnNhd h univ) (hb : ∀ x, -5 ≤ h x)
    (x y : EuclideanSpace ℝ (Fin 3)) : h x = h y := by
  have h5 : HarmonicOnNhd (fun z ↦ h z + 5) univ := fun z hz ↦
    (hh z hz).add (harmonicAt_const 5)
  have := NonnegHarmonicLiouville.eq_of_harmonicOnNhd_univ_of_nonneg h5
    (fun z ↦ by linarith [hb z]) x y
  simpa using this

-- A nonnegative harmonic function on the line is constant.
example {h : EuclideanSpace ℝ (Fin 1) → ℝ} (hh : HarmonicOnNhd h univ) (hpos : ∀ x, 0 ≤ h x) :
    ∀ x, h x = h 0 :=
  fun x ↦ NonnegHarmonicLiouville.eq_of_harmonicOnNhd_univ_of_nonneg hh hpos x 0

-- The nested-ball comparison: a point within distance `1` of `y` is controlled by the value at
-- `y` with the volume ratio of balls of radii `2` and `1`.
open MeasureTheory Metric MathlibExt.Analysis.PDE.LaplaceMeanValueWanted in
example {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : HarmonicOnNhd u univ) (hpos : ∀ x, 0 ≤ u x)
    {x y : EuclideanSpace ℝ (Fin 3)} (hxy : dist x y ≤ 1) :
    u x ≤ (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) /
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) * u y :=
  harmonic_le_mul_of_closedBall_subset isOpen_univ hu (fun z _ ↦ hpos z) one_pos two_pos
    (closedBall_subset_closedBall' (by linarith)) (subset_univ _)
