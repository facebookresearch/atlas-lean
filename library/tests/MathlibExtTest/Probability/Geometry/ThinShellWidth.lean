/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellWidth
public import MathlibExt.Probability.Geometry.ThinShellFlow

public section

open MeasureTheory MathlibExt.Probability.ThinShell
open scoped ENNReal

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    thinShellWidth n ≤ ENNReal.ofReal (C * Real.rpow (n : ℝ) (1 / 4)) :=
  leeVempala2017_width_bound

example {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : shellTilt 0 0 x = 0 := by
  simp [shellTilt]

example {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : secondMass (Measure.dirac x) = ‖x‖ ^ 4 := by
  simp only [secondMass, integral_dirac, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
    EuclideanSpace.real_norm_sq_eq, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  ring

example {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsIsotropicLogConcave μ) :
    MidpointBound μ 0 := by
  obtain ⟨h, ⟨p, hp, hd⟩, _⟩ := hμ
  have he : shellTilt (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by ext; simp [shellTilt]
  simpa only [he, tilted_zero] using hp.midpointBound_tilted hd 0 0
