/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Optics.EikonalRays
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A transverse variation of a straight eikonal ray

Test travel-time stationarity at speed two with a nonzero displacement between fixed ends.

## i. Overview

In the ball of radius five about the origin, take the travel time to be half the first
coordinate. The ray crosses four units in two units of time. The variation bends it in
the second coordinate with displacement `2t - t²`, which vanishes at both endpoints.

## ii. Key results

The example checks the speed, the unit midpoint displacement and orthogonality at every
time. It then uses the full ray theorem to obtain a zero first variation of travel time.

## iii. Table of contents

- A. A quadratic displacement perpendicular to the ray

## iv. References

- `PhyslibExt.Optics.EikonalRays`
-/

open PhyslibExt.Optics.EikonalRays

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-! ## A. A quadratic displacement perpendicular to the ray -/

example :
    let e : E := EuclideanSpace.single 0 1
    let f : E := EuclideanSpace.single 1 1
    let v := (2 : ℝ) • e
    let h : ℝ → E := fun t => (2 * t - t ^ 2) • f
    let w : ℝ → E := fun t => (2 - 2 * t) • f
    ‖v‖ = 2 ∧ ‖h 1‖ = 1 ∧ (∀ t, inner ℝ v (h t) = 0) ∧
      HasDerivAt (fun ε : ℝ => ∫ t in (0 : ℝ)..2, ‖v + ε • w t‖ / 2) 0 0 := by
  intro e f v h w
  let X : ℝ → E := fun t => t • v
  let p := (1 / 2 : ℝ) • e
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  have hf : ‖f‖ = 1 := by simp [f, EuclideanSpace.single]
  have hef : inner ℝ e f = 0 := by
    change inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) f = 0
    rw [EuclideanSpace.inner_single_left]
    simp [f, EuclideanSpace.single]
  have hv : ‖v‖ = 2 := by norm_num [v, norm_smul, he, Real.norm_eq_abs]
  have hp : ‖p‖ = 1 / 2 := by norm_num [p, norm_smul, he, Real.norm_eq_abs]
  have hτ (x : E) : HasGradientAt (fun y => inner ℝ p y) p x :=
    hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ E p).hasFDerivAt
  have hdX (t : ℝ) : HasDerivAt X v t := by
    simpa [X] using (hasDerivAt_id' t).smul_const v
  have hXD (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 2) : X t ∈ Metric.ball (0 : E) 5 := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [X]
    rw [norm_smul, hv, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hdh (t : ℝ) : HasDerivAt h (w t) t := by
    have hd : HasDerivAt (fun s : ℝ => 2 * s - s ^ 2) (2 - 2 * t) t := by
      have hs := (hasDerivAt_const_mul (x := t) (2 : ℝ)).sub (hasDerivAt_pow 2 t)
      exact hs.congr_deriv (by norm_num)
    exact hd.smul_const f
  have hw : Continuous w :=
    (continuous_const.sub (continuous_const.mul continuous_id)).smul continuous_const
  refine ⟨hv, by norm_num [h, hf], ?_, ?_⟩
  · intro t
    simp [v, h, real_inner_smul_left, real_inner_smul_right, hef]
  · exact eikonal_ray_stationary (T := 2) (c := fun _ => 2) (D := Metric.ball 0 5)
      (τ := fun x => inner ℝ p x) (g := fun _ => p) (X := X) (v := fun _ => v)
      (h := h) (w := w) (by norm_num) contDiff_const (fun _ => by norm_num)
      Metric.isOpen_ball (fun x _ => hτ x) (fun _ _ => hp)
      (fun t _ => (hdX t).continuousAt.continuousWithinAt) continuousOn_const
      (fun t _ => hdX t) hXD (fun _ _ => by norm_num [v, p, smul_smul])
      (fun t _ => (hdh t).continuousAt.continuousWithinAt) hw.continuousOn
      (fun t _ => hdh t) (by simp [h]) (by norm_num [h])
