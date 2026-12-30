/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Optics.FermatEikonal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A straight ray with a transverse variation

At unit speed, vary the first coordinate ray by a quadratic arc in the second direction.

## i. Overview

The branch domain is the open ball of radius two, not all of space. The variation vanishes
at times zero and one. Its scale is large enough that not every parameter is admissible.

## ii. Key results

An example of both local admissibility and stationarity.

## iii. Table of contents

* A. Unit speed in a ball

## iv. References

* `PhyslibExt.Optics.FermatEikonal`
-/

open Set Filter InnerProductSpace
open scoped Topology Gradient ContDiff

/-! ## A. Unit speed in a ball -/

local notation "R³" => EuclideanSpace ℝ (Fin 3)

example :
    let e : R³ := EuclideanSpace.single 0 1
    let v : R³ := EuclideanSpace.single 1 1
    let Y (ε t : ℝ) := t • e + ε • ((12 * t * (1 - t)) • v)
    (∀ᶠ ε in 𝓝 0, MapsTo (Y ε) (Icc 0 1) (Metric.ball 0 2)) ∧
      HasDerivAt (fun ε => ∫ t in (0 : ℝ)..1, ‖derivWithin (Y ε) (Icc 0 1) t‖) 0 0 := by
  intro e v Y
  let τ := toDual ℝ R³ e
  have he : ‖e‖ = 1 := by simp [e]
  have hg (x : R³) : ∇ (⇑τ) x = e :=
    (hasGradientAt_iff_hasFDerivAt.mpr (τ.hasFDerivAt (x := x))).gradient
  have hX : MapsTo (fun t : ℝ => t • e) (Icc 0 1) (Metric.ball 0 2) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, he,
      mul_one]
    exact ht.2.trans_lt (by norm_num)
  have h := Optics.fermat_eikonal_rays (c := fun _ => 1) (τ := τ) contDiff_const
    (fun _ => one_pos) Metric.isOpen_ball τ.contDiff.contDiffOn (by intros; rw [hg, he, div_one])
    one_pos (by fun_prop) hX (by
      intro t ht
      rw [hg, one_pow, one_smul]
      have hd := ((hasDerivAt_id' t).smul_const e).congr_deriv (one_smul ℝ e)
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht))
    (fun t => (12 * t * (1 - t)) • v) (by fun_prop) (by simp) (by simp)
  simpa only [div_one] using h

-- At parameter one the midpoint leaves the ball: the admissibility conclusion must be local.
example :
    let e : R³ := EuclideanSpace.single 0 1
    let v : R³ := EuclideanSpace.single 1 1
    ¬ MapsTo (fun t : ℝ => t • e + (12 * t * (1 - t)) • v) (Icc 0 1) (Metric.ball 0 2) := by
  intro e v h
  have he : ‖e‖ = 1 := by simp [e]
  have hv : ‖v‖ = 1 := by simp [v]
  have hmid := h (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  rw [Metric.mem_ball, dist_zero_right] at hmid
  have htri := norm_sub_le ((1 / 2 : ℝ) • e + (12 * (1 / 2 : ℝ) * (1 - 1 / 2)) • v)
    ((1 / 2 : ℝ) • e)
  rw [add_sub_cancel_left, norm_smul, hv, norm_smul, he] at htri
  norm_num at htri hmid
  linarith
