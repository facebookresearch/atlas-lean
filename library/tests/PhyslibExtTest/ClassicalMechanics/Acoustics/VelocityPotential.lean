/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ClassicalMechanics.Acoustics.VelocityPotential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for acoustic velocity potentials

Check orientation at negative time and the signs of all three fields of a radiating source.

## i. Overview

The first two examples use constant and affine pressures. In the third, a linear profile makes
the volume flux independent of radius, although the velocity is singular.

## ii. Key results

- The pressure determines a negative time derivative even before the initial instant.
- A constant pressure gradient produces a velocity proportional to time.
- Both terms in the radial velocity contribute at radius two and time three.

## iii. Table of contents

- A. Negative time
- B. Nonconstant source

## iv. References

- `PhyslibExt.ClassicalMechanics.Acoustics.VelocityPotential`
-/

open Acoustics Filter Set
open scoped Topology

/-! ## A. Negative time -/

example : deriv (fun t : ℝ => 7 - 1 / 2 * ∫ _s in (0 : ℝ)..t, (9 : ℝ)) (-1) = -9 / 2 := by
  have h := velocity_potential (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (I := Ioo (-2) 1) Metric.isOpen_ball isOpen_Ioo ordConnected_Ioo (by norm_num)
    (ρ₀ := 2) (p₀ := 5) (c := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => 1) (fun _ _ => 9) (fun _ _ => 0) (fun _ => 7)
    contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
    (by intros; simp) (by intros; simp) (by intros; norm_num) (by intros; simp)
    0 (Metric.mem_ball_self zero_lt_one) (-1) (by norm_num)
  linarith only [h.2.1]

example (v x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y => -(∫ _s in (0 : ℝ)..(-1), inner ℝ v y)) x = v := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) v
  have hp (y) : gradient L y = v := (hasGradientAt_iff_hasFDerivAt.mpr L.hasFDerivAt).gradient
  have h := velocity_potential (Ω := univ) (I := univ) isOpen_univ isOpen_univ
    ordConnected_univ (mem_univ _) (ρ₀ := 1) (p₀ := 1) (c := 1) zero_lt_one zero_lt_one zero_lt_one
    (fun y _ => L y) (fun y _ => L y) (fun _ t => -t • v) (fun _ => 0)
    (L.contDiff.comp contDiff_fst).contDiffOn (L.contDiff.comp contDiff_fst).contDiffOn
    (contDiff_snd.neg.smul contDiff_const).contDiffOn contDiffOn_const
    (by intros; simp [divergence])
    (by intro y _ t _; rw [((hasDerivAt_id' t).fun_neg.smul_const v).deriv, hp]; simp)
    (by intros; simp) (by intros; simp) x (mem_univ _) (-1) (mem_univ _)
  simpa only [one_div, inv_one, one_mul, zero_sub, neg_neg, one_smul, L,
    InnerProductSpace.toDual_apply_apply] using h.1.symm

/-! ## B. Nonconstant source -/

example :
    let φ := fun r t : ℝ => (t - r) / r
    φ 2 3 = 1 / 2 ∧ -2 * deriv (φ 2) 3 = -1 ∧ deriv (fun s => φ s 3) 2 = -3 / 4 := by
  intro φ
  have hflux (t : ℝ) : Tendsto (fun r => 4 * Real.pi * r ^ 2 * deriv (fun s => φ s t) r)
      (𝓝[>] 0) (𝓝 (-(4 * Real.pi) * t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hd := ((hasDerivAt_id' r).const_sub t).fun_div (hasDerivAt_id' r) hr.ne'
    rw [show deriv (fun s => φ s t) r = _ from hd.deriv]
    field_simp
    ring
  have h := point_volume_source (ρ₀ := 2) (c := 1) (by norm_num) zero_lt_one
    φ id (fun t => -(4 * Real.pi) * t) contDiff_id (contDiff_const.mul contDiff_id)
    (by intro r hr t; simp [φ, mul_div_cancel₀ _ hr.ne']) hflux 2 (by norm_num) 3
  dsimp only at h
  rw [h.1, h.2.1, h.2.2, deriv_const_mul_id]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> norm_num
