/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.DownwardControl
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Checks for downward control

A constant wave forcing produces a nonzero, height-independent vertical velocity.

## i. Overview

Use unit radius and scale height, angular speed `1/2`, and forcing `G = 1`. Only the
latitude factor varies in the product inside the derivative.

## ii. Key results

The vertical mass flux vanishes at infinity although the velocity is positive and constant
in height. The forcing integral itself has zero latitude derivative.

## iii. Table of contents

* A. Constant forcing

## iv. References

* `PhyslibExt.EarthScience.DownwardControl`

## A. Constant forcing
-/

open DownwardControl MeasureTheory Real Set Filter Topology

private lemma constant_weights (I : Set ℝ) (z c : ℝ) : weights I 1 z (fun _ _ => c) := by
  have h : IntegrableOn (fun s => density 1 s * c) (Ioi z) := by
    simpa only [IntegrableOn, density, div_one] using (integrableOn_exp_neg_Ioi z).mul_const c
  refine ⟨fun _ _ => h, fun l u _ _ => ?_⟩
  exact (intervalIntegral_tendsto_integral_Ioi z h tendsto_id).tendstoUniformlyOn_const (Icc l u)

/-- A constant forcing tests the derivative of the cosine divided by the Coriolis parameter. -/
example {x z : ℝ} (hx : x ∈ Ioo 0 (π / 2)) (hz : 0 < z) :
    1 / (sin x ^ 2 * cos x) =
      -1 / (exp (-z) * cos x) * deriv (fun y => cos y / sin y * exp (-z)) x := by
  let I := Ioo 0 (π / 2)
  let V (y _s : ℝ) := -1 / sin y
  let W (y _s : ℝ) := 1 / (sin y ^ 2 * cos y)
  have sn (y : ℝ) (hy : y ∈ I) := sin_pos_of_pos_of_lt_pi hy.1 (hy.2.trans (half_lt_self pi_pos))
  have cs (y : ℝ) (hy : y ∈ I) := cos_pos_of_mem_Ioo
    (show y ∈ Ioo (-(π / 2)) (π / 2) from ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hy.1, hy.2⟩)
  have cv : ContDiffOn ℝ 1 (Function.uncurry V) (I ×ˢ Ioi 0) :=
    contDiffOn_const.div contDiffOn_fst.sin (fun p hp => (sn p.1 hp.1).ne')
  have cw : ContDiffOn ℝ 1 (Function.uncurry W) (I ×ˢ Ioi 0) :=
    contDiffOn_const.div ((contDiffOn_fst.sin.pow 2).mul contDiffOn_fst.cos)
      (fun p hp => (mul_pos (sq_pos_of_pos (sn p.1 hp.1)) (cs p.1 hp.1)).ne')
  have mass (y : ℝ) (hy : y ∈ I) (s : ℝ) :
      deriv (fun t => V t s * cos t) y / (1 * cos y) +
      deriv (fun t => density 1 t * W y t) s / density 1 s = 0 := by
    have ds := (sn y hy).ne'
    have dc := (cs y hy).ne'
    have dv := ((hasDerivAt_const y (-1 : ℝ)).fun_div (hasDerivAt_sin y) ds).fun_mul
      (hasDerivAt_cos y)
    have dw := (hasDerivAt_id' s).fun_neg.exp.mul_const (W y s)
    simp only [density, div_one, V, W] at dw ⊢
    rw [dv.deriv, dw.deriv]
    field_simp
    linear_combination sin_sq_add_cos_sq y
  have top (y : ℝ) : Tendsto (fun s => density 1 s * W y s) atTop (𝓝 0) := by
    simpa only [density, div_one, W, zero_mul] using
      tendsto_exp_neg_atTop_nhds_zero.mul_const (W y 0)
  have h := diagnosis (G := fun _ _ => 1) isOpen_Ioo ordConnected_Ioo (Or.inl (Subset.refl I))
    1 (1 / 2) zero_lt_one (by norm_num) zero_lt_one V W contDiffOn_const cv cw
    (by intro y hy s _; norm_num [coriolis, V]; field_simp [(sn y hy).ne'])
    (fun y hy s _ => mass y hy s) (fun y _ => top y)
    (fun s _ => ⟨constant_weights I s 1, by simpa only [deriv_const] using constant_weights I s 0⟩)
    x hx hz
  simpa only [W, density, div_one, one_mul, coriolis, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    tail, mul_one, integral_exp_neg_Ioi] using h
