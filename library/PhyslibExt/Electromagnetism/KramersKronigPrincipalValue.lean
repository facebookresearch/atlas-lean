/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Electromagnetism.KramersKronigArcs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A joint principal value for a boundary response

The arc limits and endpoint corrections give the joint complex principal value.

## i. Overview

The two arc estimates have independent limits. To pass from a large semicircle
centered at ω to the prescribed window `[-R,R]`, each radial cutoff moves by a
fixed amount. Its logarithmic width tends to zero, so a uniform bound suffices.

## ii. Key results

* `ray_shift` controls the change of cutoff on a single ray.
* `principal_value` gives the complex limit with both independent cutoffs.

## iii. Table of contents

* A. Moving the outer endpoints
* B. Complex principal value

## iv. References

* ATLAS, `WantedExt.Physics.kramers_kronig`, task `af_e480caba60fc99952dcbf3d7`.
-/

open Complex Set MeasureTheory Filter
open scoped Real Topology Interval

namespace Electromagnetism.KramersKronig

variable {χ : ℂ → ℂ} {ω ε R : ℝ}

/-! ## A. Moving the outer endpoints -/

/-- Independent inner and outer cutoffs, with the inner radius approaching from above. -/
@[expose] public noncomputable def cutoffs : Filter (ℝ × ℝ) :=
  𝓝[>] (0 : ℝ) ×ˢ atTop

/-- Closed-half-plane continuity gives a continuous frequency trace. -/
public lemma trace_continuous (hc : ContinuousOn χ {z : ℂ | 0 ≤ z.im}) :
    Continuous (fun x : ℝ => χ (x : ℂ)) :=
  hc.comp_continuous continuous_ofReal (fun _ => by simp)

/-- Adjacent logarithmic segments concatenate for every continuous trace. -/
private lemma ray_add {f : ℝ → ℂ} (hf : Continuous f) (a b c : ℝ) :
    ray f a b + ray f b c = ray f a c :=
  intervalIntegral.integral_add_adjacent_intervals
    ((hf.comp Real.continuous_exp).intervalIntegrable _ _)
    ((hf.comp Real.continuous_exp).intervalIntegrable _ _)

/-- A bounded trace integrated between two radii with fixed difference tends to zero. -/
public lemma ray_shift {f : ℝ → ℂ} {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) (d : ℝ) :
    Tendsto (fun R : ℝ => ray f R (R + d)) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => R) atTop atTop := tendsto_id
  have h₁ : Tendsto (fun R : ℝ => 1 + d / R) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := d)).div_atTop ht)
  have h₂ : Tendsto (fun R : ℝ => C * |Real.log (1 + d / R)|) atTop (𝓝 0) := by
    simpa using (h₁.log one_ne_zero).abs.const_mul C
  refine squeeze_zero_norm' ?_ h₂
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-d)] with R hR hd
  have hd' : 0 < R + d := by linarith
  rw [show 1 + d / R = (R + d) / R by rw [add_div, div_self hR.ne'],
    Real.log_div hd'.ne' hR.ne']
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => hf _)

/-- The window centered at zero differs from the two arc terms by short radial segments. -/
private lemma window_identity
    (hd : DifferentiableOn ℂ χ {z : ℂ | 0 < z.im})
    (hc : ContinuousOn χ {z : ℂ | 0 ≤ z.im}) (ω : ℝ) (hε : 0 < ε) (hR : |ω| < R) :
    I * arc χ ω ε - I * arc χ ω R +
       ray (fun t => χ (↑(ω + t))) R (R + -ω) - ray (fun t => χ (↑(ω - t))) R (R + ω) =
      (∫ x in -R..ω - ε, kernel χ ω x) + (∫ x in ω + ε..R, kernel χ ω x) := by
  have hp : Continuous (fun t : ℝ => χ (↑(ω + t))) :=
    (trace_continuous hc).comp (continuous_const.add continuous_id)
  have hm : Continuous (fun t : ℝ => χ (↑(ω - t))) :=
    (trace_continuous hc).comp (continuous_const.sub continuous_id)
  have hRp : 0 < R + -ω := by linarith [le_abs_self ω]
  have hRm : 0 < R + ω := by linarith [neg_le_abs ω]
  have hR' := (abs_nonneg _).trans_lt hR
  rw [← rectangle hd hc ω hε hR', sub_add_eq_add_sub, ray_add hp,
    ← sub_add_eq_sub_sub, ray_add hm, positive_ray χ ω hε hRp,
    negative_ray χ ω hε hRm, show ω + (R + -ω) = R by ring,
    show ω - (R + ω) = -R by ring, intervalIntegral.integral_symm (-R) (ω - ε)]
  ring

/-! ## B. Complex principal value -/

/-- The symmetric principal value is `iπ χ(ω)` with a joint, two-parameter limit.
Only the closed-half-plane continuity, interior holomorphy and decay are needed. -/
public lemma principal_value
    (hd : DifferentiableOn ℂ χ {z : ℂ | 0 < z.im})
    (hc : ContinuousOn χ {z : ℂ | 0 ≤ z.im})
    (hdec : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ z : ℂ, 0 ≤ z.im → ‖χ z‖ ≤ C * (1 + ‖z‖) ^ (-α)) (ω : ℝ) :
    Tendsto (fun p : ℝ × ℝ =>
      (∫ x in -p.2..ω - p.1, kernel χ ω x) + (∫ x in ω + p.1..p.2, kernel χ ω x))
      cutoffs (𝓝 (I * ((π : ℂ) * χ ω))) := by
  obtain ⟨C, α, hC, hα, hb⟩ := hdec
  have hf : Tendsto (fun p : ℝ × ℝ => p.1) cutoffs (𝓝[>] 0) := tendsto_fst
  have hs : Tendsto (fun p : ℝ × ℝ => p.2) cutoffs atTop := tendsto_snd
  have h₁ := ((inner_arc hc ω).comp hf).const_mul I
  have h₂ := ((outer_arc hc ω hα hb).comp hs).const_mul I
  have h₃ := (ray_shift (f := fun t => χ (↑(ω + t))) (C := C)
    (fun t => boundary_bound hC hα hb (ω + t)) (-ω)).comp hs
  have h₄ := (ray_shift (f := fun t => χ (↑(ω - t))) (C := C)
    (fun t => boundary_bound hC hα hb (ω - t)) ω).comp hs
  have h := ((h₁.sub h₂).add h₃).sub h₄
  rw [mul_zero, sub_zero, add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hf.eventually eventually_mem_nhdsWithin,
    hs.eventually (eventually_gt_atTop |ω|)] with p hε hR
  exact window_identity hd hc ω hε hR

end Electromagnetism.KramersKronig
