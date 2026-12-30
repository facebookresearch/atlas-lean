/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.HeatHalfLine
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set Topology
open MathlibExt.Analysis.PDE

-- A stationary field with a corner in its extension to negative x. The right slope is +1,
-- not the outward slope -1, and the forcing is nonzero.
example (k : ℝ) (hk : 0 < k) :
    IsHalfLineHeatSolution k (fun _ x => k * Real.sin x) Real.sin (fun _ => 0) (fun _ => 1)
      (fun _ x => Real.sin |x|) := by
  have hx (x : ℝ) (h : 0 < x) : HasDerivAt (fun y => Real.sin |y|) (Real.cos x) x := by
    apply (Real.hasDerivAt_sin x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact congrArg Real.sin (abs_of_pos hy)
  have hxx (x : ℝ) (h : 0 < x) :
      HasDerivAt (deriv (fun y => Real.sin |y|)) (-Real.sin x) x := by
    apply (Real.hasDerivAt_cos x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy using (hx y hy).deriv
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, continuousOn_const, continuousOn_const, ?_, ?_⟩
  · intro t _ x h
    refine ⟨(hasDerivAt_const t _).differentiableAt, (hx x h).differentiableAt,
      (hxx x h).differentiableAt, ?_⟩
    rw [deriv_const, (hxx x h).deriv, mul_neg, zero_sub, neg_neg]
  · simp only [deriv_const, continuousOn_const]
  · exact (Real.continuous_cos.comp continuous_snd).continuousOn.congr fun z hz =>
      (hx z.2 hz.2).deriv
  · exact (Real.continuous_sin.comp continuous_snd).neg.continuousOn.congr fun z hz =>
      (hxx z.2 hz.2).deriv
  · intro x h
    dsimp only
    rw [abs_of_pos h]
    exact ⟨rfl, tendsto_const_nhds⟩
  · intro t _
    refine ⟨by simp, ?_⟩
    have h : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    exact h.hasDerivWithinAt.congr (fun x hx => congrArg Real.sin (abs_of_pos hx)) (by simp)
  · intro T _
    exact integrableOn_const (by simp [Real.volume_Ioo])
  · intro ε hε
    refine ⟨1, fun x h => ?_⟩
    simp only [abs_of_nonneg h, one_mul]
    have hbound := (Real.abs_sin_le_one x).trans (Real.one_le_exp (mul_nonneg hε.le (sq_nonneg x)))
    exact ⟨hbound, fun _ _ => hbound⟩

-- For this decaying mode, u_t = -u and u_xx = -u. The source tests the sign of u_t.
example (k : ℝ) (hk : 0 < k) :
    IsHalfLineHeatSolution k (fun t x => (k - 1) * Real.exp (-t) * Real.sin x) Real.sin
      (fun _ => 0) (fun t => Real.exp (-t)) (fun t x => Real.exp (-t) * Real.sin x) := by
  have ht (t x : ℝ) : HasDerivAt (fun s => Real.exp (-s) * Real.sin x)
      (-(Real.exp (-t) * Real.sin x)) t := by
    simpa using (hasDerivAt_id' t).neg.exp.mul_const (Real.sin x)
  have hx (t x : ℝ) : HasDerivAt (fun y => Real.exp (-t) * Real.sin y)
      (Real.exp (-t) * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul _
  have hxx (t x : ℝ) : HasDerivAt (deriv fun y => Real.exp (-t) * Real.sin y)
      (Real.exp (-t) * -Real.sin x) x := by
    rw [deriv_const_mul_field', Real.deriv_sin]
    exact (Real.hasDerivAt_cos x).const_mul _
  have hq : Continuous (fun t => Real.exp (-t)) := by fun_prop
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, continuousOn_const, hq.continuousOn, ?_, ?_⟩
  · intro t _ x _
    refine ⟨(ht t x).differentiableAt, (hx t x).differentiableAt, (hxx t x).differentiableAt, ?_⟩
    rw [(ht t x).deriv, (hxx t x).deriv]
    ring
  · simp only [fun t x => (ht t x).deriv]
    fun_prop
  · simp only [fun t x => (hx t x).deriv]
    fun_prop
  · simp only [fun t x => (hxx t x).deriv]
    fun_prop
  · intro x _
    refine ⟨by simp, ?_⟩
    have h : Continuous (fun t => Real.exp (-t) * Real.sin x) := hq.mul continuous_const
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  · intro t _
    refine ⟨by simp, ?_⟩
    simpa using (hx t 0).hasDerivWithinAt (s := Ioi 0)
  · intro T _
    exact hq.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · intro ε hε
    refine ⟨1, fun x _ => ?_⟩
    rw [one_mul]
    have hbound := (Real.abs_sin_le_one x).trans (Real.one_le_exp (mul_nonneg hε.le (sq_nonneg x)))
    refine ⟨hbound, fun t h => ?_⟩
    dsimp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdecay := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.le)
    exact (mul_le_of_le_one_left (abs_nonneg _) hdecay).trans hbound

-- The recorded value is the actual derivative from the right.
example {k f g p q u} (h : IsHalfLineHeatSolution k f g p q u) {t : ℝ} (ht : 0 < t) :
    derivWithin (u t) (Ioi 0) 0 = q t := by
  obtain ⟨_, _, _, _, _, _, htrace, _⟩ := h
  exact (htrace t ht).2.derivWithin (uniqueDiffWithinAt_Ioi 0)

-- The bound covers x = 0 with a single constant for the entire positive time axis.
example {k f g p q u} (h : IsHalfLineHeatSolution k f g p q u) :
    ∃ C : ℝ, ∀ t > 0, |p t| ≤ C := by
  obtain ⟨_, _, _, _, _, _, htrace, _, _, _, hgrowth⟩ := h
  obtain ⟨C, hC⟩ := hgrowth 1 one_pos
  refine ⟨C, fun t ht => ?_⟩
  simpa [(htrace t ht).1] using (hC 0 le_rfl).2 t ht
