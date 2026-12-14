/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.CircleMidpoints
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Complex Metric Filter MeasureTheory MathlibExt.CircleMidpoints
open scoped Topology ComplexConjugate

namespace CircleMidpointsTest

variable {X : Type*} [TopologicalSpace X]

private abbrev Represents (f : X → ℂ) := ∃ u v : X → ℂ, Continuous u ∧ Continuous v ∧
  ∀ x, ‖u x‖ = 1 ∧ ‖v x‖ = 1 ∧ f x = (u x + v x)/2
private abbrev Fits (f : X → ℂ) (e : X → ℝ) := ∃ u v : X → ℂ, Continuous u ∧ Continuous v ∧
  ∀ x, ‖u x‖ = 1 ∧ ‖v x‖ = 1 ∧ ‖f x - (u x + v x)/2‖ < e x

-- Crossing zero along a real diameter does not prevent an exact midpoint.
example (h : X → ℝ) (hc : Continuous h) (hb : ∀ x, |h x| ≤ 1) :
    Represents (fun x ↦ (h x : ℂ)) := by
  apply (exact_iff _ (continuous_ofReal.comp hc) (fun x ↦ by simpa using hb x)).mpr
  exact ⟨fun _ ↦ I, continuousOn_const, fun _ _ ↦ ⟨norm_I, by simp⟩⟩

private def leg (t : ℝ) := min (max t 0) 1
private noncomputable def corner (t : ℝ) : ℂ := (leg t : ℂ) + (leg (-t) : ℂ)*I
private lemma corner_cont : Continuous corner := by unfold corner leg; fun_prop
private lemma corner_bound (t : ℝ) : ‖corner t‖ ≤ 1 := by
  by_cases h : 0 ≤ t
  · simp [corner, leg, max_eq_left h, max_eq_right (neg_nonpos.mpr h), Real.norm_eq_abs,
      abs_of_nonneg (le_min h zero_le_one)]
  · have h' := (lt_of_not_ge h).le
    simp [corner, leg, max_eq_right h', max_eq_left (neg_nonneg.mpr h'), Real.norm_eq_abs,
      abs_of_nonneg (le_min (neg_nonneg.mpr h') zero_le_one)]

-- At the vertex of a right angle a continuous unit normal would have to be both real and
-- imaginary. The obstruction persists even though the underlying domain is the real line.
example : ¬ Represents corner := by
  rintro H; obtain ⟨n, hn, spec⟩ := (exact_iff _ corner_cont corner_bound).mp H
  have zero : corner 0 = 0 := by simp [corner, leg]
  have at0 : ‖corner 0‖ < 1 := by simp [zero]
  have hc := hn.continuousAt ((isOpen_lt corner_cont.norm continuous_const).mem_nhds at0)
  have r : (n 0).re = 0 := by
    apply tendsto_nhds_unique (continuous_re.continuousAt.comp hc).continuousWithinAt
      (b := 0) (l := 𝓝[>] (0 : ℝ))
    apply tendsto_const_nhds.congr'; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have eq : corner t = t := by
      simp [corner, leg, max_eq_left ht.1.le, min_eq_left ht.2.le,
        max_eq_right (neg_nonpos.mpr ht.1.le)]
    have orth := (spec t (by simpa [eq, abs_of_pos ht.1] using ht.2)).2
    rw [eq] at orth; simp [ht.1.ne'] at orth; exact orth.symm
  have i : (n 0).im = 0 := by
    apply tendsto_nhds_unique (continuous_im.continuousAt.comp hc).continuousWithinAt
      (b := 0) (l := 𝓝[<] (0 : ℝ))
    apply tendsto_const_nhds.congr'; filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr zero_lt_one)]
      with t ht
    have eq : corner t = ((-t : ℝ) : ℂ)*I := by
      simp [corner, leg, max_eq_right ht.2.le, max_eq_left (neg_nonneg.mpr ht.2.le),
        min_eq_left (show -t ≤ 1 by linarith [ht.1])]
    have orth := (spec t (by rw [eq, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (neg_pos.mpr ht.2)]; linarith [ht.1])).2
    rw [eq] at orth
    simp [Complex.mul_re, Complex.mul_im, ht.2.ne] at orth
    exact orth.symm
  have n0 : n 0 = 0 := Complex.ext r i
  have unit := (spec 0 at0).1; simp [n0] at unit

-- Nevertheless the same corner admits midpoint approximants for *every* positive continuous
-- error budget, including budgets tending to zero towards infinity.
example (e : ℝ → ℝ) (hc : Continuous e) (pos : ∀ t, 0 < e t) : Fits corner e := by
  apply (strict_error_iff _ corner_cont corner_bound _ hc).mpr
  let g (t : ℝ) := corner t + ((e t/2 : ℝ) : ℂ)
  refine ⟨g, corner_cont.add (continuous_ofReal.comp (hc.div_const 2)), fun t ↦ ⟨?_, ?_⟩⟩
  · intro hz; have z := congrArg Complex.re hz
    have hleg : 0 ≤ leg t := le_min (le_max_right ..) zero_le_one
    simp [g, corner] at z; linarith [pos t]
  · simp [g, abs_of_pos (pos t)]; linarith [pos t]

private noncomputable abbrev D := closedBall (0:ℂ) 1
private abbrev diskId (z : D) := (z : ℂ)
private lemma disk_bound (z : D) : ‖diskId z‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property

-- The identity on the closed disk has best uniform midpoint error exactly one. In
-- particular the closure of the equal two-term averages is not the whole closed unit ball.
example (r : ℝ) : Fits diskId (fun _ ↦ r) ↔ 1 < r := by
  classical
  constructor
  · intro H
    obtain ⟨g, hg, spec⟩ := (strict_error_iff diskId continuous_subtype_val disk_bound _
      continuous_const).mp H
    let n (z : D) := -g z / (‖g z‖ : ℂ)
    have cn : Continuous n := hg.neg.div (continuous_ofReal.comp hg.norm)
      (fun z ↦ ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (spec z).1))
    have unit z : ‖n z‖ = 1 := by simp [n, norm_ne_zero_iff.mpr (spec z).1]
    let F (z : ℂ) := if h : z ∈ D then n ⟨z,h⟩ else 0
    have onDisk (z : ℂ) (hz : z ∈ D) : F z = n ⟨z, hz⟩ := dite_eq_left hz
    have CF : ContinuousOn F D := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      rw [show D.domRestrict F = n from funext fun z ↦ onDisk z z.property]; exact cn
    obtain ⟨x, hx, fx⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
      (isCompact_closedBall ..) (convex_closedBall ..) ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩ CF
      (fun z hz ↦ mem_closedBall_zero_iff.mpr (by rw [onDisk z hz, unit]))
    let z : D := ⟨x,hx⟩
    have eq : -g z / (‖g z‖ : ℂ) = x := (onDisk x hx).symm.trans fx
    have pos := norm_pos_iff.mpr (spec z).1
    have gval : g z = -x * (‖g z‖ : ℂ) := by
      have q := (div_eq_iff (ofReal_ne_zero.mpr pos.ne')).mp eq; linear_combination -q
    have xunit : ‖x‖ = 1 := by change n z = x at eq; rw [← eq, unit]
    have close := (spec z).2; change ‖x-g z‖ < r at close
    rw [show x - g z = x * ((1 + ‖g z‖ : ℝ) : ℂ) by push_cast; nth_rw 1 [gval]; ring,
      norm_mul, xunit, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at close
    linarith
  · intro hr; refine ⟨fun _ ↦ 1, fun _ ↦ -1, continuous_const, continuous_const, fun z ↦ ?_⟩
    simpa using (disk_bound z).trans_lt hr

-- Lebl, Basic Analysis II, v6.3, §11.1, Exercise 11.1.9, p. 143. A full turn gives a pair
-- of opposite unit signals with zero integrals, and their midpoint vanishes at every time.
example : ∃ u v : ℝ → ℂ, Continuous u ∧ Continuous v ∧ (∫ t in 0..1, u t) = 0 ∧
    (∫ t in 0..1, v t) = 0 ∧ ∀ t, ‖u t‖ = 1 ∧ ‖v t‖ = 1 ∧ (u t + v t)/2 = 0 := by
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let u (t : ℝ) := Complex.exp (c*t)
  have hc : c ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have cu : Continuous u := by dsimp [u]; fun_prop
  have mean : (∫ t in 0..1, u t) = 0 := by
    dsimp only [u]; rw [integral_exp_mul_complex hc]; simp [c, Complex.exp_two_pi_mul_I]
  refine ⟨u, fun t ↦ -u t, cu, cu.neg, mean, by simp [intervalIntegral.integral_neg, mean], ?_⟩
  intro t; have hu : ‖u t‖ = 1 := by simp [u, c, Complex.norm_exp, Complex.mul_re]
  simp [hu]

end CircleMidpointsTest
