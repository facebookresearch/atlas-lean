/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.UnivalentClassSSharedDefs
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.KoebeQuarter
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local estimates for holomorphic injections on the disk

Translate and rescale the source and target to use the second coefficient and omitted-value
bounds on disks centered at arbitrary points.
-/

public section

open Metric Set
open scoped Topology
open MathlibExt.Analysis.UnivalentClassSShared
open MathlibExt.Analysis.Complex.KoebeQuarterWanted

namespace Complex

variable {f : ℂ → ℂ} {a : ℂ} {r : ℝ}

private lemma affine_normalization (hf : DifferentiableOn ℂ f (ball 0 1))
    (hi : InjOn f (ball 0 1)) (hr : 0 < r) (hra : ‖a‖ + r ≤ 1) :
    IsNormalizedUnivalent (fun z => (f (a + r * z) - f a) / (deriv f a * r)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, deriv (fun t => (f (a + r * t) - f a) / (deriv f a * r)) z =
        deriv f (a + r * z) / deriv f a := by
  have ha : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hn := deriv_ne_zero_of_injOn isOpen_ball hf hi ha
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hm : MapsTo (fun z : ℂ => a + r * z) (ball 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (add_lt_add_right (mul_lt_of_lt_one_right hr hz) _).trans_le hra
  have hd : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun t => (f (a + r * t) - f a) / (deriv f a * r))
        (deriv f (a + r * z) / deriv f a) z := by
    intro z hz
    have he := ((hf.hasDerivAt (isOpen_ball.mem_nhds (hm hz))).comp z
      (((hasDerivAt_id' z).const_mul (r : ℂ)).const_add a)).sub_const (f a)
    simpa [Function.comp_def, mul_div_mul_right _ _ hr'] using he.div_const (deriv f a * r)
  refine ⟨⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, ?_, by simp, ?_⟩,
    fun z hz => (hd z hz).deriv⟩
  · intro x hx y hy hxy
    have h := hi (hm hx) (hm hy) (sub_left_inj.mp ((div_left_inj₀ (mul_ne_zero hn hr')).mp hxy))
    exact mul_left_cancel₀ hr' (add_left_cancel h)
  · rw [(hd 0 (mem_ball_self zero_lt_one)).deriv]
    simp [hn]

/-- The logarithmic derivative of the derivative of a holomorphic injection on the unit disk
is bounded by four divided by the distance to the boundary. -/
theorem norm_preSchwarzian_le (hf : DifferentiableOn ℂ f (ball 0 1))
    (hi : InjOn f (ball 0 1)) (ha : a ∈ ball (0 : ℂ) 1) :
    ‖deriv (deriv f) a / deriv f a‖ ≤ 4 / (1 - ‖a‖) := by
  let d := 1 - ‖a‖
  have hd : 0 < d := sub_pos.mpr (mem_ball_zero_iff.mp ha)
  obtain ⟨⟨hg, hgi, hg0, hg1⟩, he⟩ :=
    affine_normalization hf hi hd (a := a) (by dsimp [d]; linarith)
  have hb := koebe_bieberbach _ hg hgi hg0 hg1
  have hderiv := (hf.deriv isOpen_ball).hasDerivAt (isOpen_ball.mem_nhds ha)
  have haux : HasDerivAt (fun t : ℂ => deriv f (a + d * t) / deriv f a)
      (deriv (deriv f) a / deriv f a * d) 0 := by
    have heq : a + (d : ℂ) * 0 = a := by simp
    have hl := hderiv.comp_of_eq 0 (((hasDerivAt_id' (0 : ℂ)).const_mul (d : ℂ)).const_add a)
      heq.symm
    simpa [Function.comp_def, div_mul_eq_mul_div] using hl.div_const (deriv f a)
  have h2 := haux.congr_of_eventuallyEq (Filter.eventually_of_mem
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) he)
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, h2.deriv,
    norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hd] at hb
  exact (le_div_iff₀ hd).mpr hb

/-- If `f` is a holomorphic injection on the open unit disk with `f(0) = 0` and `f'(0) = 1`,
then `‖f'(a) / f(a)‖ ≤ 12 / (1 - ‖a‖)` for `1/3 ≤ ‖a‖ < 1`. -/
theorem norm_logDeriv_le_of_normalizedUnivalent (hf : IsNormalizedUnivalent f)
    (ha : a ∈ ball (0 : ℂ) 1) (ha' : 1 / 3 ≤ ‖a‖) :
    ‖deriv f a / f a‖ ≤ 12 / (1 - ‖a‖) := by
  obtain ⟨hd, hi, hf0, _⟩ := hf
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have ha1 := mem_ball_zero_iff.mp ha
  let r := (1 - ‖a‖) / 3
  have hr : 0 < r := by unfold r; linarith
  have hra : ‖a‖ + r ≤ 1 := by unfold r; linarith
  have hfa : f a ≠ 0 := fun e => by
    have := hi ha h0 (e.trans hf0.symm)
    rw [this, norm_zero] at ha'
    linarith
  have hdf := deriv_ne_zero_of_injOn isOpen_ball hd hi ha
  have hn : deriv f a * (r : ℂ) ≠ 0 := mul_ne_zero hdf (ofReal_ne_zero.mpr hr.ne')
  obtain ⟨⟨hg, hgi, hg0, hg1⟩, _⟩ := affine_normalization hd hi hr hra
  have hlow : 1 / 4 ≤ ‖-f a / (deriv f a * (r : ℂ))‖ := by
    by_contra! h
    obtain ⟨z, hz, hz'⟩ := koebe_quarter _ hg hgi hg0 hg1 (mem_ball_zero_iff.mpr h)
    have hsmall : ‖(r : ℂ) * z‖ < r := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hz)
    have hm : a + r * z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
      ((norm_add_le _ _).trans_lt (by linarith))
    have he := (div_left_inj₀ hn).mp hz'
    have he' : f (a + r * z) = f 0 := by rw [hf0]; exact sub_eq_neg_self.mp he
    have heq := hi hm h0 he'
    have hn' : ‖a‖ = ‖(r : ℂ) * z‖ := by rw [eq_neg_of_add_eq_zero_left heq, norm_neg]
    unfold r at hsmall hn'
    linarith
  rw [norm_div, norm_neg, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr,
    le_div_iff₀ (mul_pos (norm_pos_iff.mpr hdf) hr)] at hlow
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr hfa) (sub_pos.mpr ha1)]
  unfold r at hlow
  linarith

end Complex
