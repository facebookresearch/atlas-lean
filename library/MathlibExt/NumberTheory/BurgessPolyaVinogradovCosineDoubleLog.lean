/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine.Series
public import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine.ZetaLine
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import MathlibExt.NumberTheory.LSeries.PrimeLog
import MathlibExt.NumberTheory.PrimeCounting.Uniform.CharacterDisk

/-!
# A bound with coefficient `2 * K` for the cosine-weighted sum over primes

Suppose the mean of `|cos t - K|` over `[0, 2π]` is `1 - K`. For `0 < α ≤ 1` and real `τ`,
the sum of `|cos (τ * log p) - K| / p` over the primes `p ≤ exp (1 / α)` is at most
`(1 - K) * log (1 / α) + 2 * K * log (log (|τ| + 3)) + 7.27`, and at most
`(1 - K) * log (1 / α) + 2 * K * log (8 + log (|τ| + 3)) + 6.07`.
-/

open Real

namespace MetaMathlibExt

namespace CosPrimes

open ZetaTruncation (weight weight_nonneg log_series)

noncomputable section

private def L (t : ℝ) : ℝ := log (|t| + 3)
private def z (x t : ℝ) : ℂ := 1 + x + t * Complex.I
private def Z (x t : ℝ) : ℝ := log ‖riemannZeta (z x t)‖
private def W (x K t : ℝ) : ℝ := ∑' n : ℕ, weight x n * (|cos (t * log n) - K| - (1 - K))
private def Mean (K : ℝ) : Prop := (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - K| = 1 - K

private theorem k_bounds {K : ℝ} (hk : Mean K) : 0.32 ≤ K ∧ K ≤ 0.33 := by
  refine ⟨(AbsoluteCosine.shift_bounds hk).1, ?_⟩
  have hp := pi_pos
  have hT : 0 < 2 * π := by positivity
  let f (u : ℝ) := |cos u - K|
  have hc : Continuous f := (continuous_cos.sub continuous_const).abs
  have hi (a b : ℝ) := hc.intervalIntegrable a b (μ := MeasureTheory.volume)
  have hm : ∫ t in (0 : ℝ)..2 * π, f t = 2 * π * (1 - K) := by
    unfold Mean at hk
    rw [← hk, mul_inv_cancel_left₀ hT.ne']
  let a := 2 * (π / 5)
  let b := 2 * π - a
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := by unfold b a; linarith
  have hb : b ≤ 2 * π := by unfold b; linarith
  have ht : 0.95 ≤ sin a := by
    have hs := sin_nonneg_of_nonneg_of_le_pi ha.le (by unfold a; linarith)
    have he : cos a = 2 * ((1 + √5) / 4) ^ 2 - 1 := by
      rw [show a = 2 * (π / 5) by rfl, cos_two_mul, cos_pi_div_five]
    have hq := sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have hv : 2.23 ≤ √5 ∧ √5 ≤ 2.237 := by
      constructor <;> nlinarith [sqrt_nonneg (5 : ℝ)]
    have hu : 0 ≤ cos a ∧ cos a ≤ 0.31 := by constructor <;> nlinarith [hv.1, hv.2]
    nlinarith [hu.1, hu.2, sin_sq_add_cos_sq a]
  have low (x y : ℝ) (hxy : x ≤ y) : sin y - sin x - (y - x) * K ≤ ∫ u in x..y, f u := by
    have h1 := intervalIntegral.integral_mono_on hxy
      ((continuous_cos.sub (continuous_const (y := K))).intervalIntegrable x y) (hi x y)
      (fun u _ => le_abs_self (cos u - K))
    simp only [Pi.sub_apply] at h1
    rwa [intervalIntegral.integral_sub (continuous_cos.intervalIntegrable x y)
      intervalIntegrable_const, integral_cos, intervalIntegral.integral_const,
      smul_eq_mul] at h1
  have mid : (b - a) * K - (sin b - sin a) ≤ ∫ u in a..b, f u := by
    have h1 := intervalIntegral.integral_mono_on hab
      (((continuous_const (y := K)).sub continuous_cos).intervalIntegrable a b) (hi a b)
      (fun u _ => by
        change K - cos u ≤ |cos u - K|
        rw [← neg_sub]
        exact neg_le_abs _)
    simp only [Pi.sub_apply] at h1
    rwa [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_cos.intervalIntegrable a b), integral_cos,
      intervalIntegral.integral_const, smul_eq_mul] at h1
  have hh := add_le_add (add_le_add (low 0 a ha.le) mid) (low b (2 * π) hb)
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _), hm,
    sin_zero, sin_two_pi, show sin b = -sin a by
      rw [show b = 2 * π - a by rfl, sin_sub, sin_two_pi, cos_two_pi]; ring] at hh
  unfold b a at hh
  apply le_of_mul_le_mul_left _ hp
  unfold a at ht
  linarith [pi_lt_d4]

section Landau
open Complex Metric Set Filter Topology MeasureTheory
-- The zero removal follows `MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion`,
-- with other radii.
private lemma norm_le_of_forall_mem_sphere {f : ℂ → ℂ} {s0 : ℂ} {R C : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall s0 R)) (hC : ∀ z ∈ sphere s0 R, ‖f z‖ ≤ C) :
    ∀ z ∈ closedBall s0 R, ‖f z‖ ≤ C := by
  intro z hz
  have hd : DiffContOnCl ℂ f (ball s0 R) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball s0 hR.ne']
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
  · rwa [frontier_ball s0 hR.ne']
  · rwa [closure_ball s0 hR.ne']

private lemma norm_deriv_div_le {g : ℂ → ℂ} {s0 s : ℂ} {R M : ℝ} (hR : R = 0.96) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (closedBall s0 R))
    (hg0 : ∀ z ∈ closedBall s0 (12 * R / 25), g z ≠ 0)
    (hB : ∀ z ∈ sphere s0 R, ‖g z‖ ≤ Real.exp M * ‖g s0‖)
    (hs : s ∈ closedBall s0 0.04) :
    ‖deriv g s / g s‖ ≤ 6 * M := by
  have hp : 0 < R := by linarith
  have hball : ∀ z ∈ closedBall s0 R, ‖g z‖ ≤ Real.exp M * ‖g s0‖ :=
    norm_le_of_forall_mem_sphere hp hg hB
  set r := 12 * R / 25 with hr
  have hr0 : 0 < r := by positivity
  have hsub : ball s0 r ⊆ ball s0 R := ball_subset_ball (by linarith)
  have hgo : DifferentiableOn ℂ g (ball s0 R) := hg.mono ball_subset_closedBall
  have hdg : DifferentiableOn ℂ (deriv g) (ball s0 R) := hgo.deriv isOpen_ball
  have hg0' : ∀ z ∈ ball s0 r, g z ≠ 0 := fun z hz => hg0 z (ball_subset_closedBall hz)
  have hq : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s0 r) :=
    (hdg.mono hsub).div (hgo.mono hsub) hg0'
  obtain ⟨L, hL⟩ := hq.isExactOn_ball
  have hs0 : s0 ∈ ball s0 r := mem_ball_self hr0
  have hgs0 : g s0 ≠ 0 := hg0' s0 hs0
  -- `g * exp (-L)` is constant on the ball
  have hderiv : ∀ z ∈ ball s0 r, HasDerivAt (fun w => g w * Complex.exp (-L w)) 0 z := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      (hgo.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    have h := hgz.mul ((hL z hz).neg.cexp)
    convert h using 1
    have : g z ≠ 0 := hg0' z hz
    field_simp
    ring
  have hdiff : DifferentiableOn ℂ (fun w => g w * Complex.exp (-L w)) (ball s0 r) :=
    fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt
  have hconst : ∀ z ∈ ball s0 r, g z * Complex.exp (-L z) = g s0 * Complex.exp (-L s0) :=
    fun z hz => isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s0 r).isPreconnected hdiff
      (fun w hw => (hderiv w hw).deriv) hz hs0
  set h : ℂ → ℂ := fun z => L z - L s0 with hh
  have hexp : ∀ z ∈ ball s0 r, Complex.exp (h z) = g z / g s0 := by
    intro z hz
    have h1 := hconst z hz
    rw [Complex.exp_neg, Complex.exp_neg] at h1
    simp only [hh, Complex.exp_sub]
    rw [div_eq_div_iff (Complex.exp_ne_zero _) hgs0]
    field_simp at h1
    linear_combination -h1
  have hre : ∀ z ∈ ball s0 r, (h z).re ≤ M := by
    intro z hz
    have h1 : Real.exp (h z).re = ‖g z‖ / ‖g s0‖ := by
      rw [← Complex.norm_exp, hexp z hz, norm_div]
    have h2 : ‖g z‖ / ‖g s0‖ ≤ Real.exp M := by
      rw [div_le_iff₀ (norm_pos_iff.mpr hgs0)]
      exact hball z (ball_subset_closedBall (hsub hz))
    rw [← h1] at h2
    exact Real.exp_le_exp.mp h2
  have hLd : ∀ z ∈ ball s0 r, HasDerivAt h (deriv g z / g z) z :=
    fun z hz => (hL z hz).sub_const _
  have hhd : DifferentiableOn ℂ h (ball s0 r) :=
    fun z hz => (hLd z hz).differentiableAt.differentiableWithinAt
  -- Borel–Carathéodory
  have hBC : ∀ z ∈ ball s0 r, ‖h z‖ ≤ 2 * M * ‖z - s0‖ / (r - ‖z - s0‖) := by
    intro z hz
    set H : ℂ → ℂ := fun w => h (s0 + w) with hH
    have hmaps : MapsTo (fun w : ℂ => s0 + w) (ball 0 r) (ball s0 r) := by
      intro w hw
      simpa [mem_ball, Complex.dist_eq] using hw
    have hHd : DifferentiableOn ℂ H (ball 0 r) :=
      hhd.comp ((differentiable_const s0).add differentiable_id).differentiableOn hmaps
    have hHm : MapsTo H (ball 0 r) {w | w.re ≤ M} := fun w hw => hre _ (hmaps hw)
    have hH0 : H 0 = 0 := by simp [hH, hh]
    have hzw : z - s0 ∈ ball (0 : ℂ) r := by simpa [mem_ball, Complex.dist_eq] using hz
    have := Complex.borelCaratheodory_zero hM hHd hHm hr0 hzw hH0
    simpa [hH] using this
  have hs' : ‖s - s0‖ ≤ 0.04 := by simpa [mem_closedBall, Complex.dist_eq] using hs
  have hs0' : s ∈ ball s0 r := by rw [mem_ball, Complex.dist_eq]; linarith
  have hb : ‖h s‖ ≤ 0.2 * M := by
    refine (hBC s hs0').trans ?_
    rw [div_le_iff₀ (by linarith)]
    rw [hr, hR]; nlinarith
  have hsub' : ball s 0.42 ⊆ ball s0 r := by
    intro w hw
    rw [mem_ball] at hw ⊢
    rw [← Complex.dist_eq] at hs'
    linarith [dist_triangle w s s0]
  have hb' : ∀ z ∈ ball s 0.42, ‖h z - h s‖ ≤ 2 * (1.2 * M) * ‖z - s‖ / (0.42 - ‖z - s‖) := by
    intro z hz
    let H : ℂ → ℂ := fun w => h (s + w) - h s
    have hm : MapsTo (fun w : ℂ => s + w) (ball 0 0.42) (ball s0 r) := by
      intro w hw; apply hsub'; simpa [mem_ball, Complex.dist_eq] using hw
    have hd : DifferentiableOn ℂ H (ball 0 0.42) :=
      (hhd.comp ((differentiable_const s).add differentiable_id).differentiableOn hm).sub_const _
    have he : MapsTo H (ball 0 0.42) {w | w.re ≤ 1.2 * M} := by
      intro w hw
      change (h (s + w) - h s).re ≤ _
      rw [Complex.sub_re]
      linarith [hre _ (hm hw), neg_le_abs (h s).re, Complex.abs_re_le_norm (h s)]
    have hz' : z - s ∈ ball (0 : ℂ) 0.42 := by simpa [mem_ball, Complex.dist_eq] using hz
    simpa [H] using
      Complex.borelCaratheodory_zero (by positivity) hd he (by norm_num) hz' (by simp [H])
  have hcl : DiffContOnCl ℂ (fun z => h z - h s) (ball s 0.02) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball s (by norm_num)]
    exact (hhd.mono ((closedBall_subset_ball (by norm_num : (0.02:ℝ) < 0.42)).trans
      hsub')).sub_const _
  have hsph : ∀ z ∈ sphere s 0.02, ‖h z - h s‖ ≤ 0.12 * M := by
    intro z hz
    have h1 := hb' z (by rw [mem_ball]; linarith [mem_sphere.mp hz])
    rw [mem_sphere, Complex.dist_eq] at hz
    rw [hz] at h1; exact h1.trans (by norm_num; linarith)
  have hh' := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hcl hsph
  rw [((hLd s hs0').sub_const _).deriv] at hh'
  exact hh'.trans (by norm_num; linarith)

-- Removing a zero `ρ` of `f`: the slope function `dslope f ρ` is holomorphic wherever `f` is, and
-- `f z = (z - ρ) * dslope f ρ z` for every `z`.
private lemma differentiableOn_dslope_and_eq {f : ℂ → ℂ} {s0 ρ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall s0 R)) (hρ : ρ ∈ closedBall s0 (12 * R / 25))
    (hfρ : f ρ = 0) :
    DifferentiableOn ℂ (dslope f ρ) (closedBall s0 R) ∧ ∀ z, f z = (z - ρ) * dslope f ρ z := by
  constructor
  · have hρ' : ρ ∈ ball s0 R := by
      rw [mem_closedBall] at hρ
      rw [mem_ball]
      linarith
    exact (differentiableOn_dslope (closedBall_mem_nhds_of_mem hρ')).2 hf
  · intro z
    have := sub_smul_dslope f ρ z
    rw [hfρ, sub_zero, smul_eq_mul] at this
    exact this.symm

-- Logarithmic derivative of `(z - ρ) * f₁ z`.
private lemma deriv_div_eq {f f1 : ℂ → ℂ} {ρ s : ℂ} (hfz : ∀ z, f z = (z - ρ) * f1 z)
    (hf1 : DifferentiableAt ℂ f1 s) (hsρ : s ≠ ρ) (hf1s : f1 s ≠ 0) :
    deriv f s / f s = 1 / (s - ρ) + deriv f1 s / f1 s := by
  have hfeq : f = fun z => (z - ρ) * f1 z := funext hfz
  have hd : deriv f s = f1 s + (s - ρ) * deriv f1 s := by
    rw [hfeq]
    have := ((hasDerivAt_id s).sub_const ρ).mul hf1.hasDerivAt
    simp only [id, one_mul] at this
    exact this.deriv
  have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
  rw [hd, hfz s]
  field_simp

-- `Re (1 / w) > 0` when `Re w > 0`.
private lemma re_one_div_pos {w : ℂ} (hw : 0 < w.re) : 0 < (1 / w).re := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  rw [one_div, Complex.inv_re]
  exact div_pos hw (Complex.normSq_pos.mpr hw0)
private lemma norm_dslope_le_twelve_thirteenths {f f1 : ℂ → ℂ} {s0 ρ : ℂ} {R A : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ closedBall s0 (12 * R / 25)) (hfz : ∀ z, f z = (z - ρ) * f1 z)
    (hB : ∀ z ∈ sphere s0 R, ‖f z‖ ≤ A * ‖f s0‖) (hA : 0 ≤ A) :
    ∀ z ∈ sphere s0 R, ‖f1 z‖ ≤ (A / (13 / 12)) * ‖f1 s0‖ := by
  intro z hz
  rw [mem_closedBall, Complex.dist_eq] at hρ
  rw [mem_sphere, Complex.dist_eq] at hz
  have hzρ : 13 * R / 25 ≤ ‖z - ρ‖ := by
    have : ‖z - s0‖ ≤ ‖z - ρ‖ + ‖ρ - s0‖ := by
      calc ‖z - s0‖ = ‖(z - ρ) + (ρ - s0)‖ := by ring_nf
        _ ≤ ‖z - ρ‖ + ‖ρ - s0‖ := norm_add_le _ _
    linarith
  have h1 : ‖z - ρ‖ * ‖f1 z‖ ≤ A * (‖s0 - ρ‖ * ‖f1 s0‖) := by
    have := hB z (by rw [mem_sphere, Complex.dist_eq]; exact hz)
    rw [hfz z, hfz s0, norm_mul, norm_mul] at this
    exact this
  have h2 : ‖s0 - ρ‖ ≤ 12 * R / 25 := by rw [norm_sub_rev]; exact hρ
  have h3 : A * (‖s0 - ρ‖ * ‖f1 s0‖) ≤ A * (12 * R / 25 * ‖f1 s0‖) := by
    gcongr
  have h4 : 13 * R / 25 * ‖f1 z‖ ≤ ‖z - ρ‖ * ‖f1 z‖ := by gcongr
  have h5 : 13 * R / 25 * ‖f1 z‖ ≤ 13 * R / 25 * ((A / (13 / 12)) * ‖f1 s0‖) := by
    calc 13 * R / 25 * ‖f1 z‖ ≤ A * (12 * R / 25 * ‖f1 s0‖) := h4.trans (h1.trans h3)
      _ = 13 * R / 25 * ((A / (13 / 12)) * ‖f1 s0‖) := by ring
  exact le_of_mul_le_mul_left h5 (by positivity)

-- A bound `‖f z‖ ≤ A * ‖f s0‖` on the circle forces `1 ≤ A` (maximum modulus at the centre).
private lemma one_le_of_norm_le_mul {f : ℂ → ℂ} {s0 : ℂ} {R A : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall s0 R)) (hf0 : f s0 ≠ 0)
    (hB : ∀ z ∈ sphere s0 R, ‖f z‖ ≤ A * ‖f s0‖) : 1 ≤ A := by
  have := norm_le_of_forall_mem_sphere hR hf hB s0 (mem_closedBall_self hR.le)
  have hpos : 0 < ‖f s0‖ := norm_pos_iff.mpr hf0
  nlinarith

private lemma transfer {v : ℂ} {u : ℝ} (hv : 0 < v.re) (hu : 0 < u)
    (hb : u * (1 / (v + u)).re ≤ 7 / 8) : (1 / v).re ≤ 8 * (1 / (v + u)).re := by
  have h1 : 0 < Complex.normSq v := Complex.normSq_pos.mpr (by intro h; simp [h] at hv)
  have h2 : 0 < Complex.normSq (v + u) := Complex.normSq_pos.mpr (by
    intro h; have := congrArg Complex.re h; simp at this; linarith)
  have h : (1 / v).re ≤ (1 / (v + u)).re * (1 + u * (1 / v).re) := by
    simp only [one_div, Complex.inv_re]
    field_simp
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero]
    nlinarith [mul_nonneg hu.le (sq_nonneg v.im)]
  nlinarith [mul_le_mul_of_nonneg_right hb (re_one_div_pos hv).le]

private def rd (f : ℂ → ℂ) (s : ℂ) := (deriv f s / f s).re

private lemma landauAux {s0 s : ℂ} {u M : ℝ} (hM : 0 < M) (hu : 0 < u)
    (hs : s ∈ closedBall s0 0.04) (ht : s + u ∈ closedBall s0 0.04) :
    ∀ n : ℕ, ∀ (f : ℂ → ℂ) (A : ℝ), A < (13 / 12) ^ n → A ≤ Real.exp M →
      DifferentiableOn ℂ f (closedBall s0 0.96) → f s0 ≠ 0 →
      (∀ z ∈ sphere s0 0.96, ‖f z‖ ≤ A * ‖f s0‖) →
      (∀ ρ ∈ closedBall s0 (12 * 0.96 / 25), f ρ = 0 → ρ.re < s.re) →
      -6 * M ≤ rd f s ∧ -6 * M ≤ rd f (s + u) ∧
      (u * (rd f (s + u) + 6 * M) ≤ 7 / 8 → rd f s ≤ 6 * M + 8 * (rd f (s + u) + 6 * M)) := by
  intro n
  induction n with
  | zero =>
    intro f A hA _ hf hf0 hB _
    have := one_le_of_norm_le_mul (by norm_num) hf hf0 hB
    norm_num at hA
    linarith
  | succ k ih =>
    intro f A hA hAM hf hf0 hB hz
    have hA1 := one_le_of_norm_le_mul (by norm_num) hf hf0 hB
    by_cases h0 : ∀ z ∈ closedBall s0 (12 * 0.96 / 25), f z ≠ 0
    · have hB' : ∀ z ∈ sphere s0 0.96, ‖f z‖ ≤ Real.exp M * ‖f s0‖ := fun z hz' =>
        (hB z hz').trans (mul_le_mul_of_nonneg_right hAM (norm_nonneg _))
      have hb (w) (hw : w ∈ closedBall s0 0.04) : |rd f w| ≤ 6 * M :=
        (Complex.abs_re_le_norm _).trans (norm_deriv_div_le rfl hM hf h0 hB' hw)
      obtain ⟨h1, h2⟩ := abs_le.mp (hb _ hs)
      obtain ⟨h3, h4⟩ := abs_le.mp (hb _ ht)
      exact ⟨by linarith, by linarith, fun _ => by linarith⟩
    push Not at h0
    obtain ⟨ρ, hρ, hfρ⟩ := h0
    obtain ⟨hf1, hfz⟩ := differentiableOn_dslope_and_eq (by norm_num) hf hρ hfρ
    set f1 := dslope f ρ
    have hf10 : f1 s0 ≠ 0 := by
      intro h; apply hf0; rw [hfz s0, h, mul_zero]
    have hB1 := norm_dslope_le_twelve_thirteenths (by norm_num) hρ hfz hB (by linarith)
    have hz1 : ∀ ρ' ∈ closedBall s0 (12 * 0.96 / 25), f1 ρ' = 0 → ρ'.re < s.re := by
      intro ρ' hρ' h; exact hz ρ' hρ' (by rw [hfz ρ', h, mul_zero])
    obtain ⟨ha, hb, hc⟩ := ih f1 (A / (13 / 12)) (by rw [pow_succ] at hA; linarith)
      (by linarith) hf1 hf10 hB1 hz1
    have hd (w : ℂ) (hw : w ∈ closedBall s0 0.04) (hw' : s.re ≤ w.re) :
        rd f w = (1 / (w - ρ)).re + rd f1 w := by
      have hwρ : w ≠ ρ := by intro he; rw [he] at hw'; linarith [hz ρ hρ hfρ]
      have hne : f1 w ≠ 0 := fun h =>
        (hz1 w (closedBall_subset_closedBall (by norm_num) hw) h).not_ge hw'
      have hwd := hf1.differentiableAt (closedBall_mem_nhds_of_mem
        (closedBall_subset_ball (by norm_num : (0.04:ℝ) < 0.96) hw))
      unfold rd; rw [deriv_div_eq hfz hwd hwρ hne, Complex.add_re]
    have hv : 0 < (s - ρ).re := by rw [Complex.sub_re]; linarith [hz ρ hρ hfρ]
    have hv' : 0 < (s - ρ + u).re := by rw [Complex.add_re, Complex.ofReal_re]; linarith
    have hp := re_one_div_pos hv
    have hq := re_one_div_pos hv'
    rw [hd _ hs le_rfl, hd _ ht (by simp; linarith), show s + u - ρ = s - ρ + u by ring]
    refine ⟨by linarith, by linarith, fun h => ?_⟩
    have h1 := hc (by nlinarith)
    have h2 := transfer hv hu (by nlinarith)
    linarith

-- The `3`–`4`–`1` inequality for `-ζ'/ζ`: the trivial character modulo one.
private lemma three_four_one {σ t : ℝ} (hσ : 1 < σ) :
    0 ≤ 3 * (-(deriv riemannZeta σ / riemannZeta σ)).re
      + 4 * (-(deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I))).re
      + (-(deriv riemannZeta (σ + 2 * t * I) / riemannZeta (σ + 2 * t * I))).re := by
  have h := DirichletCharacter.logDeriv_three_four_one (1 : DirichletCharacter ℂ 1) hσ t
  simp only [DirichletCharacter.LFunction_modOne_eq, logDeriv_apply] at h
  simpa only [Complex.neg_re] using h

end Landau

open Filter Metric

@[simp] private theorem z_re (x t : ℝ) : (z x t).re = 1 + x := by simp [z]
@[simp] private theorem z_im (x t : ℝ) : (z x t).im = t := by simp [z]
private theorem z_ne {x : ℝ} (hx : 0 < x) (t : ℝ) : z x t ≠ 1 := by
  intro e; have := congrArg Complex.re e; simp at this; linarith

private theorem zeta_ne {x : ℝ} (hx : 0 < x) (t : ℝ) : riemannZeta (z x t) ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by simp; linarith)

-- The real Dirichlet series for `log ‖ζ‖` at `1 + x + it`.
private theorem cos_sum {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasSum (fun n : ℕ => weight x n * cos (t * log n)) (Z x t) := by
  have e : (↑(1 + x : ℝ) : ℂ) + t * Complex.I = z x t := by simp [z]
  rw [Z, ← e]
  exact log_series hx t

private theorem w_sum {x : ℝ} (hx : 0 < x) : HasSum (weight x) (Z x 0) := by
  simpa using cos_sum hx 0

private theorem z_real_upper {x : ℝ} (hx : 0 < x) : Z x 0 ≤ log (1 / x + 2) := by
  apply log_le_log (norm_pos_iff.mpr (zeta_ne hx 0))
  have h := norm_riemannZeta_le_of_re_pos (s := z x 0) (by simp; linarith) (z_ne hx 0)
  rw [show z x 0 = ((1 + x:ℝ):ℂ) by simp [z], show ((1 + x:ℝ):ℂ) - 1 = x by push_cast; ring,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hx, abs_of_pos (by linarith : 0 < 1 + x), Complex.ofReal_re,
    div_self (by linarith)] at h
  rw [show z x 0 = ((1 + x:ℝ):ℂ) by simp [z]]; linarith

private theorem chord {x : ℝ} (hx : 0 < x) (t : ℝ) : - Z x 0 ≤ Z x t := by
  exact hasSum_le (fun n => by
    nlinarith [weight_nonneg x n, neg_one_le_cos (t * log n)]) (w_sum hx).neg (cos_sum hx t)

private theorem center_lower (t : ℝ) : |t| / 27 ≤ ‖riemannZeta₁ (z 0.04 t)‖ := by
  have h : 1 / 27 ≤ ‖riemannZeta (z 0.04 t)‖ := by
    apply (log_le_log_iff (by norm_num) (norm_pos_iff.mpr (zeta_ne (by norm_num) _))).mp
    rw [one_div, log_inv]
    have h := z_real_upper (x := 0.04) (by norm_num)
    rw [show (1:ℝ) / 0.04 + 2 = 27 by norm_num] at h
    exact (neg_le_neg h).trans (chord (x := 0.04) (by norm_num) t)
  have he := riemannZeta_eq_inv_sub_mul (z_ne (x := 0.04) (by norm_num) t)
  have e := congrArg (fun w => (z 0.04 t - 1) * w) he
  rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr (z_ne (by norm_num) t))] at e
  rw [← e, norm_mul]
  have ht : |t| ≤ ‖z 0.04 t - 1‖ := by simpa using Complex.abs_im_le_norm (z 0.04 t - 1)
  rw [div_eq_mul_one_div]; gcongr

open scoped Topology

private theorem L_lb (t : ℝ) : 1.09 ≤ L t := by
  unfold L
  linarith [log_three_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 3)
    (by linarith [abs_nonneg t] : 3 ≤ |t| + 3)]

private theorem Z1_bound {s : ℂ} (hr : 0 < s.re) :
    ‖riemannZeta₁ s‖ ≤ 1 + ‖s - 1‖ * (2 + |s.im| / s.re) := by
  by_cases h : s = 1
  · simp [h]
  have he : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul h, mul_inv_cancel_left₀ (sub_ne_zero.mpr h)]
  rw [he, norm_mul]
  have hn : ‖s‖ / s.re ≤ 1 + |s.im| / s.re := by
    rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne', one_mul]
    simpa [abs_of_pos hr] using Complex.norm_le_abs_re_add_abs_im s
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  refine (mul_le_mul_of_nonneg_left (norm_riemannZeta_le_of_re_pos hr h) hp.le).trans ?_
  rw [mul_add, mul_add, mul_one_div_cancel hp.ne']
  nlinarith

private theorem Z1_deriv {s : ℂ} (hs : ‖s - 1‖ ≤ 0.1) : ‖deriv riemannZeta₁ s‖ ≤ 6.25 := by
  have hb : ∀ w ∈ sphere s 0.4, ‖riemannZeta₁ w‖ ≤ 2.5 := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have hd : ‖w - 1‖ ≤ 0.5 := by linarith [norm_sub_le_norm_sub_add_norm_sub w s 1]
    have hr := Complex.abs_re_le_norm (w - 1)
    have hi := Complex.abs_im_le_norm (w - 1)
    rw [Complex.sub_re, Complex.one_re] at hr
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at hi
    have hr' : 0 < w.re := by linarith [(abs_le.mp hr).1]
    have hq : |w.im| / w.re ≤ 1 := (div_le_one hr').mpr (by linarith [(abs_le.mp hr).1])
    refine (Z1_bound hr').trans ?_
    nlinarith [norm_nonneg (w - 1)]
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    differentiable_riemannZeta₁.differentiableOn.diffContOnCl hb
  norm_num at h ⊢; exact h

private theorem Z1_near {s : ℂ} (hs : ‖s - 1‖ ≤ 0.1) :
    1 - 6.25 * ‖s - 1‖ ≤ ‖riemannZeta₁ s‖ := by
  have h := (convex_closedBall (1:ℂ) (0.1:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => differentiable_riemannZeta₁ z)
    (fun z hz => Z1_deriv (by rwa [mem_closedBall, dist_eq_norm] at hz))
    (mem_closedBall_self (by norm_num)) (y := s) (by rwa [mem_closedBall, dist_eq_norm])
  rw [riemannZeta₁_one] at h
  linarith [norm_sub_norm_le (1:ℂ) (riemannZeta₁ s), norm_sub_rev (1:ℂ) (riemannZeta₁ s),
    norm_one (α := ℂ)]

private theorem Z1_eq {s : ℂ} (hs : 1 < s.re) :
    rd riemannZeta₁ s = rd riemannZeta s + (1 / (s - 1)).re := by
  have h : s ≠ 1 := by intro h; simp [h] at hs
  have he : riemannZeta₁ =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
    filter_upwards [compl_singleton_mem_nhds h] with z hz
    change z ≠ 1 at hz
    rw [riemannZeta_eq_inv_sub_mul hz, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz)]
  have hd := ((hasDerivAt_id' s).sub_const 1).mul (differentiableAt_riemannZeta h).hasDerivAt
  unfold rd
  rw [he.deriv_eq, show deriv (fun z : ℂ => (z - 1) * riemannZeta z) s = _ from hd.deriv,
    he.eq_of_nhds, ← Complex.add_re]
  congr 1
  have hz := riemannZeta_ne_zero_of_one_le_re hs.le
  have hn := sub_ne_zero.mpr h
  field_simp; ring

open scoped Topology
private theorem outer_bound {t : ℝ} (ht : 0.09 ≤ |t|) (s : ℂ)
    (hs : s ∈ sphere (z 0.04 t) 0.96) :
    ‖riemannZeta₁ s‖ ≤ exp (7.5 + L t) * ‖riemannZeta₁ (z 0.04 t)‖ := by
  rw [mem_sphere, dist_eq_norm] at hs
  have hr := Complex.abs_re_le_norm (s - z 0.04 t)
  have hi := Complex.abs_im_le_norm (s - z 0.04 t)
  rw [hs, Complex.sub_re, z_re] at hr
  rw [hs, Complex.sub_im, z_im] at hi
  have hr' : 0.08 ≤ s.re := by linarith [(abs_le.mp hr).1]
  have hi' : |s.im| ≤ |t| + 0.96 := by linarith [abs_sub_abs_le_abs_sub s.im t]
  have hd : ‖s - 1‖ ≤ |t| + 1 := by
    have he := Complex.norm_le_abs_re_add_abs_im (z 0.04 t - 1)
    rw [Complex.sub_re, Complex.sub_im, z_re, z_im, Complex.one_re, Complex.one_im, sub_zero,
      abs_of_pos (by norm_num : (0:ℝ) < 1 + 0.04 - 1)] at he
    linarith [norm_sub_le_norm_sub_add_norm_sub s (z 0.04 t) 1]
  have hq : |s.im| / s.re ≤ (|t| + 0.96) / 0.08 := by gcongr
  have he : (1780 : ℝ) ≤ exp 7.5 := by
    rw [← sq_le_sq₀ (by norm_num) (by positivity), ← exp_nat_mul,
      show (↑(2:ℕ):ℝ) * 7.5 = ↑(15:ℕ) * 1 by norm_num,
      exp_nat_mul]
    have h := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 15
    norm_num at h ⊢; exact le_trans (by norm_num) h
  rw [exp_add, L, exp_log (by positivity)]
  calc
    _ ≤ 1 + ‖s - 1‖ * (2 + |s.im| / s.re) := Z1_bound (by linarith)
    _ ≤ 1 + (|t| + 1) * (2 + (|t| + 0.96) / 0.08) := by
      have : 0 < s.re := by linarith
      gcongr
    _ ≤ 1780 * (|t| + 3) * (|t| / 27) := by norm_num; nlinarith [sq_nonneg (|t|-0.09)]
    _ ≤ _ := by gcongr; exact center_lower t

private theorem z_dist {x y : ℝ} (t : ℝ) : ‖z x t - z y t‖ = |x - y| := by
  rw [show z x t - z y t = ((x - y:ℝ):ℂ) by unfold z; push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]

private theorem zeta_landau {x u t : ℝ} (hx : 0 < x) (hu : 0 < u) (hy : x + u ≤ 0.04)
    (ht : 0.09 ≤ |t|) :
    let M := 7.5 + L t;
    -6 * M ≤ rd riemannZeta₁ (z x t) ∧ -6 * M ≤ rd riemannZeta₁ (z (x + u) t) ∧
    (u * (rd riemannZeta₁ (z (x + u) t) + 6 * M) ≤ 7 / 8 →
      rd riemannZeta₁ (z x t) ≤ 6 * M + 8 * (rd riemannZeta₁ (z (x + u) t) + 6 * M)) := by
  have he : z x t + u = z (x + u) t := by simp only [z, Complex.ofReal_add]; ring
  have hb {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.04) : z v t ∈ closedBall (z 0.04 t) 0.04 := by
    rw [mem_closedBall, dist_eq_norm, z_dist, abs_le]; constructor <;> linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (exp (7.5 + L t)) (by norm_num : (1:ℝ) < 13 / 12)
  have hz (ρ : ℂ) (_ : ρ ∈ closedBall (z 0.04 t) (12 * 0.96 / 25))
      (hρ : riemannZeta₁ ρ = 0) : ρ.re < (z x t).re := by
    by_contra! h
    exact Nat.Primes.riemannZeta₁_ne_zero_of_one_le_re (by rw [z_re] at h; linarith : 1 ≤ ρ.re) hρ
  have h := landauAux (M := 7.5 + L t) (by linarith [L_lb t]) hu
    (hb hx.le (by linarith)) (he.symm ▸ hb (show 0 ≤ x + u by linarith) hy) n riemannZeta₁ _ hn
    le_rfl differentiable_riemannZeta₁.differentiableOn
    (Nat.Primes.riemannZeta₁_ne_zero_of_one_le_re
      (by rw [z_re]; norm_num)) (outer_bound ht) hz
  rwa [he] at h

private theorem z_norm (x t : ℝ) (hx : 0 ≤ x) : ‖z x t - 1‖ ≤ x + |t| := by
  simpa [abs_of_nonneg hx] using Complex.norm_le_abs_re_add_abs_im (z x t - 1)

private theorem pole_le {y t : ℝ} (hy : y ≤ 0.012) (ht : 0.09 ≤ |t|) :
    (1 / (z y t - 1)).re ≤ 1.5 := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    z_re, z_im, Complex.one_re, Complex.one_im, sub_zero, add_sub_cancel_left]
  have h : 0.0081 ≤ t * t := by nlinarith [sq_abs t]
  rw [div_le_iff₀ (by nlinarith)]; nlinarith

private theorem real_rd {y : ℝ} (hy : 0 < y) (hy' : y ≤ 0.012) :
    -7 - 1 / y ≤ rd riemannZeta (z y 0) := by
  have hd : ‖z y 0 - 1‖ ≤ 0.012 := by
    simpa using (z_norm y 0 hy.le).trans (by simpa using hy' : y+|0| ≤ 0.012)
  have ha := Z1_near (s := z y 0) (by linarith)
  have hb := Z1_deriv (s := z y 0) (by linarith)
  have hc : -7 ≤ rd riemannZeta₁ (z y 0) := by
    apply neg_le_of_abs_le
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  rw [Z1_eq (by rw [z_re]; linarith), show z y 0 - 1 = (y:ℂ) by simp [z],
      one_div, Complex.inv_re, Complex.normSq_apply] at hc
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hc
  rw [show y / (y * y) = 1 / y by field_simp] at hc
  linarith

private theorem analytic {x : ℝ} (hx : 0 < x) (hx' : x ≤ 0.01) (t : ℝ) :
    let r := (deriv riemannZeta (z x t) / riemannZeta (z x t) + 1 / (z x t - 1)).re;
    -7 * (8 + L t) ≤ r ∧ r ≤ 460 * (8 + L t) := by
  dsimp only
  have hz := Z1_eq (s := z x t) (by rw [z_re]; linarith)
  unfold rd at hz
  rw [Complex.add_re, ← hz]
  change -7 * (8 + L t) ≤ rd riemannZeta₁ (z x t) ∧ rd riemannZeta₁ (z x t) ≤ _
  have hl := L_lb t
  by_cases ht : |t| < 0.09
  · have hd : ‖z x t - 1‖ ≤ 0.1 := by linarith [z_norm x t hx.le]
    have h : |rd riemannZeta₁ (z x t)| ≤ 17 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      have h1 := Z1_near hd
      rw [norm_div, div_le_iff₀ (by linarith)]; linarith [Z1_deriv hd]
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  push Not at ht
  let u := 1 / (64 * (8 + L t))
  have hu : 0 < u := by unfold u; exact one_div_pos.mpr (by linarith)
  have hu' : u ≤ 0.002 := by unfold u; rw [div_le_iff₀ (by linarith)]; linarith
  have hi : 1 / u = 64 * (8 + L t) := by simp [u]
  have hy : 0 < x + u := by linarith
  have hy' : x + u ≤ 0.012 := by linarith
  have h2t : 0.09 ≤ |2 * t| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  obtain ⟨ha, _, hc⟩ := zeta_landau hx hu (by linarith) ht
  refine ⟨by linarith, ?_⟩
  have hd := (zeta_landau hx hu (by linarith) h2t).2.1
  rw [Z1_eq (by rw [z_re]; linarith)] at hd
  have hL : L (2 * t) ≤ L t + 0.7 := by
    have hm : |2 * t| + 3 ≤ (|t|+3) * 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
    have hh := log_le_log (by positivity) hm
    rw [log_mul (by positivity) (by norm_num)] at hh
    unfold L; linarith [log_two_lt_d9]
  have hk := three_four_one (σ := 1 + (x + u)) (t := t) (by linarith)
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.neg_re] at hk
  have hp : 3 * rd riemannZeta (z (x + u) 0) + 4 * rd riemannZeta (z (x + u) t) +
      rd riemannZeta (z (x + u) (2 * t)) ≤ 0 := by
    simp only [rd, z, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_add]
    linarith
  have hq : rd riemannZeta₁ (z (x + u) t) + 6 * (7.5 + L t) ≤ 7 / 8 * (64 * (8 + L t)) := by
    rw [Z1_eq (by rw [z_re]; linarith)]
    have hh : 1 / (x + u) ≤ 1 / u := one_div_le_one_div_of_le hu (by linarith)
    linarith [real_rd hy hy', pole_le hy' ht, pole_le hy' h2t]
  have hm := hc (by rw [← hi, ← div_eq_mul_one_div, le_div_iff₀ hu, mul_comm] at hq; exact hq)
  linarith

private def U (x t : ℝ) := log ‖riemannZeta₁ (z x t)‖
private def P (x y t : ℝ) := log ‖z y t - 1‖ - log ‖z x t - 1‖

private theorem U_deriv {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun y => U y t) (rd riemannZeta₁ (z x t)) x := by
  let F : ℂ → ℂ := fun y => riemannZeta₁ (1 + y + t * Complex.I)
  have hne : F x ≠ 0 := Nat.Primes.riemannZeta₁_ne_zero_of_one_le_re (by
    change 1 ≤ (z x t).re; simp; linarith)
  have hd : HasDerivAt F (deriv riemannZeta₁ (z x t)) (x:ℂ) := by
    have h := (differentiable_riemannZeta₁ (z x t)).hasDerivAt.comp (x:ℂ)
      (((hasDerivAt_id' (x:ℂ)).const_add 1).add_const (t * Complex.I))
    simpa [Function.comp_def, F, z] using h
  have hd' := ((hd.div_const (F x)).clog (by simp [hne])).real_of_complex
  simp only [div_self hne, div_one, Complex.log_re, norm_div] at hd'
  have h := hd'.add_const (log ‖F x‖)
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  have hy' : F y ≠ 0 :=
    Nat.Primes.riemannZeta₁_ne_zero_of_one_le_re (by change 1 ≤ (z y t).re; rw [z_re]; linarith)
  rw [log_div (norm_ne_zero_iff.mpr hy') (norm_ne_zero_iff.mpr hne), sub_add_cancel]; rfl

private theorem Z_eq {x : ℝ} (hx : 0 < x) (t : ℝ) : Z x t = U x t - log ‖z x t - 1‖ := by
  have hn := Nat.Primes.riemannZeta₁_ne_zero_of_one_le_re (s := z x t) (by rw [z_re]; linarith)
  rw [Z, U, riemannZeta_eq_inv_sub_mul (z_ne hx t), norm_mul, norm_inv,
    log_mul (by simp [sub_ne_zero.mpr (z_ne hx t)]) (norm_ne_zero_iff.mpr hn), log_inv]; ring

section Shift
variable (D : ℝ → ℝ) (DL : ∀ t, 0 < D t ∧ D t ≤ 0.000158 ∧ D t * (8 + L t) ≤ 0.001432)

include DL in
private theorem U_diff {x : ℝ} (hx : 0 < x) (hx' : x ≤ 0.005) (t v : ℝ) :
    -460 * (8 + L v) * D t ≤ U x v - U (x + D t) v ∧
      U x v - U (x + D t) v ≤ 7 * (8 + L v) * D t := by
  obtain ⟨hd, hd', _⟩ := DL t
  have hf (y : ℝ) (hy : y ∈ Set.Icc x (x + D t)) := U_deriv (hx.trans_le hy.1) v
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (fun y => U y v)
    (fun y => rd riemannZeta₁ (z y v)) (by linarith : x < x + D t)
    (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy => hf y (Set.Ioo_subset_Icc_self hy))
  have hy' := hx.trans hy.1
  have h := analytic hy' (by linarith [hy.2]) v
  have hz := Z1_eq (s := z y v) (by rw [z_re]; linarith)
  unfold rd at hz he
  dsimp only at h
  rw [Complex.add_re, ← hz, he, add_sub_cancel_left, le_div_iff₀ hd, div_le_iff₀ hd] at h
  constructor <;> linarith [h.1, h.2]

private theorem znorm_sq (x t : ℝ) : ‖z x t - 1‖^2 = x ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]

private theorem pole_diff {x y t a : ℝ} (hx : 0 < x) (hy : x ≤ y) (ha : 1 ≤ |a|) :
    P x y (a * t) ≤ P x y t ∧ P x y t - P x y (a * t) ≤ log |a| ∧ 0 ≤ P x y (a * t) := by
  have hn {u : ℝ} (hu : 0 < u) (t : ℝ) := norm_pos_iff.mpr (sub_ne_zero.mpr (z_ne hu t))
  have hy' := hx.trans_le hy
  have ha' : 0 < |a| := by linarith
  have hsq : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
  have h1 : ‖z y (a * t) - 1‖ * ‖z x t - 1‖ ≤ ‖z x (a * t) - 1‖ * ‖z y t - 1‖ := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow]
    simp_rw [znorm_sq]
    have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg t))
      (sub_nonneg.mpr (pow_le_pow_left₀ hx.le hy 2))
    nlinarith only [he]
  have h2 {u : ℝ} : ‖z u t - 1‖ ≤ ‖z u (a * t) - 1‖ := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), znorm_sq, znorm_sq, mul_pow]
    nlinarith [sq_nonneg t]
  have h3 : ‖z x (a * t) - 1‖ ≤ |a| * ‖z x t - 1‖ := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), znorm_sq]
    simp only [mul_pow, sq_abs, znorm_sq]; nlinarith [sq_nonneg x]
  have h4 := log_le_log (mul_pos (hn hy' (a * t)) (hn hx t)) h1
  rw [log_mul (hn hy' _).ne' (hn hx _).ne', log_mul (hn hx _).ne' (hn hy' _).ne'] at h4
  have h5 := log_le_log (hn hx _) h3
  rw [log_mul ha'.ne' (hn hx _).ne'] at h5
  unfold P
  refine ⟨by linarith, by linarith [log_le_log (hn hy' t) h2],
    sub_nonneg.mpr (log_le_log (hn hx _) ?_)⟩
  rw [← sq_le_sq₀ (by positivity) (by positivity), znorm_sq, znorm_sq]; nlinarith

include DL in
private theorem pole_small {x t : ℝ} (hx : 0 < x) (ht : 0.09 ≤ |t|) :
    P x (x + D t) t ≤ 12 * D t := by
  have hd := (DL t).1
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr (z_ne hx t))
  have h' := norm_pos_iff.mpr (sub_ne_zero.mpr (z_ne (show 0 < x + D t by linarith) t))
  rw [P, ← log_div h'.ne' h.ne']
  refine (log_le_sub_one_of_pos (div_pos h' h)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ h]
  have he := norm_sub_le_norm_sub_add_norm_sub (z (x + D t) t) (z x t) 1
  rw [z_dist, add_sub_cancel_left, abs_of_pos hd] at he
  have hi : |t| ≤ ‖z x t - 1‖ := by simpa using Complex.abs_im_le_norm (z x t - 1)
  nlinarith

include DL in
private theorem residual {x : ℝ} (hx : 0 < x) (hx' : x ≤ 0.005) (t : ℝ) (a : ℝ) (ha : 1 ≤ |a|) :
    let C := P x (x + D t) t - 226.5 * (8 + L t) * D t;
    |Z x (a * t) - Z (x + D t) (a * t) - C| ≤ 0.34 + 0.073 * log |a| +
      (if 0.09 ≤ |t| then 0 else log |a|) := by
  obtain ⟨hd, hb, hc⟩ := DL t
  have hl := log_nonneg ha
  have hl' : L (a * t) ≤ L t + log |a| := by
    unfold L; rw [← log_mul (by positivity) (by linarith)]
    apply log_le_log (by positivity); rw [abs_mul]; nlinarith
  obtain ⟨hlo, hhi⟩ := U_diff D DL hx hx' t (a * t)
  obtain ⟨hp, hp', hp''⟩ := pole_diff (t := t) hx (show x ≤ x + D t by linarith) ha
  have h1 := mul_le_mul_of_nonneg_right hl' hd.le
  have h2 := mul_le_mul_of_nonneg_left hb hl
  have h3 : P x (x + D t) t - P x (x + D t) (a * t) ≤
      12 * D t + (if 0.09 ≤ |t| then 0 else log |a|) := by
    split
    · rename_i ht; linarith [pole_small D DL hx ht]
    · linarith
  dsimp only; rw [Z_eq hx, Z_eq (by linarith : 0 < x + D t), abs_le]
  unfold P at *
  have hu : 0 ≤ (if 0.09 ≤ |t| then (0:ℝ) else log |a|) := by split <;> linarith
  constructor <;> linarith [mul_nonneg hl hd.le]

end Shift

private theorem w_abs_sum {x : ℝ} (hx : 0 < x) (K t : ℝ) :
    HasSum (fun n : ℕ => weight x n * |cos (t * log n) - K|) (W x K t + Z x 0 * (1 - K)) := by
  have hs : Summable (fun n : ℕ => weight x n * |cos (t * log n) - K|) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg x n) (abs_nonneg _))
      (fun n => mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add_left (abs_cos_le_one _) _))
        (weight_nonneg x n)) ((w_sum hx).summable.mul_right (1+|K|))
  have h := (w_sum hx).mul_right (1 - K)
  have hh := hs.hasSum.sub h
  simp only [← mul_sub] at hh
  rw [W, hh.tsum_eq, sub_add_cancel]; exact hs.hasSum

private theorem W_sum {x : ℝ} (hx : 0 < x) (K t : ℝ) :
    HasSum (fun n : ℕ => weight x n * (|cos (t * log n) - K| - (1 - K))) (W x K t) := by
  simpa only [← mul_sub, add_sub_cancel_right] using
    ((w_abs_sum hx K t).sub ((w_sum hx).mul_right (1 - K)))

private theorem W_bulk {x K : ℝ} (hx : 0 < x) (hK : 0 ≤ K) (hK' : K ≤ 0.33) (t : ℝ) :
    W x K t ≤ K * (Z x 0 - Z x t) := by
  apply hasSum_le _ (W_sum hx K t) (((w_sum hx).sub (cos_sum hx t)).mul_left K)
  intro m
  have hu := cos_le_one (t * log m)
  have hv := neg_one_le_cos (t * log m)
  have ha : |cos (t * log m) - K| ≤ 1 - K * cos (t * log m) := by
    rw [abs_le]; constructor <;> nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ha (weight_nonneg x m)]

private lemma mul_sub_le {c e C A : ℝ} (h : |e - C| ≤ A) : c * e - c * C ≤ |c| * A :=
  calc c * e - c * C = c * (e - C) := by ring
    _ ≤ |c * (e - C)| := le_abs_self _
    _ = |c| * |e - C| := abs_mul _ _
    _ ≤ |c| * A := mul_le_mul_of_nonneg_left h (abs_nonneg _)

-- Exchange of the two summations in `∑ j, c j * ∑ n, μ n * f j n`.
private lemma switch_sum (c μ : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (F G : ℕ → ℝ)
    (hc : Summable (fun j => |c j|)) (hμ : Summable μ) (hf : ∀ j n, |f j n| ≤ 1)
    (hF : ∀ j, HasSum (fun n => μ n * f j n) (F j))
    (hG : ∀ n, HasSum (fun j => c j * f j n) (G n)) :
    ∃ S, HasSum (fun j => c j * F j) S ∧ HasSum (fun n => μ n * G n) S := by
  let a (p : ℕ × ℕ) := c p.1 * (μ p.2 * f p.1 p.2)
  have ha : Summable a := by
    refine Summable.of_norm_bounded (hc.mul_of_nonneg hμ.abs (fun _ => abs_nonneg _)
      (fun _ => abs_nonneg _)) fun p => ?_
    change ‖c p.1 * (μ p.2 * f p.1 p.2)‖ ≤ |c p.1| * |μ p.2|
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (hf _ _))
      (abs_nonneg _)
  refine ⟨∑' p, a p, ha.hasSum.prod_fiberwise fun j => (hF j).mul_left (c j), ?_⟩
  have he : HasSum (fun p : ℕ × ℕ => a (p.2, p.1)) (∑' p, a p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr ha.hasSum
  exact he.prod_fiberwise fun n =>
    ((hG n).mul_left (μ n)).congr_fun fun j => mul_left_comm _ _ _

section Shift
variable (D : ℝ → ℝ) (DL : ∀ t, 0 < D t ∧ D t ≤ 0.000158 ∧ D t * (8 + L t) ≤ 0.001432)
include DL

private theorem Z_small {x t : ℝ} (hx : 0 < x) (hx' : x ≤ 0.005) (ht : |t| < 0.09) :
    0 ≤ Z (x + D t) t := by
  obtain ⟨hd, hd', _⟩ := DL t
  have hy : 0 < x + D t := by linarith
  have hz : ‖z (x + D t) t - 1‖ ≤ 0.1 := by linarith [z_norm _ t hy.le]
  rw [Z_eq hy, U, sub_nonneg]
  exact log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (z_ne hy t))) (by linarith [Z1_near hz])

-- Expanding `|cos u - K| - (1 - K)` into the cosines of the multiples of `u` turns the
-- difference of the two smoothed sums into a combination of differences of `log ‖ζ‖`.
private theorem W_tail {K x : ℝ} (hk : Mean K) (hx : 0 < x) (hx' : x ≤ 0.005) (t : ℝ) :
    W x K t - W (x + D t) K t ≤ if 0.09 ≤ |t| then 0.54 else 3 := by
  obtain ⟨c, hcos, hc0, -, -, hs, hm, hw, hl⟩ := AbsoluteCosine.expansion hk
  have hy : 0 < x + D t := add_pos hx (DL t).1
  have hF (j : ℕ) : HasSum (fun n : ℕ => (weight x n - weight (x + D t) n) *
      cos (↑(j + 1) * (t * log n))) (Z x (↑(j + 1) * t) - Z (x + D t) (↑(j + 1) * t)) := by
    refine ((cos_sum hx (↑(j + 1) * t)).sub (cos_sum hy (↑(j + 1) * t))).congr_fun fun n => ?_
    simp only [mul_assoc]
    ring
  have hG (n : ℕ) : HasSum (fun j : ℕ => c j * cos (↑(j + 1) * (t * log n)))
      (|cos (t * log n) - K| - (1 - K)) := hcos (t * log n)
  have hμ : Summable (fun n : ℕ => weight x n - weight (x + D t) n) :=
    (w_sum hx).summable.sub (w_sum hy).summable
  have hf (j n : ℕ) : |cos (↑(j + 1) * (t * log n))| ≤ 1 := abs_cos_le_one _
  obtain ⟨S, h1, h2⟩ := switch_sum c _ _ _ _ hs hμ hf hF hG
  have h3 : HasSum (fun n => (weight x n - weight (x + D t) n) *
      (|cos (t * log n) - K| - (1 - K))) (W x K t - W (x + D t) K t) :=
    ((W_sum hx K t).sub (W_sum hy K t)).congr_fun fun n => sub_mul _ _ _
  have h4 := h1.sub (hc0.mul_right (P x (x + D t) t - 226.5 * (8 + L t) * D t))
  rw [zero_mul, sub_zero, ← h3.unique h2] at h4
  have hj (j : ℕ) : (1 : ℝ) ≤ |(↑(j + 1) : ℝ)| := by
    rw [Nat.abs_cast]
    exact_mod_cast Nat.succ_pos j
  split
  · rename_i ht
    refine (hasSum_le (fun j => ?_) h4
      ((hs.hasSum.mul_right 0.34).add (hw.hasSum.mul_left 0.073))).trans (by linarith)
    have h := residual D DL hx hx' t (↑(j + 1)) (hj j)
    dsimp only at h
    rw [ite_eq_left ht, add_zero, Nat.abs_cast] at h
    exact (mul_sub_le h).trans_eq (by ring)
  · rename_i ht
    refine (hasSum_le (fun j => ?_) h4
      ((hs.hasSum.mul_right 0.34).add (hw.hasSum.mul_left 1.073))).trans (by linarith)
    have h := residual D DL hx hx' t (↑(j + 1)) (hj j)
    dsimp only at h
    rw [ite_eq_right ht, Nat.abs_cast] at h
    exact (mul_sub_le h).trans_eq (by ring)

end Shift

private theorem unsmooth_of_bound {K α B : ℝ} (hk : Mean K) (ha : 0 < α) (ha' : α ≤ 1) (t : ℝ)
    (hB : 2 * K * 5 + 2.9 * (1 + K) ≤ B)
    (hw : ∀ x : ℝ, 0 < x → x ≤ 0.005 → W x K t + 1.17 ≤ B) :
    ∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, |cos (t * log p) - K| / p ≤
      (1 - K) * log (1 / α) + B := by
  obtain ⟨hk0, hk1⟩ := k_bounds hk
  have hx : 0 < α / 2 := by positivity
  have hs := PrimeCosineSum.Internal.sum_shift ha (fun n => |cos (t * log n) - K|)
    (fun _ => abs_nonneg _) (fun n => by
      rw [abs_le]
      constructor <;> linarith [cos_le_one (t * log n), neg_one_le_cos (t * log n)])
    (w_abs_sum hx K t)
  have hz : log ‖riemannZeta (↑(1 + α / 2 : ℝ))‖ = Z (α / 2) 0 := by simp [Z, z]
  refine hs.trans ?_
  by_cases h : α ≤ 0.01
  · have hc : log (2 + 3 * 0.01) ≤ 0.7082 := by
      have h2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 + 3 * 0.01) / 2)
      rw [log_div (by norm_num) (by norm_num)] at h2
      linarith [log_two_lt_d9]
    have h1 := PrimeCosineSum.Internal.smooth_main ha h (by norm_num)
    rw [hz] at h1
    have h2 := mul_le_mul_of_nonneg_right (h1.trans (add_le_add_right hc _))
      (by linarith : 0 ≤ 1 - K)
    linarith [hw (α / 2) hx (by linarith)]
  · have h1 := PrimeCosineSum.Internal.smooth_main ha ha' le_rfl
    rw [hz, show (2 : ℝ) + 3 * 1 = 5 by norm_num] at h1
    have h2 : log (1 / α) ≤ 5 := by
      have he : 1 / α ≤ (2 : ℝ) ^ 7 := by rw [div_le_iff₀ ha]; linarith
      have hh := log_le_log (by positivity) he
      rw [log_pow] at hh
      norm_num at hh ⊢
      linarith [log_two_lt_d9]
    have h3 := W_bulk hx (by linarith : 0 ≤ K) hk1 t
    have h4 := mul_le_mul_of_nonneg_left (chord hx t) (by linarith : 0 ≤ K)
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right log_five_lt_d9.le _))
      (by linarith : 0 ≤ 1 + K)
    have h6 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ K)
    linarith

-- The derivative estimate for the regular part of log ζ costs a single factor 8 + L.
private def shift (t : ℝ) : ℝ := 1 / (700 * (8 + L t))

private lemma shift_spec (t : ℝ) :
    0 < shift t ∧ shift t ≤ 0.000158 ∧ shift t * (8 + L t) ≤ 0.001432 := by
  have hl := L_lb t
  have hl' : 0 < L t := by linarith
  unfold shift
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith

private lemma shifted_zero {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Z (x + shift t) 0 ≤ 6.6 + log (8 + L t) := by
  have hd := (shift_spec t).1
  have hl := L_lb t
  have hl' : 0 < L t := by linarith
  have h := one_div_le_one_div_of_le hd (show shift t ≤ x + shift t by linarith)
  rw [show 1 / shift t = 700 * (8 + L t) by rw [shift, one_div_one_div]] at h
  refine (z_real_upper (add_pos hx hd)).trans ?_
  have hb : 1 / (x + shift t) + 2 ≤ 3 ^ 6 * (8 + L t) := by linarith
  have hz := log_le_log (by positivity) hb
  rw [log_mul (by norm_num) (by positivity), log_pow] at hz
  norm_num at hz ⊢
  linarith [log_three_lt_d9]

private lemma log_nine : 2 ≤ log 9 ∧ log 9 ≤ 2.2 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
  norm_num
  constructor <;> linarith [log_three_lt_d9, log_three_gt_d9]

private lemma log_shift_lower (t : ℝ) : 2 ≤ log (8 + L t) :=
  log_nine.1.trans (log_le_log (by norm_num) (by linarith [L_lb t]))

-- Apply 3 + 4 cos u + cos (2u) = 2 (1 + cos u)² to log ζ itself.
private lemma double_chord {x : ℝ} (hx : 0 < x) (t : ℝ) :
    0 ≤ 3 * Z x 0 + 4 * Z x t + Z x (2 * t) := by
  have hs := (((w_sum hx).mul_left 3).add ((cos_sum hx t).mul_left 4)).add (cos_sum hx (2 * t))
  rw [← hs.tsum_eq]
  apply tsum_nonneg
  intro n
  rw [mul_assoc 2 t, cos_two_mul]
  nlinarith only [mul_nonneg (weight_nonneg x n) (sq_nonneg (1 + cos (t * log n)))]

-- On the intermediate range the doubled frequency is bounded away from the pole.
private lemma twice_upper {x t : ℝ} (hx : 0 < x) (ht : 0.09 ≤ |t|) (ht' : |t| ≤ 6) :
    Z x (2 * t) ≤ 3.3 := by
  have hn : 0.18 ≤ ‖z x (2 * t) - 1‖ := by
    have h := Complex.abs_im_le_norm (z x (2 * t) - 1)
    rw [Complex.sub_im, z_im, Complex.one_im, sub_zero, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith
  have hr : 0 < (z x (2 * t)).re := by rw [z_re]; linarith
  have hi : |(z x (2 * t)).im| / (z x (2 * t)).re ≤ 12 := by
    rw [div_le_iff₀ hr, z_im, z_re, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have hb : ‖riemannZeta (z x (2 * t))‖ ≤ 3 ^ 3 := by
    rw [riemannZeta_eq_inv_sub_mul (z_ne hx _), norm_mul, norm_inv, inv_mul_le_iff₀ (by linarith)]
    refine (Z1_bound hr).trans ?_
    nlinarith
  have hz := log_le_log (norm_pos_iff.mpr (zeta_ne hx _)) hb
  rw [log_pow] at hz
  norm_num at hz
  unfold Z
  linarith [log_three_lt_d9]

private lemma bulk_difference {x t : ℝ} (hx : 0 < x) (ht : 0.09 ≤ |t|) :
    Z (x + shift t) 0 - Z (x + shift t) t ≤ 2 * (8.4 + log (L t)) := by
  have hy := add_pos hx (shift_spec t).1
  have hz := shifted_zero hx t
  have hl := L_lb t
  have hl' : 0 < L t := by linarith
  by_cases h : |t| ≤ 6
  · have hs := log_le_log (by positivity : 0 < 8 + L t) (show 8 + L t ≤ 9 * L t by linarith)
    rw [log_mul (by norm_num) hl'.ne'] at hs
    linarith [log_nine.2, log_nonneg (show 1 ≤ L t by linarith),
      double_chord hy t, twice_upper hy ht h]
  · have h2 : 2 ≤ L t := log_nine.1.trans (log_le_log (by norm_num) (by linarith : 9 ≤ |t| + 3))
    have hs := log_le_log (by positivity : 0 < 8 + L t) (show 8 + L t ≤ 5 * L t by linarith)
    rw [log_mul (by norm_num) hl'.ne'] at hs
    linarith [chord hy t, log_five_lt_d9]

private lemma oscillation_bounds {K x : ℝ} (hk : Mean K) (hx : 0 < x) (hx' : x ≤ 0.005) (t : ℝ) :
    W x K t ≤ 2 * K * log (L t) + 6.1 ∧ W x K t ≤ 2 * K * log (8 + L t) + 4.9 := by
  obtain ⟨hk0, hk1⟩ := k_bounds hk
  have hk' : 0 ≤ K := by linarith
  have hy := add_pos hx (shift_spec t).1
  have hb := W_bulk hy hk' hk1 t
  have hw := W_tail shift shift_spec hk hx hx' t
  have hz := shifted_zero hx t
  split at hw
  · rename_i ht
    have h : Z (x + shift t) 0 - Z (x + shift t) t ≤ 2 * (6.6 + log (8 + L t)) := by
      linarith [chord hy t]
    constructor
    · linarith [mul_le_mul_of_nonneg_left (bulk_difference hx ht) hk']
    · linarith [mul_le_mul_of_nonneg_left h hk']
  · rename_i ht
    have hs := Z_small shift shift_spec hx hx' (lt_of_not_ge ht)
    have hl := L_lb t
    have hl' : 0 < L t := by linarith
    have h := log_le_log (by positivity : 0 < 8 + L t) (show 8 + L t ≤ 9 * L t by linarith)
    rw [log_mul (by norm_num) hl'.ne'] at h
    have hu : Z (x + shift t) 0 - Z (x + shift t) t ≤ 8.8 + 2 * log (L t) := by
      linarith [log_nine.2, log_nonneg (show 1 ≤ L t by linarith)]
    have hv : Z (x + shift t) 0 - Z (x + shift t) t ≤ 4.6 + 2 * log (8 + L t) := by
      linarith [log_shift_lower t]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hu hk']
    · linarith [mul_le_mul_of_nonneg_left hv hk']

end

end CosPrimes

open CosPrimes

/-- **Cosine-weighted sum over primes with coefficient $2K$.** Let $K$ be a real number with
$\frac{1}{2\pi} \int_0^{2\pi} |\cos t - K| \, dt = 1 - K$. Then for every real $\alpha$ with
$0 < \alpha \le 1$ and every real $\tau$, $\sum_{p \le e^{1/\alpha}} |\cos(\tau \log p) - K|/p
\le (1 - K) \log(1/\alpha) + 2K \log \log(|\tau| + 3) + 7.27$, where the sum runs over the primes
$p \le e^{1/\alpha}$.

This strengthens Lemma 7 of Bordignon and Francis, whose bound has the coefficient $2 + 2K$ in
front of $\log \log(|\tau| + 3)$ and the constant $7.28$. Their proof already yields the
coefficient $4K$ on its main range (equation (38), p. 17); here the coefficient is $2K$ for every
$\alpha$ and $\tau$ in the ranges above. We have not found this statement in that work.

Source: Matteo Bordignon and Forrest J. Francis, *Explicit Improvements to the Burgess Bound via
Pólya--Vinogradov*, INTEGERS 24 (2024), Article A66, Lemma 7 and equation (38), p. 17; preprint
arXiv:2007.08119. -/
public theorem sum_abs_cos_sub_div_primes_le_two_mul {K : ℝ}
    (hK : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - K| = 1 - K)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (τ : ℝ) :
    ∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, |cos (τ * log p) - K| / p ≤
      (1 - K) * log (1 / α) + 2 * K * log (log (|τ| + 3)) + 7.27 := by
  change _ ≤ (1 - K) * log (1 / α) + 2 * K * log (L τ) + 7.27
  rw [add_assoc]
  apply unsmooth_of_bound hK hα₀ hα₁ τ
  · obtain ⟨hk0, hk1⟩ := k_bounds hK
    linarith [mul_nonneg (by linarith : 0 ≤ 2 * K) (log_nonneg (by linarith [L_lb τ] : 1 ≤ L τ))]
  · intro x hx hx'
    linarith [(oscillation_bounds hK hx hx' τ).1]

/-- **Cosine-weighted sum over primes with coefficient $2K$, shifted form.** Let $K$ be a real
number with $\frac{1}{2\pi} \int_0^{2\pi} |\cos t - K| \, dt = 1 - K$. Then for every real
$\alpha$ with $0 < \alpha \le 1$ and every real $\tau$,
$\sum_{p \le e^{1/\alpha}} |\cos(\tau \log p) - K|/p \le (1 - K) \log(1/\alpha) +
2K \log(8 + \log(|\tau| + 3)) + 6.07$, where the sum runs over the primes $p \le e^{1/\alpha}$.

This strengthens Lemma 7 of Bordignon and Francis, whose bound has the coefficient $2 + 2K$ in
front of $\log \log(|\tau| + 3)$. Their proof already yields the coefficient $4K$ on its main
range (equation (38), p. 17); here the coefficient is $2K$ for every $\alpha$ and $\tau$ in the
ranges above. We have not found this statement in that work.

Source: Matteo Bordignon and Forrest J. Francis, *Explicit Improvements to the Burgess Bound via
Pólya--Vinogradov*, INTEGERS 24 (2024), Article A66, Lemma 7 and equation (38), p. 17; preprint
arXiv:2007.08119. -/
public theorem sum_abs_cos_sub_div_primes_le_two_mul_shifted {K : ℝ}
    (hK : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - K| = 1 - K)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (τ : ℝ) :
    ∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, |cos (τ * log p) - K| / p ≤
      (1 - K) * log (1 / α) + 2 * K * log (8 + log (|τ| + 3)) + 6.07 := by
  change _ ≤ (1 - K) * log (1 / α) + 2 * K * log (8 + L τ) + 6.07
  rw [add_assoc]
  apply unsmooth_of_bound hK hα₀ hα₁ τ
  · obtain ⟨hk0, hk1⟩ := k_bounds hK
    linarith [mul_le_mul_of_nonneg_left (log_shift_lower τ) (by linarith : 0 ≤ 2 * K)]
  · intro x hx hx'
    linarith [(oscillation_bounds hK hx hx' τ).2]

end MetaMathlibExt
