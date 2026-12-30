/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.CompletelyAdditiveHeight
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import MathlibExt.Analysis.Complex.HaymanAdmissibility
import MathlibExt.Analysis.Complex.RectangleIntegralMulInvSubSq
import MathlibExt.Analysis.SpecialFunctions.Gamma.StripUpperBound
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.ExpIMulTaylor
import MathlibExt.NumberTheory.LSeries.OesterleFundamentalIdentity
import MathlibExt.NumberTheory.LSeries.RiemannZetaGrowthBounds

/-!
# Meinardus' theorem

`MetaMathlibExt.meinardus_asymptotic` gives the asymptotics of the coefficients of the weighted
partition product $\prod_{k \ge 1} (1 - q^k)^{-b_k}$, and of their logarithms, for nonnegative
weights satisfying Meinardus' hypotheses.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter

section Helpers

open Asymptotics MeasureTheory Metric Set
open scoped Topology

/-! ### Power series with nonnegative coefficients of polynomial growth -/

-- Nonnegative coefficients of polynomial growth, with `c 0 = 0`.
private structure Tame (c : ℕ → ℝ) : Prop where
  nonneg : ∀ m, 0 ≤ c m
  zero : c 0 = 0
  growth : ∃ (C : ℝ) (N : ℕ), ∀ m, c m ≤ C * (m : ℝ) ^ N

-- `∑ c m * m ^ j * r ^ m` for real `r`.
private noncomputable def realSum (c : ℕ → ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  ∑' m : ℕ, c m * (m : ℝ) ^ j * r ^ m

-- `∑ c m * m ^ j * z ^ m` for complex `z`.
private noncomputable def powerSum (c : ℕ → ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, ((c m * (m : ℝ) ^ j : ℝ) : ℂ) * z ^ m

-- The generating function `exp (∑ c m * z ^ m)`.
private noncomputable def gen (c : ℕ → ℝ) (z : ℂ) : ℂ := Complex.exp (powerSum c 0 z)

variable {c : ℕ → ℝ}

private lemma Tame.mul_pow_nonneg (hc : Tame c) (j : ℕ) {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    0 ≤ c m * (m : ℝ) ^ j * r ^ m :=
  mul_nonneg (mul_nonneg (hc.nonneg m) (by positivity)) (by positivity)

private lemma summable_realSum (hc : Tame c) (j : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun m : ℕ => c m * (m : ℝ) ^ j * r ^ m := by
  obtain ⟨C, N, hC⟩ := hc.growth
  refine Summable.of_nonneg_of_le (hc.mul_pow_nonneg j h0) (fun m => ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one (N + j)
      (by rwa [Real.norm_of_nonneg h0] : ‖r‖ < 1)).mul_left C)
  rw [pow_add, ← mul_assoc, ← mul_assoc]
  gcongr
  exact hC m

private lemma hasSum_powerSum (hc : Tame c) (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => ((c m * (m : ℝ) ^ j : ℝ) : ℂ) * z ^ m) (powerSum c j z) := by
  refine (Summable.of_norm ((summable_realSum hc j (norm_nonneg z) hz).congr fun m => ?_)).hasSum
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg (mul_nonneg (hc.nonneg m) (by positivity))]

private lemma powerSum_ofReal (c : ℕ → ℝ) (j : ℕ) (r : ℝ) :
    powerSum c j r = (realSum c j r : ℂ) := by
  simp only [powerSum, realSum, Complex.ofReal_tsum]
  push_cast
  rfl

private lemma hasFPowerSeriesOnBall_powerSum (hc : Tame c) (j : ℕ) :
    HasFPowerSeriesOnBall (powerSum c j)
      (.ofScalars ℂ fun m : ℕ => ((c m * (m : ℝ) ^ j : ℝ) : ℂ)) 0 1 := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun s hs => ?_, one_pos, fun {z} hz => ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ((summable_realSum hc j
      s.coe_nonneg (by exact_mod_cast hs)).tendsto_atTop_zero.congr fun m => ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_of_nonneg
      (mul_nonneg (hc.nonneg m) (by positivity))]
  · rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one] at hz
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hasSum_powerSum hc j hz

private lemma differentiableOn_powerSum (hc : Tame c) (j : ℕ) :
    DifferentiableOn ℂ (powerSum c j) (ball 0 1) := by
  have h := (hasFPowerSeriesOnBall_powerSum hc j).differentiableOn
  rwa [← ENNReal.ofReal_one, eball_ofReal] at h

private lemma mul_deriv_powerSum (hc : Tame c) (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (powerSum c j) z = powerSum c (j + 1) z := by
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between hz
  have h := (Complex.hasSum_deriv_of_summable_norm
    (summable_realSum hc j ((norm_nonneg z).trans hρ.le) hρ1)
    (F := fun (m : ℕ) (w : ℂ) => ((c m * (m : ℝ) ^ j : ℝ) : ℂ) * w ^ m) (fun m => by fun_prop)
    isOpen_ball (fun m w hw => ?_) (mem_ball_zero_iff.mpr hρ)).mul_left z
  · refine h.unique ((hasSum_powerSum hc (j + 1) hz).congr_fun fun m => ?_)
    rw [deriv_const_mul _ (by fun_prop), deriv_pow_field]
    rcases m with _ | m
    · simp
    · push_cast
      ring
  · have h := mul_nonneg (hc.nonneg m) (pow_nonneg (m.cast_nonneg (α := ℝ)) j)
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg h]
    gcongr
    exact (mem_ball_zero_iff.mp hw).le

private lemma hasDerivAt_realSum (hc : Tame c) (j : ℕ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    HasDerivAt (realSum c j) (realSum c (j + 1) r / r) r := by
  have hr : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg h0.le]
  have h := ((differentiableOn_powerSum hc j).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hr))).hasDerivAt.real_of_complex
  rw [← mul_div_cancel_left₀ (deriv (powerSum c j) r) (Complex.ofReal_ne_zero.mpr h0.ne'),
    mul_deriv_powerSum hc j hr] at h
  simpa only [powerSum_ofReal, ← Complex.ofReal_div, Complex.ofReal_re] using h

private lemma strictMonoOn_realSum (hc : Tame c) {n : ℕ} (hn : 0 < c n) (j : ℕ) :
    StrictMonoOn (realSum c j) (Ioo 0 1) := by
  intro r hr s hs hrs
  have hn0 : n ≠ 0 := by rintro rfl; exact hn.ne' hc.zero
  have hr0 := hr.1.le
  refine Summable.tsum_lt_tsum (i := n) (fun m => ?_) ?_ (summable_realSum hc j hr0 hr.2)
    (summable_realSum hc j hs.1.le hs.2)
  · have := hc.nonneg m
    gcongr
  · gcongr

-- Convexity in `y` of `realSum c 0 (exp (-y))`.
private lemma realSum_tangent (hc : Tame c) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    realSum c 0 (Real.exp (-x)) + (x - y) * realSum c 1 (Real.exp (-x)) ≤
      realSum c 0 (Real.exp (-y)) := by
  have hs {x : ℝ} (hx : 0 < x) (j : ℕ) :=
    (summable_realSum hc j (Real.exp_pos (-x)).le (by simpa using hx)).hasSum
  refine hasSum_le (fun m => ?_) ((hs hx 0).add ((hs hx 1).mul_left (x - y))) (hs hy 0)
  have h1 : Real.exp (-y) ^ m = Real.exp (-x) ^ m * Real.exp (m * (x - y)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  rw [h1, pow_zero, pow_one, mul_one]
  nlinarith [Real.add_one_le_exp ((m : ℝ) * (x - y)),
    mul_nonneg (hc.nonneg m) (pow_nonneg (Real.exp_pos (-x)).le m)]

-- The angular expansion of `powerSum c 0` to second order, with a cubic error.
private lemma norm_powerSum_taylor (hc : Tame c) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) :
    ‖powerSum c 0 (r * Complex.exp (Complex.I * θ)) - (realSum c 0 r +
      (Complex.I * θ * realSum c 1 r - ((θ ^ 2 * realSum c 2 r / 2 : ℝ) : ℂ)))‖ ≤
      4 * |θ| ^ 3 * realSum c 3 r := by
  have hs (j : ℕ) := (summable_realSum hc j h0 h1).hasSum
  have hC (j : ℕ) := Complex.hasSum_ofReal.mpr (hs j)
  have hz : ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ < 1 := by
    rwa [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_of_nonneg h0]
  have h := (hasSum_powerSum hc 0 hz).sub ((hC 0).add (((hC 1).mul_left (Complex.I * θ)).sub
    ((hC 2).mul_left ((θ : ℂ) ^ 2 / 2))))
  rw [show ((θ ^ 2 * realSum c 2 r / 2 : ℝ) : ℂ) = (θ : ℂ) ^ 2 / 2 * realSum c 2 r by
    push_cast; ring]
  refine h.norm_le_of_bounded ((hs 3).mul_left (4 * |θ| ^ 3)) fun m => ?_
  have h2 : 0 ≤ c m * r ^ m := mul_nonneg (hc.nonneg m) (by positivity)
  have h3 := (Complex.norm_exp_ofReal_mul_I_sub_taylor_two_le_min (m * θ)).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  calc _ = ‖((c m * r ^ m : ℝ) : ℂ) * (Complex.exp ((m * θ : ℝ) * Complex.I) - 1 -
        (m * θ : ℝ) * Complex.I - ((m * θ : ℝ) * Complex.I) ^ 2 / 2)‖ := by
        rw [mul_pow, ← Complex.exp_nat_mul, show (m : ℂ) * (Complex.I * θ) =
          ((m * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_pow _ Complex.I, Complex.I_sq]
        push_cast
        ring_nf
    _ ≤ c m * r ^ m * (4 * |m * θ| ^ 3) := by
        rw [norm_mul, Complex.norm_of_nonneg h2]
        exact mul_le_mul_of_nonneg_left h3 h2
    _ = _ := by
        rw [abs_mul, abs_of_nonneg m.cast_nonneg]
        ring

-- Larger coefficients lose more off the positive axis.
private lemma re_powerSum_sub_le {a : ℕ → ℝ} (hc : Tame c) (ha : Tame a) (hac : ∀ m, a m ≤ c m)
    {z : ℂ} (hz : ‖z‖ < 1) : (powerSum c 0 z).re - realSum c 0 ‖z‖ ≤
      (powerSum a 0 z).re - realSum a 0 ‖z‖ := by
  have h {a : ℕ → ℝ} (ha : Tame a) := (Complex.hasSum_re (hasSum_powerSum ha 0 hz)).sub
    (summable_realSum ha 0 (norm_nonneg z) hz).hasSum
  refine hasSum_le (fun m => ?_) (h hc) (h ha)
  simp only [pow_zero, mul_one, Complex.re_ofReal_mul]
  have h1 : (z ^ m).re ≤ ‖z‖ ^ m := (Complex.re_le_norm _).trans_eq (norm_pow z m)
  nlinarith [mul_le_mul_of_nonneg_right (hac m) (sub_nonneg.mpr h1)]

/-! ### The generating function -/

-- The logarithmic-derivative recurrence determines the coefficients of `gen c`.
private lemma hasSum_gen {a : ℕ → ℝ} (hc : Tame c) (h0 : a 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * a (n + 1) =
      ∑ m ∈ Finset.range (n + 1), ((m : ℝ) + 1) * c (m + 1) * a (n - m))
    {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun n => (a n : ℂ) * z ^ n) (gen c z) := by
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  have hd := differentiableOn_powerSum hc 0
  have hE : DifferentiableOn ℂ (gen c) (ball 0 1) := hd.cexp
  have hda := hd.analyticAt hball
  have hdn (n : ℕ) : iteratedDeriv n (powerSum c 0) 0 = n.factorial * c n := by
    have h := congrArg (fun p => FormalMultilinearSeries.coeff p n)
      ((hasFPowerSeriesOnBall_powerSum hc 0).hasFPowerSeriesAt.eq_formalMultilinearSeries
        hda.hasFPowerSeriesAt)
    simp only [FormalMultilinearSeries.coeff_ofScalars, pow_zero, mul_one] at h
    rw [h, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  have hEn (n : ℕ) : iteratedDeriv n (gen c) 0 = n.factorial * a n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | n
      · simp [gen, h0, powerSum, hc.zero, zero_pow_eq]
      have h : deriv (gen c) =ᶠ[𝓝 0] deriv (powerSum c 0) * gen c := by
        filter_upwards [hball] with w hw
        rw [Pi.mul_apply, mul_comm]
        exact (hd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.cexp.deriv
      have hsum := congrArg (fun x : ℝ => (n.factorial : ℂ) * (x : ℂ)) (hrec n)
      push_cast at hsum
      rw [iteratedDeriv_succ', h.iteratedDeriv_eq, iteratedDeriv_mul hda.deriv.contDiffAt
        (hE.analyticAt hball).contDiffAt, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_succ, mul_comm ((n : ℂ) + 1), mul_assoc, hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← iteratedDeriv_succ', hdn, ih (n - i) (by omega),
        ← Nat.choose_mul_factorial_mul_factorial hi', Nat.factorial_succ]
      push_cast
      ring
  refine (Complex.hasSum_taylorSeries_on_ball hE (mem_ball_zero_iff.mpr hz)).congr_fun fun n => ?_
  have := Nat.cast_ne_zero (R := ℂ).mpr n.factorial_ne_zero
  simp only [hEn, sub_zero, smul_eq_mul]
  field_simp

private lemma gen_ofReal (r : ℝ) : gen c r = (Real.exp (realSum c 0 r) : ℂ) := by
  rw [gen, powerSum_ofReal, Complex.ofReal_exp]

private lemma mul_deriv_gen_div (hc : Tame c) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    (r : ℂ) * deriv (gen c) r / gen c r = realSum c 1 r := by
  have hr : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg h0.le]
  have h : deriv (gen c) r = gen c r * deriv (powerSum c 0) r :=
    ((differentiableOn_powerSum hc 0).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hr))).hasDerivAt.cexp.deriv
  rw [h, ← powerSum_ofReal, ← mul_deriv_powerSum hc 0 hr]
  field_simp [gen, Complex.exp_ne_zero]

private lemma haymanAuxiliaryA_gen (hc : Tame c) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    haymanAuxiliaryA (gen c) r = realSum c 1 r := by
  rw [haymanAuxiliaryA, mul_deriv_gen_div hc hr.1 hr.2, Complex.ofReal_re]

private lemma haymanAuxiliaryB_gen (hc : Tame c) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    haymanAuxiliaryB (gen c) r = realSum c 2 r := by
  have h : haymanAuxiliaryA (gen c) =ᶠ[𝓝 r] realSum c 1 :=
    mem_of_superset (isOpen_Ioo.mem_nhds hr) fun s hs => haymanAuxiliaryA_gen hc hs
  rw [haymanAuxiliaryB, h.deriv_eq, (hasDerivAt_realSum hc 1 hr.1 hr.2).deriv,
    mul_div_cancel₀ _ hr.1.ne']

-- Near the positive axis `gen c` is Gaussian in the angle.
private lemma norm_gen_sub_le (hc : Tame c) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {θ ε : ℝ}
    (h : 4 * |θ| ^ 3 * realSum c 3 r ≤ min 1 (ε / 2)) :
    ‖gen c (r * Complex.exp (Complex.I * θ)) - gen c r *
        Complex.exp (Complex.I * θ * realSum c 1 r - ((θ ^ 2 * realSum c 2 r / 2 : ℝ) : ℂ))‖ ≤
      ε * ‖gen c r *
        Complex.exp (Complex.I * θ * realSum c 1 r - ((θ ^ 2 * realSum c 2 r / 2 : ℝ) : ℂ))‖ := by
  have hE := (norm_powerSum_taylor hc h0 h1 θ).trans h
  set Q := Complex.I * θ * realSum c 1 r - ((θ ^ 2 * realSum c 2 r / 2 : ℝ) : ℂ)
  set E := powerSum c 0 (r * Complex.exp (Complex.I * θ)) - (realSum c 0 r + Q) with hEdef
  have h2 : gen c (r * Complex.exp (Complex.I * θ)) = gen c r * Complex.exp Q * Complex.exp E := by
    rw [gen_ofReal, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, hEdef, gen]
    ring_nf
  rw [h2, ← mul_sub_one, norm_mul, mul_comm]
  gcongr
  linarith [Complex.norm_exp_sub_one_le (hE.trans (min_le_left _ _)), hE.trans (min_le_right _ _)]

-- At small angles `log |gen c|` drops at least quadratically.
private lemma re_powerSum_le (hc : Tame c) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {θ : ℝ}
    (h : 16 * |θ| * realSum c 3 r ≤ realSum c 2 r) :
    (powerSum c 0 (r * Complex.exp (Complex.I * θ))).re - realSum c 0 r ≤
      -(θ ^ 2 * realSum c 2 r / 4) := by
  have h2 := (Complex.re_le_norm _).trans (norm_powerSum_taylor hc h0 h1 θ)
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, mul_zero, zero_mul, zero_sub,
    sub_self] at h2
  rw [← sq_abs θ] at h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg |θ|)]

private lemma tendsto_rpow_nhdsGT {p : ℝ} (hp : 0 < p) :
    Tendsto (fun y : ℝ => y ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  rw [Real.zero_rpow hp.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

private lemma tendsto_atTop_of_mul_rpow {f : ℝ → ℝ} {p M : ℝ} (hp : 0 < p) (hM : 0 < M)
    (h : Tendsto (fun y => f y * y ^ p) (𝓝[>] 0) (𝓝 M)) : Tendsto f (𝓝[>] 0) atTop := by
  refine (h.pos_mul_atTop hM (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hp))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [mul_assoc, ← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero, mul_one]

-- `exp (-k * y ^ (-q))` beats every power of `y` at zero.
private lemma tendsto_sqrt_mul_exp {f : ℝ → ℝ} {p M k q : ℝ} (hk : 0 < k) (hq : 0 < q)
    (h : Tendsto (fun y => f y * y ^ p) (𝓝[>] 0) (𝓝 M)) :
    Tendsto (fun y => √(f y) * Real.exp (-k * y ^ (-q))) (𝓝[>] 0) (𝓝 0) := by
  have h2 := h.sqrt.mul ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / 2 / q) k hk).comp
    (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hq)))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [Function.comp_apply, Real.sqrt_mul' _ (by positivity), Real.sqrt_eq_rpow (y ^ p),
    ← Real.rpow_mul hy.le, ← Real.rpow_mul hy.le,
    show -q * (p / 2 / q) = -(p * (1 / 2)) by field_simp, Real.rpow_neg hy.le]
  field_simp

-- Away from the positive axis `gen c` is negligible.
private lemma norm_gen_le (hc : Tame c) {α M₂ M₃ : ℝ} (hα : 0 < α) (hM₂ : 0 < M₂)
    (h2 : Tendsto (fun y => realSum c 2 (Real.exp (-y)) * y ^ (α + 2)) (𝓝[>] 0) (𝓝 M₂))
    (h3 : Tendsto (fun y => realSum c 3 (Real.exp (-y)) * y ^ (α + 3)) (𝓝[>] 0) (𝓝 M₃))
    {e C₃ y₀ : ℝ} (he : 0 < e) (hC₃ : 0 < C₃) (hy₀ : 0 < y₀)
    (hminor : ∀ y θ : ℝ, 0 < y → y < y₀ → 2 * Real.pi * y ^ (1 + e / 2) ≤ |θ| → |θ| ≤ Real.pi →
      (powerSum c 0 (Real.exp (-y) * Complex.exp (Complex.I * θ))).re -
        realSum c 0 (Real.exp (-y)) ≤ -(C₃ * y ^ (-e))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ θ : ℝ, y ^ (1 + 5 * α / 12) ≤ |θ| → |θ| < Real.pi →
      ‖gen c (Real.exp (-y) * Complex.exp (Complex.I * θ))‖ ≤
        ε * (‖gen c (Real.exp (-y))‖ / √(realSum c 2 (Real.exp (-y)))) := by
  have hπ := Real.pi_pos
  have hM₃ : 0 ≤ M₃ := ge_of_tendsto h3 <| by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact mul_nonneg (tsum_nonneg (hc.mul_pow_nonneg 3 (Real.exp_pos _).le)) (by positivity)
  set η : ℝ := M₂ / (16 * M₃ + 1) with hη
  have hη0 : 0 < η := by positivity
  have hηM : 16 * η * M₃ < M₂ := by
    rw [hη, mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [self_mem_nhdsWithin, (h3.const_mul (16 * η)).eventually_lt h2 hηM,
    h2.eventually_const_le (half_lt_self hM₂), Ioo_mem_nhdsGT hy₀,
    (tendsto_rpow_nhdsGT (half_pos he)).eventually_le_const
      (show 0 < η / (2 * Real.pi) by positivity),
    (tendsto_sqrt_mul_exp (k := M₂ / 8) (q := α / 6) (by positivity) (by positivity)
      h2).eventually_le_const hε,
    (tendsto_sqrt_mul_exp hC₃ he h2).eventually_le_const hε]
    with y (hy : 0 < y) hs hB hyy₀ hyη hlim1 hlim2 θ hθ hθπ
  have hr0 := Real.exp_pos (-y)
  have hr1 : Real.exp (-y) < 1 := by simpa using hy
  have hyα : 0 < y ^ (α + 2) := Real.rpow_pos_of_pos hy _
  have hB0 : 0 < realSum c 2 (Real.exp (-y)) :=
    pos_of_mul_pos_left ((half_pos hM₂).trans_le hB) hyα.le
  have key {x : ℝ} (h4 : √(realSum c 2 (Real.exp (-y))) * Real.exp (-x) ≤ ε)
      (h5 : (powerSum c 0 (Real.exp (-y) * Complex.exp (Complex.I * θ))).re -
        realSum c 0 (Real.exp (-y)) ≤ -x) :
      ‖gen c (Real.exp (-y) * Complex.exp (Complex.I * θ))‖ ≤
        ε * (‖gen c (Real.exp (-y))‖ / √(realSum c 2 (Real.exp (-y)))) := by
    rw [gen_ofReal, gen, Complex.norm_exp, Complex.norm_of_nonneg (Real.exp_pos _).le,
      mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.mpr hB0)]
    calc _ ≤ Real.exp (realSum c 0 (Real.exp (-y)) + -x) * √(realSum c 2 (Real.exp (-y))) := by
          gcongr
          linarith
      _ = √(realSum c 2 (Real.exp (-y))) * Real.exp (-x) *
          Real.exp (realSum c 0 (Real.exp (-y))) := by rw [Real.exp_add]; ring
      _ ≤ _ := by gcongr
  rw [neg_mul] at hlim1 hlim2
  rcases le_or_gt |θ| (η * y) with hθη | hθη
  · refine key hlim1 ((re_powerSum_le hc hr0.le hr1 ?_).trans (neg_le_neg ?_)) <;>
      refine le_of_mul_le_mul_right ?_ hyα
    · have h4 : 0 ≤ realSum c 3 (Real.exp (-y)) := tsum_nonneg (hc.mul_pow_nonneg 3 hr0.le)
      rw [show α + 3 = α + 2 + 1 by ring, Real.rpow_add_one hy.ne'] at hs
      calc _ ≤ 16 * (η * y) * realSum c 3 (Real.exp (-y)) * y ^ (α + 2) := by gcongr
        _ ≤ _ := by linarith
    · have h4 : y ^ (-(α / 6)) * y ^ (α + 2) = (y ^ (1 + 5 * α / 12)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]
        congr 1
        push_cast
        ring
      calc _ = (y ^ (1 + 5 * α / 12)) ^ 2 * (M₂ / 2) / 4 := by rw [mul_assoc, h4]; ring
        _ ≤ |θ| ^ 2 * (realSum c 2 (Real.exp (-y)) * y ^ (α + 2)) / 4 := by gcongr
        _ = _ := by rw [sq_abs]; ring
  · refine key hlim2 (hminor y θ hy hyy₀.2 (le_trans ?_ hθη.le) hθπ.le)
    rw [le_div_iff₀ (by positivity)] at hyη
    rw [Real.rpow_add hy, Real.rpow_one]
    nlinarith

private lemma isHaymanAdmissible_gen (hc : Tame c) {α M₁ M₂ M₃ : ℝ} (hα : 0 < α)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (h1 : Tendsto (fun y => realSum c 1 (Real.exp (-y)) * y ^ (α + 1)) (𝓝[>] 0) (𝓝 M₁))
    (h2 : Tendsto (fun y => realSum c 2 (Real.exp (-y)) * y ^ (α + 2)) (𝓝[>] 0) (𝓝 M₂))
    (h3 : Tendsto (fun y => realSum c 3 (Real.exp (-y)) * y ^ (α + 3)) (𝓝[>] 0) (𝓝 M₃))
    {e C₃ y₀ : ℝ} (he : 0 < e) (hC₃ : 0 < C₃) (hy₀ : 0 < y₀)
    (hminor : ∀ y θ : ℝ, 0 < y → y < y₀ → 2 * Real.pi * y ^ (1 + e / 2) ≤ |θ| → |θ| ≤ Real.pi →
      (powerSum c 0 (Real.exp (-y) * Complex.exp (Complex.I * θ))).re -
        realSum c 0 (Real.exp (-y)) ≤ -(C₃ * y ^ (-e))) :
    IsHaymanAdmissible (gen c) (1 / 2) 1 := by
  have hr {r : ℝ} (h : r ∈ Ioo (1 / 2 : ℝ) 1) : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h.1], h.2⟩
  have hexp {r : ℝ} (h : r ∈ Ioo (1 / 2 : ℝ) 1) : Real.exp (-(-Real.log r)) = r := by
    rw [neg_neg, Real.exp_log (hr h).1]
  have hL : Tendsto (fun r : ℝ => -Real.log r) (𝓝[Ioo (1 / 2) 1] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Tendsto.mono_left (by
      simpa using (Real.continuousAt_log one_ne_zero).tendsto.neg) nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r h
    exact neg_pos.mpr (Real.log_neg (hr h).1 h.2)
  refine ⟨by norm_num, by norm_num, (differentiableOn_powerSum hc 0).cexp.analyticOn isOpen_ball,
    fun r h => ⟨?_, ?_, ?_⟩, ?_, ?_, fun r => (-Real.log r) ^ (1 + 5 * α / 12), ?_,
    fun ε hε => ?_, fun ε hε => ?_⟩
  · rw [gen_ofReal, Complex.ofReal_re]
    exact Real.exp_pos _
  · rw [gen_ofReal, Complex.ofReal_im]
  · rw [mul_deriv_gen_div hc (hr h).1 h.2, Complex.ofReal_im]
  · refine ((tendsto_atTop_of_mul_rpow (by positivity) hM₁ h1).comp hL).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r h
    rw [Function.comp_apply, hexp h, haymanAuxiliaryA_gen hc (hr h)]
  · refine ((tendsto_atTop_of_mul_rpow (by positivity) hM₂ h2).comp hL).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r h
    rw [Function.comp_apply, hexp h, haymanAuxiliaryB_gen hc (hr h)]
  · filter_upwards [hL.eventually ((tendsto_rpow_nhdsGT (p := 1 + 5 * α / 12)
      (by positivity)).eventually_lt_const Real.pi_pos), hL.eventually self_mem_nhdsWithin]
      with r h h'
    exact ⟨Real.rpow_pos_of_pos h' _, h⟩
  · have hlim := (h3.mul (tendsto_rpow_nhdsGT (p := α / 4) (by positivity))).const_mul 4
    rw [mul_zero, mul_zero] at hlim
    filter_upwards [hL.eventually (hlim.eventually_le_const (lt_min one_pos (half_pos hε))),
      hL.eventually self_mem_nhdsWithin, self_mem_nhdsWithin]
      with r hs (hy : 0 < -Real.log r) h θ hθ
    rw [hexp h] at hs
    rw [haymanAuxiliaryA_gen hc (hr h), haymanAuxiliaryB_gen hc (hr h)]
    refine norm_gen_sub_le hc (hr h).1.le h.2 (le_trans ?_ hs)
    have h4 : (-Real.log r) ^ (α + 3) * (-Real.log r) ^ (α / 4) =
        ((-Real.log r) ^ (1 + 5 * α / 12)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]
      congr 1
      push_cast
      ring
    have h5 : 0 ≤ realSum c 3 r := tsum_nonneg (hc.mul_pow_nonneg 3 (hr h).1.le)
    calc _ ≤ 4 * ((-Real.log r) ^ (1 + 5 * α / 12)) ^ 3 * realSum c 3 r := by gcongr
      _ = _ := by rw [mul_assoc (realSum c 3 r), h4]; ring
  · filter_upwards [hL.eventually (norm_gen_le hc hα hM₂ h2 h3 he hC₃ hy₀ hminor hε),
      self_mem_nhdsWithin] with r h h' θ hθ hθπ
    have h4 := h θ hθ hθπ
    rwa [hexp h', ← haymanAuxiliaryB_gen hc (hr h')] at h4

/-! ### The saddle points -/

-- The saddle-point value of `u y + n * y`, from the behaviour of `u`, `v = -u'` and `w = u''`
-- at zero.
private lemma saddle_asymptotic {α M g k : ℝ} (hα : 0 < α) (hM : 0 < M) {u v w : ℝ → ℝ}
    (hu : Tendsto (fun y => u y - (M / α * y ^ (-α) - g * Real.log y)) (𝓝[>] 0) (𝓝 k))
    (hv : Tendsto (fun y => v y * y ^ (α + 1)) (𝓝[>] 0) (𝓝 M))
    (hw : Tendsto (fun y => w y * y ^ (α + 2)) (𝓝[>] 0) (𝓝 ((α + 1) * M)))
    (huv : ∀ x y : ℝ, 0 < x → 0 < y → u x + (x - y) * v x ≤ u y)
    {Y : ℕ → ℝ} (hY : Tendsto Y atTop (𝓝[>] 0)) (hvY : ∀ᶠ n : ℕ in atTop, v (Y n) = n) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ (fun n : ℕ => Real.exp (u (Y n) + n * Y n) / √(2 * Real.pi * w (Y n)))
      ~[atTop] fun n : ℕ => C₁ * (n : ℝ) ^ ((g - 1 - α / 2) / (α + 1)) *
        Real.exp ((1 + 1 / α) * M ^ (1 / (α + 1)) * (n : ℝ) ^ (α / (α + 1))) := by
  have hα1 : 0 < α + 1 := by linarith
  have hπ := Real.pi_pos
  -- `ℓ n` is the logarithm of the approximate saddle point
  let ℓ : ℕ → ℝ := fun n => (Real.log M - Real.log n) / (α + 1)
  have hℓ (n : ℕ) : Real.log n = Real.log M - (α + 1) * ℓ n := by simp only [ℓ]; field_simp; ring
  have hn : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n :=
    (eventually_gt_atTop 0).mono fun n hn => by exact_mod_cast hn
  have hY0 : ∀ᶠ n : ℕ in atTop, 0 < Y n := hY.eventually self_mem_nhdsWithin
  have hwpos : ∀ᶠ n : ℕ in atTop, 0 < w (Y n) := by
    filter_upwards [(hw.comp hY).eventually_const_lt (show 0 < (α + 1) * M by positivity), hY0]
      with n h hy
    exact pos_of_mul_pos_left h (Real.rpow_nonneg hy.le _)
  have hZ : Tendsto (fun n => Real.exp (ℓ n)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp ?_, .of_forall fun n =>
      Real.exp_pos _⟩
    exact (tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).atBot_div_const hα1
  have hr : Tendsto (fun n => Real.log (Y n) - ℓ n) atTop (𝓝 0) := by
    have h := ((((hv.comp hY).log hM.ne').sub_const (Real.log M)).div_const (α + 1))
    rw [sub_self, zero_div] at h
    refine h.congr' ?_
    filter_upwards [hvY, hn, hY0] with n h h0 hy
    rw [Function.comp_apply, h, Real.log_mul h0.ne' (by positivity), Real.log_rpow hy, hℓ]
    field_simp
    ring
  -- the exponent at the saddle point
  let P : ℕ → ℝ := fun n => (1 + 1 / α) * M ^ (1 / (α + 1)) * (n : ℝ) ^ (α / (α + 1))
  have he : Tendsto (fun y => u y - (M / α * y ^ (-α) - g * Real.log y) - k) (𝓝[>] 0) (𝓝 0) := by
    simpa using hu.sub_const k
  have hexp : Tendsto (fun n : ℕ => u (Y n) + n * Y n - (P n - g * ℓ n + k)) atTop (𝓝 0) := by
    have hlow := (he.comp hY).sub (hr.const_mul g)
    rw [mul_zero, sub_zero] at hlow
    have hP : ∀ᶠ n : ℕ in atTop, ∃ q : ℝ, 0 < q ∧ P n = (1 + 1 / α) * q ∧
        ∀ y : ℝ, 0 < y → M / α * y ^ (-α) = 1 / α * (q * Real.exp (-(α * (Real.log y - ℓ n)))) ∧
          n * y = q * Real.exp (Real.log y - ℓ n) := by
      filter_upwards [hn] with n h0
      refine ⟨Real.exp (Real.log M - α * ℓ n), Real.exp_pos _, ?_, fun y hy => ⟨?_, ?_⟩⟩
      · simp only [P]
        rw [mul_assoc, Real.rpow_def_of_pos hM, Real.rpow_def_of_pos h0, ← Real.exp_add, hℓ]
        congr 2
        field_simp
        ring
      · rw [← Real.exp_add, Real.rpow_def_of_pos hy, div_mul_eq_mul_div, ← Real.exp_log hM,
          Real.log_exp, ← Real.exp_add, one_div_mul_eq_div]
        ring_nf
      · rw [← Real.exp_add, show Real.log M - α * ℓ n + (Real.log y - ℓ n) =
          Real.log n + Real.log y by rw [hℓ]; ring, Real.exp_add, Real.exp_log h0, Real.exp_log hy]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (he.comp hZ) ?_ ?_
    · filter_upwards [hP, hY0] with n ⟨q, hq, h1, h2⟩ hy
      obtain ⟨h3, h4⟩ := h2 _ hy
      simp only [Function.comp_apply]
      rw [h1, h3, h4]
      have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(α * (Real.log (Y n) - ℓ n))))
        (show 0 ≤ 1 / α * q by positivity)
      have h6 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log (Y n) - ℓ n)) hq.le
      have h7 : 1 / α * q * (-(α * (Real.log (Y n) - ℓ n)) + 1) =
        1 / α * q - q * (Real.log (Y n) - ℓ n) := by field_simp; ring
      linarith
    · filter_upwards [hP, hY0, hvY] with n ⟨q, hq, h1, h2⟩ hy hv
      obtain ⟨h3, h4⟩ := h2 _ (Real.exp_pos (ℓ n))
      simp only [Real.log_exp, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h3 h4
      have h5 := huv (Y n) (Real.exp (ℓ n)) hy (Real.exp_pos _)
      simp only [Function.comp_apply, Real.log_exp]
      rw [h1, h3]
      rw [hv, sub_mul, mul_comm (Real.exp (ℓ n)), h4] at h5
      linarith
  set κ := (g - 1 - α / 2) / (α + 1) with hκ
  let L : ℝ := k - κ * Real.log M - Real.log (2 * Real.pi) / 2 - Real.log ((α + 1) * M) / 2
  refine ⟨Real.exp L, Real.exp_pos _, (isEquivalent_iff_tendsto_one
    (hn.mono fun n hn => by positivity)).mpr ?_⟩
  have hlogw := ((hw.comp hY).log (by positivity)).sub_const (Real.log ((α + 1) * M))
  rw [sub_self] at hlogw
  have hlim := (hexp.sub (hlogw.div_const 2)).add (hr.const_mul ((α + 2) / 2))
  rw [zero_div, sub_zero, mul_zero, add_zero] at hlim
  have hlim' := (Real.continuous_exp.tendsto 0).comp hlim
  rw [Real.exp_zero] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [hn, hY0, hwpos] with n h0 hy hw0
  have h1 : √(2 * Real.pi * w (Y n)) =
      Real.exp ((Real.log (2 * Real.pi) + Real.log (w (Y n))) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity),
      Real.log_mul (by positivity) hw0.ne']
    ring_nf
  rw [Pi.div_apply, h1, Real.rpow_def_of_pos h0, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_sub, Function.comp_apply, Function.comp_apply,
    Real.log_mul hw0.ne' (by positivity), Real.log_rpow hy]
  congr 1
  have h2 : κ * (α + 1) = g - 1 - α / 2 := by rw [hκ]; field_simp
  simp only [L]
  rw [hℓ]
  simp only [P]
  linear_combination (-ℓ n) * h2

-- Saddle points `Y n`, which tend to zero.
private lemma exists_saddle (hc : Tame c) {n₀ : ℕ} (hn₀ : 0 < c n₀)
    (hv : Tendsto (fun y => realSum c 1 (Real.exp (-y))) (𝓝[>] 0) atTop) :
    ∃ Y : ℕ → ℝ, Tendsto Y atTop (𝓝[>] 0) ∧
      ∀ᶠ n : ℕ in atTop, realSum c 1 (Real.exp (-Y n)) = n := by
  have hexp {y : ℝ} (hy : 0 < y) : Real.exp (-y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, by simpa using hy⟩
  have hanti : StrictAntiOn (fun y => realSum c 1 (Real.exp (-y))) (Ioi 0) := fun x hx y hy hxy =>
    strictMonoOn_realSum hc hn₀ 1 (hexp hy) (hexp hx) (Real.exp_lt_exp.mpr (neg_lt_neg hxy))
  have hcont : ContinuousOn (fun y => realSum c 1 (Real.exp (-y))) (Ioi 0) := fun y hy =>
    ((hasDerivAt_realSum hc 1 (hexp hy).1 (hexp hy).2).continuousAt.comp
      (f := fun y : ℝ => Real.exp (-y)) (by fun_prop)).continuousWithinAt
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hex : ∀ᶠ n : ℕ in atTop, ∃ y : ℝ, 0 < y ∧ realSum c 1 (Real.exp (-y)) = n := by
    filter_upwards [hn.eventually_ge_atTop (realSum c 1 (Real.exp (-1)))] with n hn
    obtain ⟨x, hx, hx0, hx1⟩ :=
      ((hv.eventually_ge_atTop (n : ℝ)).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    obtain ⟨y, hy, hyn⟩ := intermediate_value_Icc' hx1.le
      (hcont.mono fun z hz => hx0.trans_le hz.1) ⟨hn, hx⟩
    exact ⟨y, hx0.trans_le hy.1, hyn⟩
  obtain ⟨Y, hY⟩ := hex.choice
  refine ⟨Y, tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩,
    hY.mono fun n h => h.1⟩, hY.mono fun n h => h.2⟩
  · exact hY.mono fun n h => hx.trans h.1
  · filter_upwards [hY, hn.eventually_gt_atTop (realSum c 1 (Real.exp (-x)))] with n h hxn
    exact (hanti.lt_iff_gt hx h.1).mp (hxn.trans_eq h.2.symm)

private lemma coeff_asymptotic (hc : Tame c) {n₀ : ℕ} (hn₀ : 0 < c n₀) {a : ℕ → ℝ} (h0 : a 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * a (n + 1) =
      ∑ m ∈ Finset.range (n + 1), ((m : ℝ) + 1) * c (m + 1) * a (n - m))
    (hadm : IsHaymanAdmissible (gen c) (1 / 2) 1) {α M g k : ℝ} (hα : 0 < α) (hM : 0 < M)
    (hu : Tendsto (fun y => realSum c 0 (Real.exp (-y)) - (M / α * y ^ (-α) - g * Real.log y))
      (𝓝[>] 0) (𝓝 k))
    (hv : Tendsto (fun y => realSum c 1 (Real.exp (-y)) * y ^ (α + 1)) (𝓝[>] 0) (𝓝 M))
    (hw : Tendsto (fun y => realSum c 2 (Real.exp (-y)) * y ^ (α + 2)) (𝓝[>] 0)
      (𝓝 ((α + 1) * M))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ a ~[atTop] fun n : ℕ => C₁ * (n : ℝ) ^ ((g - 1 - α / 2) / (α + 1)) *
      Real.exp ((1 + 1 / α) * M ^ (1 / (α + 1)) * (n : ℝ) ^ (α / (α + 1))) := by
  obtain ⟨Y, hY, hYn⟩ :=
    exists_saddle hc hn₀ (tendsto_atTop_of_mul_rpow (by positivity) hM hv)
  have hY0 : ∀ᶠ n : ℕ in atTop, 0 < Y n := hY.eventually self_mem_nhdsWithin
  have hexp {y : ℝ} (hy : 0 < y) : Real.exp (-y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, by simpa using hy⟩
  have hsaddle : ∀ᶠ n : ℕ in atTop, Real.exp (-Y n) ∈ Ioo (1 / 2 : ℝ) 1 ∧
      haymanAuxiliaryA (gen c) (Real.exp (-Y n)) = n ∧
      ∀ r ∈ Ioo (1 / 2 : ℝ) 1, haymanAuxiliaryA (gen c) r = n → r = Real.exp (-Y n) := by
    filter_upwards [hY0, hYn, hY.eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))]
      with n hy hyn hy2
    refine ⟨⟨by linarith [Real.add_one_le_exp (-Y n), hy2.2], (hexp hy).2⟩,
      (haymanAuxiliaryA_gen hc (hexp hy)).trans hyn, fun r hr hrn => ?_⟩
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    rw [haymanAuxiliaryA_gen hc hr'] at hrn
    exact (strictMonoOn_realSum hc hn₀ 1).injOn hr' (hexp hy) (hrn.trans hyn.symm)
  have hhay := hayman_coefficient_asymptotic _ (fun n => (a n : ℂ)) _ _ _ hadm
    (fun z hz => hasSum_gen hc h0 hrec hz) hsaddle
  have hreal : a ~[atTop] fun n : ℕ => Real.exp (realSum c 0 (Real.exp (-Y n)) + n * Y n) /
      √(2 * Real.pi * realSum c 2 (Real.exp (-Y n))) := by
    have h := hhay.congr_right (w := fun n : ℕ =>
      ((Real.exp (realSum c 0 (Real.exp (-Y n)) + n * Y n) /
        √(2 * Real.pi * realSum c 2 (Real.exp (-Y n))) : ℝ) : ℂ)) <| by
      filter_upwards [hY0] with n hy
      rw [gen_ofReal, haymanAuxiliaryB_gen hc (hexp hy), ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_div, ← Real.exp_nat_mul, Real.exp_add, mul_neg, Real.exp_neg (n * Y n)]
      congr 1
      field_simp
    rw [IsEquivalent, ← Complex.isLittleO_ofReal_left, ← Complex.isLittleO_ofReal_right]
    exact h.isLittleO.congr_left fun n => by simp
  obtain ⟨C₁, hC₁, h⟩ := saddle_asymptotic hα hM hu hv hw
    (fun x y hx hy => realSum_tangent hc hx hy) hY hYn
  exact ⟨C₁, hC₁, hreal.trans h⟩

private lemma log_asymptotic {a : ℕ → ℝ} {C₁ C₂ κ β : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hβ : 0 < β)
    (h : a ~[atTop] fun n : ℕ => C₁ * (n : ℝ) ^ κ * Real.exp (C₂ * (n : ℝ) ^ β)) :
    (fun n => Real.log (a n)) ~[atTop] fun n : ℕ => C₂ * (n : ℝ) ^ β := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => C₂ * (n : ℝ) ^ β) atTop atTop :=
    ((tendsto_rpow_atTop hβ).comp hn).const_mul_atTop hC₂
  have hL : (fun n : ℕ => C₂ * (n : ℝ) ^ β + (Real.log C₁ + κ * Real.log n)) ~[atTop]
      fun n : ℕ => C₂ * (n : ℝ) ^ β :=
    IsEquivalent.refl.add_isLittleO <|
      (isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hpow))).add
        ((((isLittleO_log_rpow_atTop hβ).comp_tendsto hn).const_mul_left κ).const_mul_right hC₂.ne')
  have hexp : ∀ᶠ n : ℕ in atTop, Real.exp (C₂ * (n : ℝ) ^ β + (Real.log C₁ + κ * Real.log n)) =
      C₁ * (n : ℝ) ^ κ * Real.exp (C₂ * (n : ℝ) ^ β) := by
    filter_upwards [eventually_gt_atTop 0] with n hn0
    rw [Real.exp_add, Real.exp_add, Real.exp_log hC₁, mul_comm κ,
      ← Real.rpow_def_of_pos (by exact_mod_cast hn0), mul_comm]
  refine (h.log ((Real.tendsto_exp_atTop.comp (hL.symm.tendsto_atTop hpow)).congr' hexp)).trans
    (hL.congr_left ?_)
  filter_upwards [hexp] with n h
  rw [← h, Real.log_exp]

/-! ### Inverse Mellin integrals -/

section Mellin

open Complex

-- `∫ y ^ (-s) * k s dt` along the line `s = x + t * I`.
private noncomputable def lineIntegral (k : ℂ → ℂ) (x y : ℝ) : ℂ :=
  ∫ t : ℝ, (y : ℂ) ^ (-((x : ℂ) + t * I)) * k (x + t * I)

private lemma norm_lineIntegral_le (k : ℂ → ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖lineIntegral k x y‖ ≤ y ^ (-x) * ∫ t : ℝ, ‖k (x + t * I)‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp [norm_cpow_eq_rpow_re_of_pos hy]

private lemma tendsto_of_eq_add_lineIntegral {f : ℝ → ℝ} {d : ℂ} {k : ℂ → ℂ} {x p : ℝ} (hx : x < p)
    (h : ∀ y : ℝ, 0 < y →
      f y = (d + (2 * (Real.pi : ℂ))⁻¹ * (y : ℂ) ^ (p : ℂ) * lineIntegral k x y).re) :
    Tendsto f (𝓝[>] 0) (𝓝 d.re) := by
  have hlim := (tendsto_rpow_nhdsGT (sub_pos.mpr hx)).const_mul
    ((2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖k (x + t * I)‖)
  rw [mul_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [h y hy, add_re, add_sub_cancel_left]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hy, ofReal_re, norm_inv, norm_mul,
    norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, sub_eq_add_neg, Real.rpow_add hy]
  calc _ ≤ (2 * Real.pi)⁻¹ * y ^ p * (y ^ (-x) * ∫ t : ℝ, ‖k (x + t * I)‖) := by
        gcongr
        exact norm_lineIntegral_le k x hy
    _ = _ := by ring

-- Moving a vertical line of integration across a pole of order at most two.
private lemma integral_vertical_shift {ψ : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hψ : DifferentiableOn ℂ ψ Ω) {a r p C T : ℝ} (hap : a < p) (hpr : p < r)
    (hsub : ∀ s : ℂ, a ≤ s.re → s.re ≤ r → s ∈ Ω)
    (hC : ∀ s : ℂ, a ≤ s.re → s.re ≤ r → T ≤ |s.im| →
      ‖ψ s * ((s - p) ^ 2)⁻¹‖ * |s.im| ^ 2 ≤ C) :
    (Integrable fun t : ℝ => ψ (r + t * I) * ((r + t * I - p) ^ 2)⁻¹) ∧
      ∫ t : ℝ, ψ (r + t * I) * ((r + t * I - p) ^ 2)⁻¹ =
        (∫ t : ℝ, ψ (a + t * I) * ((a + t * I - p) ^ 2)⁻¹) + 2 * Real.pi * deriv ψ p := by
  have hint (x : ℝ) (hx : a ≤ x) (hx' : x ≤ r) (hxp : x ≠ p) :
      Integrable fun t : ℝ => ψ (x + t * I) * ((x + t * I - p) ^ 2)⁻¹ := by
    have hcont : Continuous fun t : ℝ => (x : ℂ) + t * I := by fun_prop
    refine OesterleFundamentalIdentity.integrable_of_decay (C := C) (T := T) ?_ fun t ht => by
      simpa using hC (x + t * I) (by simpa using hx) (by simpa using hx') (by simpa using ht)
    exact (hψ.continuousOn.comp_continuous hcont fun t =>
      hsub _ (by simpa using hx) (by simpa using hx')).mul
      (((hcont.sub continuous_const).pow 2).inv₀ fun t => pow_ne_zero 2 (sub_ne_zero.mpr
        fun h => hxp (by simpa using congrArg Complex.re h)))
  refine ⟨hint r (hap.trans hpr).le le_rfl hpr.ne', ?_⟩
  -- the horizontal sides vanish in the limit
  have hhor {v : ℝ → ℝ} (hv : ∀ V, 0 ≤ V → |v V| = V) :
      Tendsto (fun V => ∫ x in a..r, ψ (x + (v V : ℂ) * I) * ((x + (v V : ℂ) * I - p) ^ 2)⁻¹)
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun V : ℝ => C / V ^ 2 * |r - a|) ?_ (by
      simpa using ((tendsto_const_nhds (x := C)).div_atTop
        (tendsto_pow_atTop two_ne_zero)).mul_const |r - a|)
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0] with V hVT hV0
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (hap.trans hpr).le] at hx
    rw [le_div_iff₀ (by positivity)]
    simpa [hv V hV0.le] using hC (x + (v V : ℂ) * I) (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa [hv V hV0.le] using hVT)
  have hL := ((intervalIntegral_tendsto_integral (hint r (by linarith) le_rfl hpr.ne')
      tendsto_neg_atTop_atBot tendsto_id).const_mul I).sub
    ((intervalIntegral_tendsto_integral (hint a le_rfl (by linarith) hap.ne)
      tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  have hR := (tendsto_const_nhds (x := 2 * Real.pi * I * deriv ψ p)).sub
    ((hhor (v := fun V => -V) fun V hV => by rw [abs_neg, abs_of_nonneg hV]).sub
      (hhor (v := id) fun V hV => abs_of_nonneg hV))
  have h := tendsto_nhds_unique (hL.congr' ?_) hR
  · apply mul_left_cancel₀ I_ne_zero
    linear_combination h
  filter_upwards [eventually_gt_atTop 0] with V hV
  have h := RectilinearRectangle.boundaryIntegral_ofBounds_mul_inv_sub_sq (c := (p : ℂ))
    (x₀ := a) (x₁ := r) (y₀ := -V) (y₁ := V) (by simpa using hap) (by simpa using hpr)
    (by simpa using hV) (by simpa using hV) hΩ (fun z hz => ?_) hψ
  · simp only [RectilinearRectangle.boundaryIntegral, RectilinearRectangle.ofBounds_first_re,
      RectilinearRectangle.ofBounds_second_re, RectilinearRectangle.ofBounds_first_im,
      RectilinearRectangle.ofBounds_second_im, smul_eq_mul] at h
    simp only [id_eq]
    linear_combination h
  · rw [RectilinearRectangle.carrier, Complex.Rectangle, Complex.mem_reProdIm] at hz
    have hz' : z.re ∈ Icc a r := by simpa [uIcc_of_le (hap.trans hpr).le] using hz.1
    exact hsub z hz'.1 hz'.2

-- Moving `lineIntegral` across a pole of order at most two.
private lemma lineIntegral_shift {k ψ : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hψ : DifferentiableOn ℂ ψ Ω) {a r p C T : ℝ} (hap : a < p) (hpr : p < r)
    (hsub : ∀ s : ℂ, a ≤ s.re → s.re ≤ r → s ∈ Ω)
    (hk : ∀ s ∈ Ω, s ≠ p → k s = ψ s * ((s - p) ^ 2)⁻¹)
    (hC : ∀ s : ℂ, a ≤ s.re → s.re ≤ r → T ≤ |s.im| → ‖k s‖ * |s.im| ^ 2 ≤ C)
    {y : ℝ} (hy : 0 < y) :
    (Integrable fun t : ℝ => (y : ℂ) ^ (-((r : ℂ) + t * I)) * k (r + t * I)) ∧
      lineIntegral k r y = lineIntegral k a y +
        2 * Real.pi * ((y : ℂ) ^ (-(p : ℂ)) * (deriv ψ p - Real.log y * ψ p)) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  let φ : ℂ → ℂ := fun s => (y : ℂ) ^ (-s) * ψ s
  have hφ : DifferentiableOn ℂ φ Ω :=
    (differentiable_id.neg.const_cpow (Or.inl hy0)).differentiableOn.mul hψ
  have hφ' : deriv φ p = (y : ℂ) ^ (-(p : ℂ)) * (deriv ψ p - Real.log y * ψ p) := by
    have h : HasDerivAt φ _ p := ((hasDerivAt_neg (p : ℂ)).const_cpow (Or.inl hy0)).fun_mul
      (hψ.differentiableAt (hΩ.mem_nhds (hsub p (by simpa using hap.le)
        (by simpa using hpr.le)))).hasDerivAt
    rw [h.deriv, ← ofReal_log hy.le]
    ring
  have hφk (s : ℂ) (hs : s ∈ Ω) (hsp : s ≠ p) :
      φ s * ((s - p) ^ 2)⁻¹ = (y : ℂ) ^ (-s) * k s := by rw [hk s hs hsp, mul_assoc]
  have hline {x : ℝ} (hx : a ≤ x) (hx' : x ≤ r) (hxp : x ≠ p) (t : ℝ) :=
    hφk (x + t * I) (hsub _ (by simpa using hx) (by simpa using hx'))
      fun h => hxp (by simpa using congrArg Complex.re h)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a r)
    (f := fun x : ℝ => y ^ (-x)) (by simp_rw [Real.rpow_def_of_pos hy]; fun_prop)
  have hC' (s : ℂ) (hs : a ≤ s.re) (hs' : s.re ≤ r) (ht : max T 1 ≤ |s.im|) :
      ‖φ s * ((s - p) ^ 2)⁻¹‖ * |s.im| ^ 2 ≤ B * C := by
    have hsp : s ≠ p := fun h => by
      have : (1 : ℝ) ≤ 0 := by simpa [h] using (le_max_right T 1).trans ht
      linarith
    have hB' := hB s.re ⟨hs, hs'⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)] at hB'
    rw [hφk s (hsub s hs hs') hsp, norm_mul, norm_cpow_eq_rpow_re_of_pos hy, neg_re, mul_assoc]
    exact mul_le_mul hB' (hC s hs hs' ((le_max_left T 1).trans ht)) (by positivity)
      ((Real.rpow_nonneg hy.le _).trans hB')
  have h := integral_vertical_shift hΩ hφ hap hpr hsub hC'
  simp only [hline (hap.trans hpr).le le_rfl hpr.ne', hline le_rfl (hap.trans hpr).le hap.ne,
    hφ'] at h
  exact h

-- Mellin inversion for `y ↦ realSum c j (exp (-y))`.
open scoped ComplexOrder in
private lemma realSum_eq_lineIntegral (hc : Tame c) {n₀ : ℕ} (hn₀ : 0 < c n₀) (j : ℕ) {σ : ℝ}
    (hσ : 0 < σ) (hs : LSeriesSummable (fun m => (c m : ℂ)) σ) {k : ℂ → ℂ}
    (hk : ∀ t : ℝ, k (σ + t * I) =
      Gamma (σ + t * I + j) * LSeries (fun m => (c m : ℂ)) (σ + t * I))
    (hint : Integrable fun t : ℝ => k (σ + t * I)) {y : ℝ} (hy : 0 < y) :
    (realSum c j (Real.exp (-y)) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ * (y : ℂ) ^ (-(j : ℂ)) * lineIntegral k σ y := by
  set F : ℝ → ℂ := fun y => (realSum c j (Real.exp (-y)) : ℂ)
  have hterm (w : ℂ) (m : ℕ) : ((c m * (m : ℝ) ^ j : ℝ) : ℂ) / ((m : ℝ) : ℂ) ^ (w + j) =
      LSeries.term (fun m => (c m : ℂ)) w m := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hc.zero]
    · have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [LSeries.term_of_ne_zero hm, ofReal_natCast, cpow_add _ _ hm', cpow_natCast]
      push_cast
      field_simp
  -- the Mellin transform on the line
  have hmellin (t : ℝ) : mellin F (((σ + j : ℝ) : ℂ) + t * I) = k (σ + t * I) := by
    have hs' : LSeriesSummable (fun m => (c m : ℂ)) (σ + t * I) :=
      (LSeriesSummable_iff_of_re_eq_re (by simp)).mp hs
    have h := hasSum_mellin (a := fun m : ℕ => ((c m * (m : ℝ) ^ j : ℝ) : ℂ))
      (p := fun m : ℕ => (m : ℝ)) (F := F) (s := σ + t * I + j) (fun m => ?_)
      (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, natCast_re]; positivity) (fun x hx => ?_) ?_
    · rw [hk, show ((σ + j : ℝ) : ℂ) + t * I = σ + t * I + j by push_cast; ring, ← h.tsum_eq,
        LSeries, ← tsum_mul_left]
      exact tsum_congr fun m => by rw [mul_div_assoc, hterm]
    · rcases eq_or_ne m 0 with rfl | hm
      · simp [hc.zero]
      · exact Or.inr (by positivity)
    · have h := (summable_realSum hc j (Real.exp_pos (-x)).le
        (by simpa using mem_Ioi.mp hx)).hasSum
      refine (hasSum_ofReal.mpr h).congr_fun fun m => ?_
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    · refine hs'.norm.congr fun m => ?_
      rw [← hterm, norm_div]
      rcases eq_or_ne m 0 with rfl | hm
      · simp [hc.zero]
      · rw [ofReal_natCast, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm)]
  have hconv : MellinConvergent F ((σ + j : ℝ) : ℂ) := by
    refine Integrable.of_integral_ne_zero ?_
    change mellin F _ ≠ 0
    have h0 := (hmellin 0).trans (hk 0)
    simp only [ofReal_zero, zero_mul, add_zero] at h0
    rw [h0]
    refine mul_ne_zero (Gamma_ne_zero_of_re_pos (by
      simp only [add_re, ofReal_re, natCast_re]; positivity)) (hs.tsum_pos
      (fun m => LSeries.term_nonneg (by exact_mod_cast hc.nonneg m) σ) n₀
      (LSeries.term_pos (fun h => ?_) (by exact_mod_cast hn₀) σ)).ne'
    exact hn₀.ne' (h ▸ hc.zero)
  have hcont : ContinuousAt F y := by
    have hy1 : Real.exp (-y) < 1 := by simpa using hy
    exact (continuous_ofReal.continuousAt.comp ((hasDerivAt_realSum hc j (Real.exp_pos _)
      hy1).continuousAt.comp (f := fun y : ℝ => Real.exp (-y)) (by fun_prop)) :)
  have h := mellinInv_mellin_eq (σ + j) F hy hconv
    (by unfold VerticalIntegrable; simpa only [hmellin] using hint) hcont
  rw [mellinInv] at h
  change F y = _
  rw [← h]
  simp only [hmellin, smul_eq_mul, one_div]
  rw [real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat, mul_assoc]
  congr 1
  rw [lineIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  beta_reduce
  rw [show -(((σ + j : ℝ) : ℂ) + t * I) = -(j : ℂ) + -(σ + t * I) by push_cast; ring,
    cpow_add _ _ (ofReal_ne_zero.mpr hy.ne'), mul_assoc]

/-! ### The Dirichlet series -/

-- The coefficients of `log ∏ (1 - q ^ k) ^ (-b k)`.
private noncomputable def logCoeff (b : ℕ → ℝ) (m : ℕ) : ℝ :=
  (∑ k ∈ m.divisors, (k : ℝ) * b k) / m

-- `Γ(s + j) G(s) ζ(s + 1)`.
private noncomputable def kernel (G : ℂ → ℂ) (j : ℕ) (s : ℂ) : ℂ :=
  Gamma (s + j) * (G s * riemannZeta (s + 1))

private lemma weightedPartitionCoeff_rec (b : ℕ → ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * weightedPartitionCoeff b (n + 1) =
      ∑ m ∈ Finset.range (n + 1), ((m : ℝ) + 1) * logCoeff b (m + 1) *
        weightedPartitionCoeff b (n - m) := by
  rw [weightedPartitionCoeff, mul_div_cancel₀ _ (by positivity),
    Finset.sum_range fun m => ((m : ℝ) + 1) * logCoeff b (m + 1) * weightedPartitionCoeff b (n - m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [logCoeff, Nat.cast_add_one, mul_div_cancel₀ _ (by positivity)]

private lemma le_logCoeff {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) {m : ℕ} (hm : m ≠ 0) :
    b m ≤ logCoeff b m := by
  rw [logCoeff, le_div_iff₀ (by positivity), mul_comm]
  exact Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) * b k)
    (fun k _ => mul_nonneg k.cast_nonneg (hb k)) (Nat.mem_divisors_self m hm)

private lemma lseries_logCoeff {b : ℕ → ℝ} {s : ℂ} (hs : 0 < s.re)
    (h : LSeriesSummable (fun k => (b k : ℂ)) s) :
    LSeriesSummable (fun m => (logCoeff b m : ℂ)) s ∧ LSeries (fun m => (logCoeff b m : ℂ)) s =
      LSeries (fun k => (b k : ℂ)) s * riemannZeta (s + 1) := by
  have h1 : (fun m => (logCoeff b m : ℂ)) =
      LSeries.convolution (fun k => (b k : ℂ)) (fun k : ℕ => (k : ℂ)⁻¹) := by
    rw [LSeries.convolution_def]
    ext n
    rw [Nat.sum_divisorsAntidiagonal fun i j => (b i : ℂ) * (j : ℂ)⁻¹, logCoeff]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨⟨d, rfl⟩, hn⟩ := Nat.mem_divisors.mp hk
    have hk0 : k ≠ 0 := left_ne_zero_of_mul hn
    have hd0 : d ≠ 0 := right_ne_zero_of_mul hn
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk0)]
    push_cast
    field_simp
  have h2 : LSeries.term (fun k : ℕ => (k : ℂ)⁻¹) s = LSeries.term 1 (s + 1) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
        cpow_add _ _ (Nat.cast_ne_zero.mpr hn), cpow_one, Pi.one_apply]
      field_simp
  have hs1 : 1 < (s + 1).re := by simpa using hs
  have h3 : LSeriesSummable (fun k : ℕ => (k : ℂ)⁻¹) s := by
    rw [LSeriesSummable, h2]
    exact LSeriesSummable_one_iff.mpr hs1
  rw [h1, LSeries_convolution' h h3, ← LSeries_one_eq_riemannZeta hs1, LSeries, LSeries, LSeries,
    h2]
  exact ⟨h.convolution h3, rfl⟩

private lemma tame_logCoeff {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) {s : ℂ}
    (hs : LSeriesSummable (fun m => (logCoeff b m : ℂ)) s) : Tame (logCoeff b) := by
  have h0 (m : ℕ) : 0 ≤ logCoeff b m :=
    div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg k.cast_nonneg (hb k)) m.cast_nonneg
  have hz : logCoeff b 0 = 0 := by simp [logCoeff]
  obtain ⟨C, hC⟩ := hs.le_const_mul_rpow
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (by simpa using hC 1 one_ne_zero)
  refine ⟨h0, hz, C, ⌈s.re⌉₊, fun m => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · rw [hz]
    positivity
  · have h := hC m hm
    rw [Complex.norm_of_nonneg (h0 m)] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
      (Nat.le_ceil _)

-- Quadratic decay of the kernel in vertical strips.
private lemma kernel_decay {G : ℂ → ℂ} {C₀ q K T : ℝ}
    (hG : ∀ s : ℂ, -C₀ ≤ s.re → T ≤ |s.im| → ‖G s‖ ≤ K * (1 + |s.im|) ^ q) (hq : 0 < q)
    {δ : ℝ} (hδ : δ ≤ C₀) (hδ2 : δ ≤ 1 / 2) (σ : ℝ) (j : ℕ) :
    ∃ C T' : ℝ, ∀ s : ℂ, -δ ≤ s.re → s.re ≤ σ → T' ≤ |s.im| →
      ‖kernel G j s‖ * |s.im| ^ 2 ≤ C := by
  obtain ⟨C₁, A₁, hC₁, hA₁, h₁⟩ := exists_norm_Gamma_le_mul_rpow_mul_exp (1 / 2) (σ + j + 1) le_rfl
  obtain ⟨C₂, A₂, hC₂, hA₂, h₂⟩ :=
    exists_norm_riemannZeta_le_rpow (σ₀ := 1 / 2) (by norm_num) (σ + 1)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (A₁ + A₂ + q + 2) (Real.pi / 2) (by positivity)).eventually_le_const zero_lt_one)
  refine ⟨C₁ * C₂ * (|K| * 2 ^ q), max (max T 1) T₁, fun s hs hs' ht => ?_⟩
  obtain ⟨⟨htT, ht1⟩, htT₁⟩ := max_le_iff.mp ht |>.imp_left max_le_iff.mp
  set t := |s.im|
  have ht0 : 0 < t := by linarith
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have e1 : ‖Gamma (s + j)‖ ≤ C₁ * t ^ A₁ * Real.exp (-(Real.pi / 2) * t) := by
    refine (norm_Gamma_le_norm_Gamma_add_one (ht1.trans
      (by simpa using abs_im_le_norm (s + j)))).trans ?_
    simpa using h₁ (s + j + 1) (by simp; linarith) (by simp; linarith) (by simpa using ht1)
  have e2 : ‖riemannZeta (s + 1)‖ ≤ C₂ * t ^ A₂ := by
    simpa using h₂ (s + 1) (by simp; linarith) (by simp; linarith) (by simpa using ht1)
  have e3 : ‖G s‖ ≤ |K| * 2 ^ q * t ^ q := by
    refine (hG s (by linarith) htT).trans ?_
    rw [mul_assoc, ← Real.mul_rpow zero_le_two ht0.le]
    exact mul_le_mul (le_abs_self K) (Real.rpow_le_rpow (by positivity) (by linarith) hq.le)
      (by positivity) (abs_nonneg K)
  have e4 := hT₁ t htT₁
  rw [Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_two] at e4
  rw [kernel, norm_mul, norm_mul]
  calc _ ≤ C₁ * t ^ A₁ * Real.exp (-(Real.pi / 2) * t) *
        (|K| * 2 ^ q * t ^ q * (C₂ * t ^ A₂)) * t ^ 2 := by gcongr
    _ = C₁ * C₂ * (|K| * 2 ^ q) *
        (t ^ A₁ * t ^ A₂ * t ^ q * t ^ 2 * Real.exp (-(Real.pi / 2) * t)) := by ring
    _ ≤ C₁ * C₂ * (|K| * 2 ^ q) * 1 := by gcongr
    _ = _ := mul_one _

private lemma differentiableAt_Gamma_add {s : ℂ} (a : ℂ) (hs : 0 < (s + a).re) :
    DifferentiableAt ℂ (fun s => Gamma (s + a)) s := by
  refine (differentiableAt_Gamma _ fun m h => ?_).fun_comp' (f := fun s => s + a) s (by fun_prop)
  rw [h, neg_re, natCast_re] at hs
  linarith [m.cast_nonneg (α := ℝ)]

section Poles

variable {G R : ℂ → ℂ} {C₀ α A : ℝ} (hR : ∀ s : ℂ, -C₀ < s.re → DifferentiableAt ℂ R s)
  (hG : ∀ s : ℂ, -C₀ ≤ s.re → s ≠ α → G s = A / (s - α) + R s)

include hR hG

private lemma kernel_simple_pole (hC₀ : 0 < C₀) (hα : 0 < α) (j : ℕ) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ {s | 0 < s.re} ∧
      (∀ s ∈ {s : ℂ | 0 < s.re}, s ≠ α → kernel G j s = ψ s * ((s - α) ^ 2)⁻¹) ∧
      ψ α = 0 ∧ deriv ψ α = Gamma (α + j) * (riemannZeta (α + 1) * A) := by
  let g : ℂ → ℂ := fun s => Gamma (s + j) * (riemannZeta (s + 1) * (A + (s - α) * R s))
  have hg {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ g s := by
    have h1 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s + 1)) s :=
      (differentiableAt_riemannZeta fun h => by
        have : s = 0 := by simpa using h
        simp [this] at hs).fun_comp' (f := fun s => s + 1) s (by fun_prop)
    have h2 := hR s (by linarith)
    exact (differentiableAt_Gamma_add j (by simp only [add_re, natCast_re]; positivity)).fun_mul
      (h1.fun_mul (by fun_prop))
  let ψ : ℂ → ℂ := fun s => (s - α) * g s
  refine ⟨ψ, fun s hs => ((differentiableAt_id.sub_const _).fun_mul
    (hg hs)).differentiableWithinAt, fun s hs hsα => ?_, by simp [ψ], ?_⟩
  · have := sub_ne_zero.mpr hsα
    simp only [kernel, ψ, g, hG s (by linarith [mem_ofPred_eq ▸ hs]) hsα]
    field_simp
  · have h : HasDerivAt ψ _ α := ((hasDerivAt_id' (α : ℂ)).sub_const (α : ℂ)).fun_mul
      (hg (s := α) (by simpa using hα)).hasDerivAt
    rw [h.deriv]
    simp [g]

private lemma kernel_double_pole (hC₀ : 0 < C₀) (hC₁ : C₀ < 1) (hα : 0 < α) :
    ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ {s | -C₀ < s.re ∧ s.re < α} ∧
      (∀ s ∈ {s : ℂ | -C₀ < s.re ∧ s.re < α}, s ≠ (0 : ℝ) →
        kernel G 0 s = χ s * ((s - (0 : ℝ)) ^ 2)⁻¹) ∧ χ 0 = G 0 := by
  let χ : ℂ → ℂ := fun s => Gamma (s + 1) * (riemannZeta₁ (s + 1) * (A / (s - α) + R s))
  refine ⟨χ, ?_, ?_, ?_⟩
  · rintro s ⟨hs, hs'⟩
    have h1 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta₁ (s + 1)) s :=
      (differentiable_riemannZeta₁ _).fun_comp' (f := fun s => s + 1) s (by fun_prop)
    have h2 : DifferentiableAt ℂ (fun s : ℂ => (A : ℂ) / (s - α)) s :=
      (differentiableAt_const _).fun_div (by fun_prop)
        (sub_ne_zero.mpr fun h => by simp [h] at hs')
    exact ((differentiableAt_Gamma_add 1 (by simp; linarith)).fun_mul
      (h1.fun_mul (h2.fun_add (hR s hs)))).differentiableWithinAt
  · rintro s ⟨hs, hs'⟩ hs0
    rw [ofReal_zero] at hs0 ⊢
    have h1 : s ≠ α := fun h => by simp [h] at hs'
    have h2 := riemannZeta_eq_inv_sub_mul (s := s + 1) (by simpa using hs0)
    rw [add_sub_cancel_right] at h2
    simp only [kernel, χ, Nat.cast_zero, add_zero, sub_zero, Gamma_add_one _ hs0, h2, hG s hs.le h1]
    field_simp
  · simp [χ, hG 0 (by simpa using hC₀.le) (ofReal_ne_zero.mpr hα.ne').symm, riemannZeta₁_one]

end Poles

/-! ### Expansions at zero -/

-- Leading order of `realSum (logCoeff b) j (exp (-y))` at zero, and up to `o(1)` for `j = 0`.
private lemma expansions {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (hb0 : ∃ k, 1 ≤ k ∧ b k ≠ 0) {α A : ℝ}
    (hα : 0 < α) {G : ℂ → ℂ} (hM : MeinardusHypotheses b α A G) :
    Tame (logCoeff b) ∧ (∃ n, 0 < logCoeff b n) ∧
    (∀ j : ℕ, Tendsto (fun y : ℝ => realSum (logCoeff b) j (Real.exp (-y)) * y ^ (α + j)) (𝓝[>] 0)
      (𝓝 (A * Real.Gamma (α + j) * (riemannZeta (α + 1)).re))) ∧
    ∃ k : ℝ, Tendsto (fun y : ℝ => realSum (logCoeff b) 0 (Real.exp (-y)) -
      (A * Real.Gamma α * (riemannZeta (α + 1)).re * y ^ (-α) - (G 0).re * Real.log y))
      (𝓝[>] 0) (𝓝 k) := by
  obtain ⟨C₀, hC₀, hC₁, h1, ⟨R, hR, hG⟩, ⟨q, hq, K, T, hT⟩, -⟩ := hM
  have hL {s : ℂ} (hs : α < s.re) := lseries_logCoeff (hα.trans hs) (h1 s hs).1
  have hα1 : α < ((α + 1 : ℝ) : ℂ).re := by simp
  have hc : Tame (logCoeff b) := tame_logCoeff hb (hL hα1).1
  obtain ⟨n, hn, hbn⟩ := hb0
  have hcn : 0 < logCoeff b n :=
    ((hb n).lt_of_ne' hbn).trans_le (le_logCoeff hb (Nat.one_le_iff_ne_zero.mp hn))
  have hRd (s : ℂ) (hs : -C₀ < s.re) : DifferentiableAt ℂ R s :=
    (hR s hs.le).differentiableAt (mem_of_superset
      ((isOpen_lt continuous_const continuous_re).mem_nhds hs) fun z (hz : -C₀ < z.re) => hz.le)
  have hdec (j : ℕ) := kernel_decay hT hq (δ := C₀ / 2) (by linarith) (by linarith) (α + 1) j
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hshift (j : ℕ) {y : ℝ} (hy : 0 < y) : (realSum (logCoeff b) j (Real.exp (-y)) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ * (y : ℂ) ^ (-(j : ℂ)) * (lineIntegral (kernel G j) (α / 2) y +
        2 * Real.pi * ((y : ℂ) ^ (-(α : ℂ)) * (Gamma (α + j) * (riemannZeta (α + 1) * A)))) := by
    obtain ⟨C, T', hC⟩ := hdec j
    obtain ⟨ψ, hψ, hk, hψ0, hψ1⟩ := kernel_simple_pole hRd hG hC₀ hα j
    have h2 {y : ℝ} (hy : 0 < y) := lineIntegral_shift (isOpen_lt continuous_const continuous_re) hψ
      (a := α / 2) (r := α + 1) (p := α) (by linarith) (by linarith)
      (fun s hs _ => show 0 < s.re by linarith) hk (fun s hs hs' => hC s (by linarith) hs') hy
    have h3 := (h2 one_pos).1
    simp only [ofReal_one, one_cpow, one_mul] at h3
    rw [realSum_eq_lineIntegral hc hcn j (σ := α + 1) (by linarith) (hL hα1).1 (fun t => by
      have ht : α < (((α + 1 : ℝ) : ℂ) + t * I).re := by simp
      rw [kernel, (hL ht).2, (h1 _ ht).2]) h3 hy, (h2 hy).2, hψ0, hψ1, mul_zero, sub_zero]
  refine ⟨hc, ⟨n, hcn⟩, fun j => ?_, ?_⟩
  · have h2 : (Gamma (α + j) * (riemannZeta (α + 1) * A)).re =
        A * Real.Gamma (α + j) * (riemannZeta (α + 1)).re := by
      rw [← ofReal_natCast, ← ofReal_add, Gamma_ofReal, re_ofReal_mul, re_mul_ofReal]
      ring
    rw [← h2]
    refine tendsto_of_eq_add_lineIntegral (x := α / 2) (p := α) (k := kernel G j) (by linarith)
      fun y hy => ?_
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    rw [← ofReal_re (realSum _ _ _ * _), ofReal_mul, hshift j hy, ofReal_cpow hy.le, ofReal_add,
      ofReal_natCast, cpow_add _ _ hy0, cpow_neg, cpow_neg]
    have h3 : (y : ℂ) ^ (j : ℂ) ≠ 0 := by simp [hy0]
    have h4 : (y : ℂ) ^ (α : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hy0]
    congr 1
    field_simp
    ring
  · obtain ⟨C, T', hC⟩ := hdec 0
    obtain ⟨χ, hχ, hk, hχ0⟩ := kernel_double_pole hRd hG hC₀ hC₁ hα
    refine ⟨(deriv χ 0).re, tendsto_of_eq_add_lineIntegral (x := -(C₀ / 2)) (p := 0)
      (k := kernel G 0) (by linarith) fun y hy => ?_⟩
    have h2 := (lineIntegral_shift ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)) hχ (a := -(C₀ / 2)) (r := α / 2) (p := 0)
      (by linarith) (by linarith) (fun s hs hs' => ⟨show -C₀ < s.re by linarith,
        show s.re < α by linarith⟩) hk (fun s hs hs' => hC s hs (by linarith)) hy).2
    have h3 : ((realSum (logCoeff b) 0 (Real.exp (-y)) : ℝ) : ℂ) -
        (((A * Real.Gamma α * y ^ (-α) : ℝ) : ℂ) * riemannZeta (α + 1) - (Real.log y : ℂ) * G 0) =
          deriv χ 0 + (2 * (Real.pi : ℂ))⁻¹ * (y : ℂ) ^ ((0 : ℝ) : ℂ) *
            lineIntegral (kernel G 0) (-(C₀ / 2)) y := by
      rw [hshift 0 hy, h2, ofReal_mul, ofReal_mul, ← Gamma_ofReal, ofReal_cpow hy.le]
      simp only [Nat.cast_zero, neg_zero, cpow_zero, add_zero, ofReal_zero, hχ0, ofReal_neg]
      field_simp
      ring
    rw [← h3, sub_re, sub_re, ofReal_re, re_ofReal_mul, re_ofReal_mul]
    ring

end Mellin

-- Hypothesis (M3), stated for the logarithm of the generating function.
private lemma minor_arcs {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (hc : Tame (logCoeff b)) {e C₃ y₀ : ℝ}
    (h : ∀ y x : ℝ, 0 < y → y < y₀ → y ^ (1 + e / 2) ≤ |x| → |x| ≤ 1 / 2 →
      (∑' k : ℕ, (b (k + 1) : ℂ) *
          Complex.exp (-((k : ℂ) + 1) * ((y : ℂ) + 2 * Real.pi * Complex.I * x))).re -
        ∑' k : ℕ, b (k + 1) * Real.exp (-((k : ℝ) + 1) * y) ≤ -C₃ * y ^ (-e))
    (y θ : ℝ) (hy : 0 < y) (hy' : y < y₀) (hθ : 2 * Real.pi * y ^ (1 + e / 2) ≤ |θ|)
    (hθ' : |θ| ≤ Real.pi) :
    (powerSum (logCoeff b) 0 (Real.exp (-y) * Complex.exp (Complex.I * θ))).re -
      realSum (logCoeff b) 0 (Real.exp (-y)) ≤ -(C₃ * y ^ (-e)) := by
  have hπ := Real.pi_pos
  let a : ℕ → ℝ := fun m => if m = 0 then 0 else b m
  have hac (m : ℕ) : a m ≤ logCoeff b m := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [a, hc.zero]
    · simpa [a, hm] using le_logCoeff hb hm
  have ha : Tame a := by
    obtain ⟨C, N, hC⟩ := hc.growth
    exact ⟨fun m => by simp only [a]; split_ifs <;> simp [hb], by simp [a], C, N,
      fun m => (hac m).trans (hC m)⟩
  have hr0 := Real.exp_pos (-y)
  have hr1 : Real.exp (-y) < 1 := by simpa using hy
  have hz : ‖(Real.exp (-y) : ℂ) * Complex.exp (Complex.I * θ)‖ = Real.exp (-y) := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_of_nonneg hr0.le]
  have h1 := re_powerSum_sub_le hc ha hac (hz.trans_lt hr1)
  have hx : |-θ / (2 * Real.pi)| = |θ| / (2 * Real.pi) := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have h2 := h y (-θ / (2 * Real.pi)) hy hy' (by rw [hx, le_div_iff₀ (by positivity)]; linarith)
    (by rw [hx, div_le_iff₀ (by positivity)]; linarith)
  rw [hz] at h1
  rw [← neg_mul]
  refine h1.trans (le_of_eq_of_le ?_ h2)
  congr 2
  · rw [powerSum, (hasSum_powerSum ha 0 (hz.trans_lt hr1)).summable.tsum_eq_zero_add]
    simp only [a, ite_true, Complex.ofReal_zero, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ite_false, pow_zero, mul_one]
    refine tsum_congr fun k => ?_
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ.ne'
    push_cast
    field_simp
    ring
  · rw [realSum, (summable_realSum ha 0 hr0.le hr1).tsum_eq_zero_add]
    simp only [a, ite_true, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      pow_zero, mul_one]
    refine tsum_congr fun k => ?_
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf

end Helpers

/-- **Meinardus' theorem.** Let $b_0, b_1, b_2, \dots$ be nonnegative reals with $b_k \ne 0$ for
some $k \ge 1$, and let $a_n$ be the coefficients of the weighted partition product
$\prod_{k \ge 1} (1 - q^k)^{-b_k}$. Suppose that the weights satisfy Meinardus' hypotheses
(M1)–(M3) with exponent $\alpha > 0$, residue $A > 0$ and continuation $G$, and put
$\kappa = (\operatorname{Re} G(0) - 1 - \alpha/2)/(\alpha + 1)$ and
$C_2 = (1 + 1/\alpha)\,(A\,\Gamma(\alpha + 1)\,\zeta(\alpha + 1))^{1/(\alpha + 1)}$. Then there is
$C_1 > 0$ with $a_n \sim C_1 n^{\kappa} \exp(C_2 n^{\alpha/(\alpha + 1)})$ as $n \to \infty$, and
$\log a_n \sim C_2 n^{\alpha/(\alpha + 1)}$ as $n \to \infty$.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Theorem 3 (`integers-2026-A116-thm-3`),
quoting Meinardus. -/
public theorem meinardus_asymptotic {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hb0 : ∃ k, 1 ≤ k ∧ b k ≠ 0) {α A : ℝ} (hα : 0 < α) (hA : 0 < A) {G : ℂ → ℂ}
    (hM : MeinardusHypotheses b α A G) :
    let κ := ((G 0).re - 1 - α / 2) / (α + 1)
    let C₂ := (1 + 1 / α) *
      (A * Real.Gamma (α + 1) * (riemannZeta (α + 1)).re) ^ (1 / (α + 1))
    (∃ C₁ : ℝ, 0 < C₁ ∧ Asymptotics.IsEquivalent atTop (fun n : ℕ => weightedPartitionCoeff b n)
      (fun n : ℕ => C₁ * (n : ℝ) ^ κ * Real.exp (C₂ * (n : ℝ) ^ (α / (α + 1))))) ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => Real.log (weightedPartitionCoeff b n))
        (fun n : ℕ => C₂ * (n : ℝ) ^ (α / (α + 1))) := by
  intro κ C₂
  obtain ⟨hc, ⟨n₀, hn₀⟩, hlead, k, hk⟩ := expansions hb hb0 hα hM
  obtain ⟨-, -, -, -, -, -, e, C₃, y₀, he, hC₃, hy₀, hminor⟩ := hM
  have hα1 : 0 < α + 1 := by linarith
  set M := A * Real.Gamma (α + 1) * (riemannZeta (α + 1)).re with hMdef
  have hMpos : 0 < M := by
    have h1 : 0 < (riemannZeta (α + 1)).re := by
      simpa using riemannZeta_re_pos_of_one_lt (x := α + 1) (by linarith)
    have h2 := Real.Gamma_pos_of_pos hα1
    positivity
  have h1 := hlead 1
  have h2 := hlead 2
  have h3 := hlead 3
  push_cast at h1 h2 h3
  rw [show A * Real.Gamma (α + 2) * (riemannZeta (α + 1)).re = (α + 1) * M by
    rw [show α + 2 = α + 1 + 1 by ring, Real.Gamma_add_one hα1.ne', hMdef]; ring] at h2
  rw [show A * Real.Gamma α * (riemannZeta (α + 1)).re = M / α by
    rw [hMdef, Real.Gamma_add_one hα.ne']; field_simp] at hk
  obtain ⟨C₁, hC₁, h⟩ := coeff_asymptotic hc hn₀ (weightedPartitionCoeff_zero b)
    (weightedPartitionCoeff_rec b) (isHaymanAdmissible_gen hc hα hMpos (by positivity) h1 h2 h3 he
      hC₃ hy₀ fun y θ => minor_arcs hb hc hminor y θ) hα hMpos hk h1 h2
  exact ⟨⟨C₁, hC₁, h⟩, log_asymptotic hC₁ (by positivity) (by positivity) h⟩

end

end MetaMathlibExt
