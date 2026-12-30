/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.FourierDecay
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smoothed exponential sums: bumps and the fourth moment

For a finite set $W$ of reals, a width $H > 0$ and a scale $B > 0$, the smoothed exponential
sum $\tilde R$ of [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§7, (7.5))][guth2024largevalues] satisfies $\tilde R(u)^2 = (k * g)(u)$, the convolution of
the kernel $k(x) = B \beta(Bx/H)$ ($\beta$ the symmetric bump) with $g(v) = \psi(v) |R_W(v)|^2$
($\psi$ the bump equal to $1$ on $[1/4, 4]$).

This file records the elementary properties of the bumps and proves the fourth moment bound
$\int \tilde R^4 \le 16 H^2 \int_{1/8}^{8} |R_W|^4$: by Cauchy–Schwarz,
$(k * g)^2 \le (\int k)(k * g^2)$, and $\int k \le 4H$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory
open scoped ContDiff

/-! ### The bumps -/

/-- **The symmetric bump is nonnegative.** For every real $x$, the symmetric bump satisfies
$\beta(x) = \psi(2 - |x|) \ge 0$. -/
public theorem symBump_nonneg (x : ℝ) : 0 ≤ symBump x := Real.smoothTransition.nonneg _

/-- **The symmetric bump is at most one.** For every real $x$, the symmetric bump satisfies
$\beta(x) = \psi(2 - |x|) \le 1$. -/
public theorem symBump_le_one (x : ℝ) : symBump x ≤ 1 := Real.smoothTransition.le_one _

/-- **Support of the symmetric bump.** If $|x| \ge 2$ then $\beta(x) = 0$. -/
public theorem symBump_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : symBump x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- **Plateau of the symmetric bump.** If $|x| \le 1$ then $\beta(x) = 1$. -/
public theorem symBump_eq_one {x : ℝ} (hx : |x| ≤ 1) : symBump x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- **Smoothness of the symmetric bump.** The symmetric bump is infinitely differentiable. -/
public theorem contDiff_symBump : ContDiff ℝ ∞ symBump := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have : symBump =ᶠ[nhds 0] fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      exact symBump_eq_one hy.le
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact Real.smoothTransition.contDiff.contDiffAt.comp x
      (contDiffAt_const.sub (contDiffAt_abs hx))

/-- **The radial bump is nonnegative.** For all reals $a, b, x$, the radial bump satisfies
$\psi(2x/a - 1)\, \psi(2 - x/b) \ge 0$. -/
public theorem radialBump_nonneg (a b x : ℝ) : 0 ≤ radialBump a b x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- **The radial bump is at most one.** For all reals $a, b, x$, the radial bump satisfies
$\psi(2x/a - 1)\, \psi(2 - x/b) \le 1$. -/
public theorem radialBump_le_one (a b x : ℝ) : radialBump a b x ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

/-- **Left end of the support of the radial bump.** If $a > 0$ and $x \le a/2$ then the radial
bump vanishes at $x$. -/
public theorem radialBump_eq_zero_of_le {a b x : ℝ} (ha : 0 < a) (hx : x ≤ a / 2) :
    radialBump a b x = 0 := by
  unfold radialBump
  rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
  rw [sub_nonpos, div_le_one ha]
  linarith

/-- **Right end of the support of the radial bump.** If $b > 0$ and $x \ge 2b$ then the radial
bump vanishes at $x$. -/
public theorem radialBump_eq_zero_of_ge {a b x : ℝ} (hb : 0 < b) (hx : 2 * b ≤ x) :
    radialBump a b x = 0 := by
  unfold radialBump
  rw [Real.smoothTransition.zero_of_nonpos (x := 2 - x / b), mul_zero]
  rw [sub_nonpos, le_div_iff₀ hb]
  linarith

/-- **Plateau of the radial bump.** If $0 < a \le x \le b$ then the radial bump equals $1$ at
$x$. -/
public theorem radialBump_eq_one {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h₁ : a ≤ x)
    (h₂ : x ≤ b) : radialBump a b x = 1 := by
  unfold radialBump
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · rw [le_sub_comm, div_le_iff₀ hb]
    linarith
  · rw [le_sub_iff_add_le, le_div_iff₀ ha]
    linarith

/-- **Smoothness of the radial bump.** The radial bump is infinitely differentiable. -/
public theorem contDiff_radialBump (a b : ℝ) : ContDiff ℝ ∞ (radialBump a b) := by
  unfold radialBump
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-! ### The exponential sum -/

/-- **Continuity of the exponential sum away from the origin.** For a finite set $W$ of reals,
$R_W(v) = \sum_{t \in W} |v|^{it}$ is continuous at every real $v \ne 0$. -/
public theorem continuousAt_expSum (W : Finset ℝ) {v : ℝ} (hv : v ≠ 0) :
    ContinuousAt (expSum W) v := by
  have h : ∀ t ∈ W, ContinuousAt (fun v : ℝ => ((|v| : ℝ) : ℂ) ^ (I * t)) v := fun t _ =>
    (continuous_ofReal.comp continuous_abs).continuousAt.cpow continuousAt_const
      (ofReal_mem_slitPlane.2 (abs_pos.2 hv))
  have := tendsto_finsetSum W h
  unfold expSum
  exact this

/-! ### The kernel and the weighted square -/

/-- **The smoothing kernel.** For a width $H$ and a scale $B$, the function
$k(x) = B \beta(Bx/H)$, where $\beta$ is the symmetric bump. -/
@[expose] public def smoothKernel (H B x : ℝ) : ℝ := B * symBump (B * x / H)

/-- **The weighted square.** For a finite set $W$ of reals, $g(v) = \psi(v) |R_W(v)|^2$, where
$\psi$ is the bump equal to $1$ on $[1/4, 4]$ and vanishing outside $(1/8, 8)$. -/
@[expose] public def weightedSq (W : Finset ℝ) (v : ℝ) : ℝ :=
  radialBump (1 / 4) 4 v * ‖expSum W v‖ ^ 2

/-- **The smoothed exponential sum as a convolution.** For $B \ge 0$,
$\tilde R(u)^2 = \int k(u - v) g(v) \, dv$. -/
public theorem smoothedExpSum_sq (W : Finset ℝ) {H B : ℝ} (hB : 0 ≤ B) (u : ℝ) :
    smoothedExpSum W H B u ^ 2 = ∫ v, smoothKernel H B (u - v) * weightedSq W v := by
  unfold smoothedExpSum
  rw [Real.sq_sqrt (integral_nonneg fun v => by
    have := symBump_nonneg (B * (u - v) / H)
    have := radialBump_nonneg (1 / 4) 4 v
    positivity)]
  congr 1
  ext v
  unfold smoothKernel weightedSq
  ring

/-- **The kernel is nonnegative.** For $B \ge 0$, $k(x) = B \beta(Bx/H) \ge 0$. -/
public theorem smoothKernel_nonneg {H B : ℝ} (hB : 0 ≤ B) (x : ℝ) : 0 ≤ smoothKernel H B x :=
  mul_nonneg hB (symBump_nonneg _)

/-- **The kernel is bounded.** For $B \ge 0$, $k(x) = B \beta(Bx/H) \le B$. -/
public theorem smoothKernel_le {H B : ℝ} (hB : 0 ≤ B) (x : ℝ) : smoothKernel H B x ≤ B :=
  mul_le_of_le_one_right hB (symBump_le_one _)

/-- **Support of the kernel.** For $H, B > 0$, $k(x) = B \beta(Bx/H)$ vanishes when
$|x| \ge 2H/B$. -/
public theorem smoothKernel_eq_zero {H B x : ℝ} (hH : 0 < H) (hB : 0 < B)
    (hx : 2 * H / B ≤ |x|) : smoothKernel H B x = 0 := by
  unfold smoothKernel
  rw [symBump_eq_zero, mul_zero]
  rw [abs_div, abs_mul, abs_of_pos hB, abs_of_pos hH, le_div_iff₀ hH]
  rw [div_le_iff₀ hB] at hx
  linarith

/-- **Smoothness of the kernel.** The kernel $k(x) = B \beta(Bx/H)$ is infinitely
differentiable. -/
public theorem contDiff_smoothKernel (H B : ℝ) : ContDiff ℝ ∞ (smoothKernel H B) := by
  unfold smoothKernel
  exact contDiff_const.mul (contDiff_symBump.comp (by fun_prop))

/-- **Compact support of the reflected kernel.** For $H, B > 0$ and real $u$, the function
$v \mapsto k(u - v)$ has compact support. -/
public theorem hasCompactSupport_smoothKernel_sub {H B : ℝ} (hH : 0 < H) (hB : 0 < B)
    (u : ℝ) : HasCompactSupport fun v => smoothKernel H B (u - v) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := u - 2 * H / B) (b := u + 2 * H / B))
    fun v hv => ?_
  refine smoothKernel_eq_zero hH hB ?_
  have hD : 0 < 2 * H / B := by positivity
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
  rcases hv with hv | hv
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith)]; linarith

/-- **Compact support of the kernel.** For $H, B > 0$ the kernel $k(x) = B \beta(Bx/H)$ has
compact support. -/
public theorem hasCompactSupport_smoothKernel {H B : ℝ} (hH : 0 < H) (hB : 0 < B) :
    HasCompactSupport (smoothKernel H B) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * H / B)) (b := 2 * H / B))
    fun v hv => ?_
  refine smoothKernel_eq_zero hH hB ?_
  have hD : 0 < 2 * H / B := by positivity
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
  rcases hv with hv | hv
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- **The kernel is even.** $k(-x) = k(x)$. -/
public theorem smoothKernel_neg (H B x : ℝ) : smoothKernel H B (-x) = smoothKernel H B x := by
  unfold smoothKernel symBump
  rw [show B * -x / H = -(B * x / H) by ring, abs_neg]

/-- **Translation invariance.** For real $u$, $\int k(u - v) \, dv = \int k$. -/
public theorem integral_smoothKernel_sub (H B u : ℝ) :
    ∫ v, smoothKernel H B (u - v) = ∫ x, smoothKernel H B x := by
  rw [← integral_sub_right_eq_self (smoothKernel H B) u]
  congr 1
  ext v
  rw [← smoothKernel_neg, neg_sub]

/-- **Mass of the kernel.** For $H, B > 0$, $\int k \le 4H$. -/
public theorem integral_smoothKernel_le {H B : ℝ} (hH : 0 < H) (hB : 0 < B) :
    ∫ x, smoothKernel H B x ≤ 4 * H := by
  set D := 2 * H / B
  have hD : 0 ≤ D := by positivity
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-D) D) fun x hx => by
    refine smoothKernel_eq_zero hH hB ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := B) (by simp [Real.volume_Icc])
    fun x _ => ?_).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (smoothKernel_nonneg hB.le x)]
    exact smoothKernel_le hB.le x
  · rw [Real.volume_real_Icc_of_le (by linarith)]
    simp only [D]
    field_simp
    ring

/-- **The weighted square is nonnegative.** For a finite set $W$ of reals and real $v$,
$\psi(v) |R_W(v)|^2 \ge 0$, where $\psi$ is the bump equal to $1$ on $[1/4, 4]$ and vanishing
outside $(1/8, 8)$. -/
public theorem weightedSq_nonneg (W : Finset ℝ) (v : ℝ) : 0 ≤ weightedSq W v :=
  mul_nonneg (radialBump_nonneg _ _ _) (sq_nonneg _)

/-- **Support of the weighted square.** The weighted square $g(v) = \psi(v) |R_W(v)|^2$
vanishes unless $1/8 < v < 8$. -/
public theorem weightedSq_eq_zero (W : Finset ℝ) {v : ℝ} (hv : v ∉ Set.Ioo (1 / 8 : ℝ) 8) :
    weightedSq W v = 0 := by
  unfold weightedSq
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hv
  rcases hv with hv | hv
  · rw [radialBump_eq_zero_of_le (by norm_num) (by linarith), zero_mul]
  · rw [radialBump_eq_zero_of_ge (by norm_num) (by linarith), zero_mul]

/-- **Bound for the weighted square.** $g(v) = \psi(v) |R_W(v)|^2 \le |W|^2$. -/
public theorem weightedSq_le (W : Finset ℝ) (v : ℝ) : weightedSq W v ≤ (W.card : ℝ) ^ 2 := by
  unfold weightedSq
  have h1 := norm_expSum_le_card W v
  have h2 := radialBump_le_one (1 / 4) 4 v
  have h3 := radialBump_nonneg (1 / 4) 4 v
  have h4 : ‖expSum W v‖ ^ 2 ≤ (W.card : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg ‖expSum W v‖]

/-- **Continuity of the weighted square.** The weighted square $g(v) = \psi(v) |R_W(v)|^2$
is continuous. -/
public theorem continuous_weightedSq (W : Finset ℝ) : Continuous (weightedSq W) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_or_ge v (1 / 8) with hv | hv
  · have : weightedSq W =ᶠ[nhds v] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hv] with y hy
      exact weightedSq_eq_zero W fun h => (lt_irrefl _ (h.1.trans hy))
    exact continuousAt_const.congr_of_eventuallyEq this
  · exact (contDiff_radialBump _ _).continuous.continuousAt.mul
      (((continuousAt_expSum W (by linarith)).norm).pow 2)

/-- **Compact support of the weighted square.** For a finite set $W$ of reals, the function
$v \mapsto \psi(v) |R_W(v)|^2$ has compact support, where $\psi$ is the bump equal to $1$ on
$[1/4, 4]$ and vanishing outside $(1/8, 8)$. -/
public theorem hasCompactSupport_weightedSq (W : Finset ℝ) : HasCompactSupport (weightedSq W) :=
  HasCompactSupport.intro (isCompact_Icc (a := 1 / 8) (b := 8)) fun _ hv =>
    weightedSq_eq_zero W fun h => hv ⟨h.1.le, h.2.le⟩

/-! ### Cauchy–Schwarz and the fourth moment -/

-- Cauchy–Schwarz for a nonnegative compactly supported weight:
-- `(∫ w h)² ≤ (∫ w) (∫ w h²)`.
private theorem sq_integral_mul_le {w h : ℝ → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (hw0 : ∀ x, 0 ≤ w x) (hh : Continuous h) :
    (∫ x, w x * h x) ^ 2 ≤ (∫ x, w x) * ∫ x, w x * h x ^ 2 := by
  have i0 : Integrable w := hw.integrable_of_hasCompactSupport hwc
  have i1 : Integrable fun x => w x * h x :=
    (hw.mul hh).integrable_of_hasCompactSupport hwc.mul_right
  have i2 : Integrable fun x => w x * h x ^ 2 :=
    (hw.mul (hh.pow 2)).integrable_of_hasCompactSupport hwc.mul_right
  have key : ∀ s : ℝ, 0 ≤ (∫ x, w x) * (s * s) + (-2 * ∫ x, w x * h x) * s +
      ∫ x, w x * h x ^ 2 := by
    intro s
    have e : (fun x => w x * (h x - s) ^ 2) =
        fun x => (w x * h x ^ 2 + (-2 * s) * (w x * h x)) + (s * s) * w x := by
      ext x; ring
    have hnn : 0 ≤ ∫ x, w x * (h x - s) ^ 2 :=
      integral_nonneg fun x => mul_nonneg (hw0 x) (sq_nonneg _)
    rw [e, integral_add (f := fun x => w x * h x ^ 2 + -2 * s * (w x * h x))
      (g := fun x => s * s * w x) (i2.add (i1.const_mul _)) (i0.const_mul _),
      integral_add (f := fun x => w x * h x ^ 2) (g := fun x => -2 * s * (w x * h x)) i2
        (i1.const_mul _), integral_const_mul, integral_const_mul] at hnn
    linarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

/-- **Fourth moment of the smoothed exponential sum.** For $H, B > 0$ and every finite set $W$
of reals, $\int_{\mathbb R} \tilde R(u)^4 \, du \le 16 H^2 \int_{1/8}^{8} |R_W(v)|^4 \, dv$,
where $\tilde R$ is the smoothed exponential sum of width $H$ and scale $B$. -/
public theorem integral_smoothedExpSum_pow_four_le (W : Finset ℝ) {H B : ℝ} (hH : 0 < H)
    (hB : 0 < B) :
    ∫ u, smoothedExpSum W H B u ^ 4 ≤ 16 * H ^ 2 * ∫ v in (1 / 8 : ℝ)..8, ‖expSum W v‖ ^ 4 := by
  set k := smoothKernel H B with hk
  set g := weightedSq W with hg
  set A := ∫ x, k x with hA
  have hkc : Continuous k := (contDiff_smoothKernel H B).continuous
  have hgc : Continuous g := continuous_weightedSq W
  have hA0 : 0 ≤ A := integral_nonneg fun x => smoothKernel_nonneg hB.le x
  have hA4 : A ≤ 4 * H := integral_smoothKernel_le hH hB
  set J : ℝ → ℝ := fun u => ∫ v, k (u - v) * g v ^ 2 with hJ
  -- pointwise Cauchy–Schwarz
  have hpt : ∀ u, smoothedExpSum W H B u ^ 4 ≤ A * J u := by
    intro u
    rw [show smoothedExpSum W H B u ^ 4 = (smoothedExpSum W H B u ^ 2) ^ 2 by ring,
      smoothedExpSum_sq W hB.le u]
    have := sq_integral_mul_le (w := fun v => k (u - v)) (h := g)
      (hkc.comp (continuous_const.sub continuous_id)) (hasCompactSupport_smoothKernel_sub hH hB u)
      (fun v => smoothKernel_nonneg hB.le _) hgc
    rwa [integral_smoothKernel_sub H B u] at this
  -- integrability on the plane
  set D := 2 * H / B
  have hD : 0 < D := by positivity
  have hF : Integrable (Function.uncurry fun u v => k (u - v) * g v ^ 2)
      (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hkc.comp (continuous_fst.sub continuous_snd)).mul (hgc.comp continuous_snd |>.pow 2)
    · refine HasCompactSupport.intro ((isCompact_Icc (a := 1 / 8 - D) (b := 8 + D)).prod
        (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 8))) fun p hp => ?_
      change smoothKernel H B (p.1 - p.2) * weightedSq W p.2 ^ 2 = 0
      by_cases hv : p.2 ∈ Set.Ioo (1 / 8 : ℝ) 8
      · have hu : p.1 ∉ Set.Icc (1 / 8 - D) (8 + D) := fun hu =>
          hp (Set.mk_mem_prod hu ⟨hv.1.le, hv.2.le⟩)
        rw [smoothKernel_eq_zero hH hB, zero_mul]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with hu | hu
        · rw [abs_of_neg (by linarith [hv.1])]; linarith [hv.1]
        · rw [abs_of_pos (by linarith [hv.2])]; linarith [hv.2]
      · rw [weightedSq_eq_zero W hv]
        ring
  have hJi : Integrable J := hF.integral_prod_left
  have hJint : ∫ u, J u = A * ∫ v, g v ^ 2 := by
    rw [hJ, integral_integral_swap hF]
    simp_rw [integral_mul_const, integral_sub_right_eq_self k]
    rw [integral_const_mul]
  have hg2 : ∫ v, g v ^ 2 ≤ ∫ v in (1 / 8 : ℝ)..8, ‖expSum W v‖ ^ 4 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (1 / 8 : ℝ) 8)
      fun v hv => by
        rw [show g v = 0 from weightedSq_eq_zero W fun h => hv ⟨h.1, h.2.le⟩]
        ring,
      ← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (by exact (hgc.pow 2).intervalIntegrable _ _) ?_ ?_
    · refine ContinuousOn.intervalIntegrable fun v hv => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hv
      exact ((continuousAt_expSum W (by linarith [hv.1])).norm.pow 4).continuousWithinAt
    · intro v _
      simp only [hg, weightedSq]
      have h1 := radialBump_le_one (1 / 4) 4 v
      have h2 := radialBump_nonneg (1 / 4) 4 v
      have h3 : 0 ≤ ‖expSum W v‖ ^ 4 := by positivity
      calc (radialBump (1 / 4) 4 v * ‖expSum W v‖ ^ 2) ^ 2
          = radialBump (1 / 4) 4 v ^ 2 * ‖expSum W v‖ ^ 4 := by ring
        _ ≤ 1 * ‖expSum W v‖ ^ 4 := by gcongr; nlinarith
        _ = ‖expSum W v‖ ^ 4 := one_mul _
  have hg0 : 0 ≤ ∫ v, g v ^ 2 := integral_nonneg fun v => sq_nonneg _
  calc ∫ u, smoothedExpSum W H B u ^ 4 ≤ ∫ u, A * J u :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => by positivity)
          (hJi.const_mul A) (Filter.Eventually.of_forall hpt)
    _ = A * (A * ∫ v, g v ^ 2) := by rw [integral_const_mul, hJint]
    _ ≤ (4 * H) * ((4 * H) * ∫ v in (1 / 8 : ℝ)..8, ‖expSum W v‖ ^ 4) := by
        gcongr
    _ = 16 * H ^ 2 * ∫ v in (1 / 8 : ℝ)..8, ‖expSum W v‖ ^ 4 := by ring

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
