/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Series.NormalConvergence
public import MathlibExt.Analysis.PDE.HeatSmoothing
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Positivity and decay of the whole-space heat evolution

For the heat equation `u_t = Δu` on `ℝⁿ`, the evolution of initial data `g` at time `t > 0` is the
convolution `heatConvolution n g t` of `g` with the heat kernel. This module proves two of its
elementary properties.

## Main statements

* `MathlibExt.Analysis.PDE.HeatKernel.heatConvolution_pos`: for bounded continuous data `g ≥ 0`
  that is positive at one point, the evolution is positive at every point and every time `t > 0`.
* `MathlibExt.Analysis.PDE.HeatKernel.heatConvolution_supNorm_le_and_tendstoUniformly`: for
  integrable data, the supremum of the evolution at time `t > 0` is at most `(4πt)^(-n/2)` times
  the integral of `|g|`, and the evolution tends to zero uniformly as `t → ∞` when `n ≥ 1`.

## Basic properties

* `abs_heatConvolution_le`: the decay bound at a single point.

## Implementation notes

The decay bound only uses the integrability of `g`, so it is stated for integrable data, a class
that contains the smooth compactly supported functions; see the tests. Positivity holds in every
dimension, `n = 0` included.

## References

* [J. Kinnunen, *Partial Differential Equations* (§5.2, Remarks 5.3)][kinnunen2025pde]
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

@[expose] public section

namespace MathlibExt.Analysis.PDE.HeatKernel

-- The heat kernel on `E n` is its constant factor `(4πt)^(-n/2)` times a Gaussian factor in
-- `(0, 1]`.
private theorem heatKernel_E (n : ℕ) (t : ℝ) (z : E n) :
    heatKernel (E n) t z = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t)) := by
  unfold heatKernel
  rw [finrank_euclideanSpace_fin]

-- For `t > 0` the heat kernel is at most its value `(4πt)^(-n/2)` at the origin.
private theorem heatKernel_le (n : ℕ) {t : ℝ} (ht : 0 < t) (z : E n) :
    heatKernel (E n) t z ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := by
  rw [heatKernel_E]
  have hc : 0 ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := by positivity
  have he : Real.exp (-‖z‖ ^ 2 / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  calc (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t))
      ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left he hc
    _ = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := mul_one _

/-- **Instantaneous spread of nonnegative temperature.** In any dimension $n$, $n = 0$ included,
let $g : \mathbb R^n \to \mathbb R$ be bounded and continuous, with $g \ge 0$ and $g(y_0) > 0$ for
some point $y_0$. Then for every time $t > 0$ and every $x \in \mathbb R^n$ the heat evolution
$$u(x, t) = \int_{\mathbb R^n} (4\pi t)^{-n/2} e^{-|x - y|^2/(4t)}\, g(y)\, dy$$
is positive: a nonnegative initial temperature that is positive somewhere is positive everywhere
at every positive time.

Source: [J. Kinnunen, *Partial Differential Equations* (§5.2, Remarks 5.3(3),
p. 151)][kinnunen2025pde], stated there for $n \ge 1$. -/
theorem heatConvolution_pos {n : ℕ} {g : E n → ℝ} (hg : Continuous g) (hb : ∃ M, ∀ y, |g y| ≤ M)
    (hnn : ∀ y, 0 ≤ g y) {y₀ : E n} (hy₀ : 0 < g y₀) {t : ℝ} (ht : 0 < t) (x : E n) :
    0 < heatConvolution n g t x := by
  obtain ⟨M, hM⟩ := hb
  have hint : Integrable (fun y => g y * heatKernel (E n) t (x - y)) :=
    ((integrable_heatKernel ht).comp_sub_left x).bdd_mul hg.aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hM y)
  have hpos : ∀ y, 0 ≤ g y * heatKernel (E n) t (x - y) :=
    fun y => mul_nonneg (hnn y) (heatKernel_pos ht _).le
  unfold heatConvolution
  rw [integral_pos_iff_support_of_nonneg hpos hint]
  have hsub : {y | 0 < g y} ⊆ Function.support fun y => g y * heatKernel (E n) t (x - y) :=
    fun y hy => mul_ne_zero (ne_of_gt hy) (heatKernel_pos ht _).ne'
  exact lt_of_lt_of_le ((isOpen_lt continuous_const hg).measure_pos volume ⟨y₀, hy₀⟩)
    (measure_mono hsub)

-- The decay bound at one point: `|u(x, t)| ≤ (4πt)^(-n/2) ∫ |g|` for integrable `g` and `t > 0`.
theorem abs_heatConvolution_le {n : ℕ} {g : E n → ℝ} (hg : Integrable g) {t : ℝ} (ht : 0 < t)
    (x : E n) :
    |heatConvolution n g t x| ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * ∫ y, |g y| := by
  have hc : 0 ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := by positivity
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hg.abs.const_mul _) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (heatKernel_pos ht _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (heatKernel_le n ht _) (abs_nonneg _)

/-- **Uniform decay of the heat evolution.** Let $n \ge 1$, let $g : \mathbb R^n \to \mathbb R$ be
integrable, and let
$u(x, t) = (4\pi t)^{-n/2} \int_{\mathbb R^n} e^{-|x - y|^2/(4t)}\, g(y)\, dy$ be its heat
evolution. For every time $t > 0$,
$$\sup_{x \in \mathbb R^n} |u(x, t)| \le (4\pi t)^{-n/2} \int_{\mathbb R^n} |g(y)|\, dy,$$
the supremum taken in $[0, \infty]$, and $u(\cdot, t)$ tends to zero uniformly on $\mathbb R^n$ as
$t \to \infty$.

Source: [J. Kinnunen, *Partial Differential Equations* (§5.2, Remarks 5.3(4),
p. 151)][kinnunen2025pde], stated there for $n \ge 1$ and smooth compactly supported $g$. -/
theorem heatConvolution_supNorm_le_and_tendstoUniformly {n : ℕ} (hn : 0 < n) {g : E n → ℝ}
    (hg : Integrable g) :
    (∀ t, 0 < t → supNormOn (heatConvolution n g t) univ ≤
      ENNReal.ofReal ((4 * Real.pi * t) ^ (-(n : ℝ) / 2) * ∫ y, |g y|)) ∧
    TendstoUniformly (heatConvolution n g) 0 atTop := by
  refine ⟨fun t ht => iSup_le fun x => ENNReal.ofReal_le_ofReal ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using abs_heatConvolution_le hg ht x
  have hpow : Tendsto (fun t : ℝ => (4 * Real.pi * t) ^ (-((n : ℝ) / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 4 * Real.pi))
  have hlim : Tendsto (fun t : ℝ => (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * ∫ y, |g y|) atTop
      (𝓝 0) := by
    simpa only [neg_div, zero_mul] using hpow.mul_const (∫ y, |g y|)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds hε)] with t ht hlt x
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
  exact lt_of_le_of_lt (abs_heatConvolution_le hg ht x) hlt

end MathlibExt.Analysis.PDE.HeatKernel
