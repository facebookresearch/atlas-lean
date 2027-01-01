/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The stationary profile of a forced Dirichlet heat flow on an interval

For $L > 0$, $k \neq 0$, endpoint temperatures $a, b$ and a source $f$ that is continuous on
$[0, L]$, the function

$$v(x) = a\left(1 - \frac{x}{L}\right) + \frac{b x}{L} +
  \frac1k \int_0^L \min(x, y)\left(1 - \frac{\max(x, y)}{L}\right) f(y)\,dy$$

takes the values $a$ at $0$ and $b$ at $L$ and satisfies $-k v'' = f$ on $(0, L)$. This is the
stationary profile of the heat flow $u_t = k u_{xx} + f(x)$ on $[0, L]$ with $u(0, t) = a$ and
$u(L, t) = b$.

## Main results

* `MathlibExt.Analysis.PDE.HeatStationaryProfile.stationaryProfile_spec`: the endpoint values of
  $v$ and the equation $-k v'' = f$ on $(0, L)$.

## Implementation notes

On $[0, L]$ the integral splits at $x$ into $(1 - x/L) A(x) + x B(x)$, with
$A(x) = \int_0^x y f(y)\,dy$ and $B(x) = \int_x^L (1 - y/L) f(y)\,dy$; the fundamental theorem of
calculus differentiates $A$ and $B$ at every point of $(0, L)$, where $f$ is continuous.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.HeatStationaryProfile

open Set Filter Topology MeasureTheory

-- The profile takes the endpoint values `a` and `b` and satisfies `-k v'' = f` on `(0, L)`.
theorem stationaryProfile_spec {L k a b : ℝ} (hL : 0 < L) (hk : k ≠ 0) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) :
    let v : ℝ → ℝ := fun x => a * (1 - x / L) + b * x / L +
      1 / k * ∫ y in (0 : ℝ)..L, min x y * (1 - max x y / L) * f y
    v 0 = a ∧ v L = b ∧ ∀ x ∈ Ioo 0 L,
      DifferentiableAt ℝ v x ∧ DifferentiableAt ℝ (deriv v) x ∧ -k * deriv (deriv v) x = f x := by
  intro v
  set A : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, y * f y with hA
  set B : ℝ → ℝ := fun x => ∫ y in x..L, (1 - y / L) * f y with hB
  have hcont : ∀ x, ContinuousOn (fun y => min x y * (1 - max x y / L) * f y) (Icc 0 L) :=
    fun x => ((continuous_const.min continuous_id).continuousOn.mul
      (continuous_const.sub ((continuous_const.max continuous_id).div_const L)).continuousOn).mul hf
  have hint : ∀ x c d, c ∈ Icc 0 L → d ∈ Icc 0 L →
      IntervalIntegrable (fun y => min x y * (1 - max x y / L) * f y) volume c d := by
    intro x c d hc hd
    exact ((hcont x).mono (uIcc_subset_Icc hc hd)).intervalIntegrable
  have hsplit : ∀ x ∈ Icc 0 L,
      (∫ y in (0 : ℝ)..L, min x y * (1 - max x y / L) * f y) = (1 - x / L) * A x + x * B x := by
    intro x hx
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint x 0 x ⟨le_rfl, hL.le⟩ hx) (hint x x L hx ⟨hL.le, le_rfl⟩)]
    congr 1
    · rw [hA, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx.1] at hy
      simp only [min_eq_right hy.2, max_eq_left hy.2]
      ring
    · rw [hB, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx.2] at hy
      simp only [min_eq_left hy.1, max_eq_right hy.1]
      ring
  have hL0 : L ≠ 0 := hL.ne'
  -- the smooth expression that `v` agrees with on `[0, L]`
  set w : ℝ → ℝ := fun x => a * (1 - x / L) + b * x / L + 1 / k * ((1 - x / L) * A x + x * B x)
    with hw
  have hvw : ∀ x ∈ Icc 0 L, v x = w x := fun x hx => by
    simp only [v, hw, hsplit x hx]
  have hAd : ∀ x ∈ Ioo 0 L, HasDerivAt A (x * f x) x := by
    intro x hx
    have hfx : ContinuousAt f x := hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hcy : ContinuousOn (fun y => y * f y) (Icc 0 L) := continuousOn_id.mul hf
    refine intervalIntegral.integral_hasDerivAt_right
      ((hcy.mono (uIcc_subset_Icc ⟨le_rfl, hL.le⟩ (Ioo_subset_Icc_self hx))).intervalIntegrable)
      ((hcy.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (continuousAt_id.mul hfx)
  have hBd : ∀ x ∈ Ioo 0 L, HasDerivAt B (-((1 - x / L) * f x)) x := by
    intro x hx
    have hfx : ContinuousAt f x := hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hcy : ContinuousOn (fun y => (1 - y / L) * f y) (Icc 0 L) :=
      (continuous_const.sub (continuous_id.div_const L)).continuousOn.mul hf
    refine intervalIntegral.integral_hasDerivAt_left
      ((hcy.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hx) ⟨hL.le, le_rfl⟩)).intervalIntegrable)
      ((hcy.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      ((continuousAt_const.sub (continuousAt_id.div_const L)).mul hfx)
  -- first derivative of `w` on `(0, L)`
  set w' : ℝ → ℝ := fun x => -a / L + b / L + 1 / k * (-(1 / L) * A x + B x) with hw'
  have hwd : ∀ x ∈ Ioo 0 L, HasDerivAt w (w' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => 1 - x / L) (-(1 / L)) x := by
      simpa using (hasDerivAt_id x).div_const L |>.const_sub 1
    have h2 : HasDerivAt (fun x => (1 - x / L) * A x + x * B x)
        (-(1 / L) * A x + (1 - x / L) * (x * f x) + (1 * B x + x * -((1 - x / L) * f x))) x :=
      (h1.mul (hAd x hx)).add ((hasDerivAt_id x).mul (hBd x hx))
    have h3 : HasDerivAt w (a * -(1 / L) + b * 1 / L + 1 / k * (-(1 / L) * A x +
        (1 - x / L) * (x * f x) + (1 * B x + x * -((1 - x / L) * f x)))) x :=
      ((h1.const_mul a).add (((hasDerivAt_id x).const_mul b).div_const L)).add
        (h2.const_mul (1 / k))
    refine h3.congr_deriv ?_
    simp only [hw']
    ring
  -- second derivative of `w` on `(0, L)`
  have hwd2 : ∀ x ∈ Ioo 0 L, HasDerivAt w' (1 / k * -f x) x := by
    intro x hx
    have h := ((hAd x hx).const_mul (-(1 / L))).add (hBd x hx)
    convert ((h.const_mul (1 / k)).const_add (-a / L + b / L)) using 1
    field_simp
    ring
  have hev : ∀ x ∈ Ioo 0 L, v =ᶠ[𝓝 x] w := fun x hx =>
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => hvw y (Ioo_subset_Icc_self hy)
  have hdv : ∀ x ∈ Ioo 0 L, HasDerivAt v (w' x) x := fun x hx =>
    (hwd x hx).congr_of_eventuallyEq (hev x hx)
  have hderiv_ev : ∀ x ∈ Ioo 0 L, deriv v =ᶠ[𝓝 x] w' := fun x hx =>
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => (hdv y hy).deriv
  refine ⟨?_, ?_, fun x hx => ⟨(hdv x hx).differentiableAt, ?_, ?_⟩⟩
  · rw [hvw 0 ⟨le_rfl, hL.le⟩]
    simp [hw, hA, hB]
  · rw [hvw L ⟨hL.le, le_rfl⟩]
    simp only [hw, hB, intervalIntegral.integral_same, div_self hL0, sub_self, zero_mul,
      mul_zero, add_zero, zero_add]
    field_simp
  · exact ((hwd2 x hx).congr_of_eventuallyEq (hderiv_ev x hx)).differentiableAt
  · rw [((hwd2 x hx).congr_of_eventuallyEq (hderiv_ev x hx)).deriv]
    field_simp

end MathlibExt.Analysis.PDE.HeatStationaryProfile
