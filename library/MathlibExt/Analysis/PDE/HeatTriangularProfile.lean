/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.HeatKernelInitialValue
public import MathlibExt.MeasureTheory.Integral.IntervalIntegral.Tent
public import MathlibExt.Probability.Distributions.GaussianErf
import MathlibExt.Analysis.PDE.HeatKernelBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Heat evolution of a triangular initial profile

For the heat equation $u_t = 4 u_{xx}$ on the real line with the triangular initial profile
$g(x) = \max(1 - |x|, 0)$, the heat-kernel solution has a closed form in terms of the error
function and Gaussians. This file computes it from the heat-kernel convolution and derives that
the closed form is a bounded solution for $t > 0$ whose values tend to $g(x)$ as $t \to 0^+$, for
every $x$.

## Main definitions

* `MathlibExt.Analysis.PDE.HeatKernel.triangularProfile`: the profile $\max(1 - |x|, 0)$, the tent
  function `MathlibExt.MeasureTheory.Tent.tent` on the base $[-1, 1]$.
* `MathlibExt.Analysis.PDE.HeatKernel.triangularProfileHeat`: the closed form $u(x, t)$.

## Main results

* `MathlibExt.Analysis.PDE.HeatKernel.triangularProfile_apply`: the profile is
  $\max(1 - |x|, 0)$.
* `MathlibExt.Analysis.PDE.HeatKernel.heatSolution_triangularProfile`: for $t > 0$ the
  heat-kernel convolution of the profile at time $4t$ is the closed form.
* `MathlibExt.Analysis.PDE.HeatKernel.triangularProfileHeat_isBoundedSolution`: the closed form
  solves $u_t = 4 u_{xx}$ for $t > 0$, is bounded and has initial trace $g$.
* `MathlibExt.Analysis.PDE.HeatKernel.triangularProfileHeat_mem_Icc`: its values lie in $[0, 1]$.

## Implementation notes

* The equation $u_t = 4u_{xx}$ is the heat equation $v_\tau = v_{xx}$ of `heatSolution` in the
  time variable $\tau = 4t$, and the heat kernel at time $4t$ is
  $(s\sqrt\pi)^{-1} e^{-x^2/s^2}$ with $s = 4\sqrt t$.
* The error function is `ProbabilityTheory.erf`, with $\operatorname{erf}(z) =
  2\pi^{-1/2}\int_0^z e^{-w^2}\,dw$.

## References

* [V. Ivrii, *Partial Differential Equations* (not read; unverified)][ivrii2021pde]
-/

@[expose] public section

open MeasureTheory Filter Topology Set Real ProbabilityTheory

namespace MathlibExt.Analysis.PDE.HeatKernel

/-- **Triangular profile.** The triangular profile is the function $g : \mathbb{R} \to \mathbb{R}$
with $g(x) = \max(1 - |x|, 0)$: it vanishes outside $[-1, 1]$, equals $1 + x$ on $[-1, 0]$ and
$1 - x$ on $[0, 1]$, and has its corners at $x = -1$, $0$ and $1$. It is defined as the tent
function `MathlibExt.MeasureTheory.Tent.tent` with $c = -1$ and $\varepsilon = 2$, the function
$x \mapsto \max(0, \min(x + 1, 1 - x))$ on the base $[-1, 1]$; `triangularProfile_apply` gives the
formula $\max(1 - |x|, 0)$.

Source: [V. Ivrii, *Partial Differential Equations* (§3.1, Example 3.1.1,
pp. 103–104) (not read; unverified)][ivrii2021pde]. -/
noncomputable def triangularProfile : ℝ → ℝ :=
  MathlibExt.MeasureTheory.Tent.tent (-1) 2

/-- **The triangular profile is $\max(1 - |x|, 0)$.** For every real $x$, the triangular profile,
the tent function on the base $[-1, 1]$, takes the value $g(x) = \max(1 - |x|, 0)$.

Source: derived here, from the definition of `MathlibExt.MeasureTheory.Tent.tent`, since
$\min(x + 1, 1 - x) = 1 - |x|$. -/
theorem triangularProfile_apply (x : ℝ) : triangularProfile x = max (1 - |x|) 0 := by
  rw [triangularProfile, MathlibExt.MeasureTheory.Tent.tent, max_comm (0 : ℝ)]
  congr 1
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, min_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos hx, min_eq_left (by linarith)]
    ring

/-- **Heat evolution of the triangular profile, closed form.** For real $x$ and $t$, put
$s = 4\sqrt t$, $z_+ = (x + 1)/s$, $z_0 = x/s$ and $z_- = (x - 1)/s$, and let
$\operatorname{erf}(z) = 2\pi^{-1/2}\int_0^z e^{-w^2}\,dw$ be the error function. The closed form
is

$$u(x, t) = \frac{1 + x}{2}\bigl(\operatorname{erf}(z_+) - \operatorname{erf}(z_0)\bigr) +
\frac{1 - x}{2}\bigl(\operatorname{erf}(z_0) - \operatorname{erf}(z_-)\bigr) +
\frac{s}{2\sqrt\pi}\bigl(e^{-z_+^2} + e^{-z_-^2} - 2e^{-z_0^2}\bigr).$$

The formula is meant for $t > 0$. The definition does not require it: for $t \le 0$, where
$\sqrt t = 0$, divisions by zero are read as $0$.

Source: [V. Ivrii, *Partial Differential Equations* (§3.1, Example 3.1.1,
pp. 103–104) (not read; unverified)][ivrii2021pde]. -/
noncomputable def triangularProfileHeat (x t : ℝ) : ℝ :=
  (1 + x) / 2 * (erf ((x + 1) / (4 * √t)) - erf (x / (4 * √t))) +
    (1 - x) / 2 * (erf (x / (4 * √t)) - erf ((x - 1) / (4 * √t))) +
    4 * √t / (2 * √π) * (rexp (-((x + 1) / (4 * √t)) ^ 2) +
      rexp (-((x - 1) / (4 * √t)) ^ 2) - 2 * rexp (-(x / (4 * √t)) ^ 2))

-- The heat kernel at time `4t` against an affine function, integrated over an interval, by an
-- explicit primitive in terms of the error function and a Gaussian.
private theorem integral_heatKernel_mul_affine {t : ℝ} (ht : 0 < t) (x a b c d : ℝ) :
    ∫ y in a..b, heatKernel ℝ (4 * t) (x - y) * (c + d * y) =
      ((c + d * x) / 2 * erf ((b - x) / (4 * √t)) -
          d * (4 * √t) / (2 * √π) * rexp (-((b - x) / (4 * √t)) ^ 2)) -
        ((c + d * x) / 2 * erf ((a - x) / (4 * √t)) -
          d * (4 * √t) / (2 * √π) * rexp (-((a - x) / (4 * √t)) ^ 2)) := by
  set s : ℝ := 4 * √t with hs
  have hs0 : 0 < s := by positivity
  have hsq : s ^ 2 = 16 * t := by rw [hs, mul_pow, sq_sqrt ht.le]; ring
  have hpi : 0 < √π := sqrt_pos.2 pi_pos
  -- The heat kernel at time `4t` in the variable `w = (y - x) / s`.
  have hker : ∀ y, heatKernel ℝ (4 * t) (x - y) = (s * √π)⁻¹ * rexp (-((y - x) / s) ^ 2) := by
    intro y
    rw [heatKernel_real]
    congr 1
    · rw [neg_div, rpow_neg (by positivity), ← sqrt_eq_rpow]
      congr 1
      rw [show 4 * π * (4 * t) = s ^ 2 * π by rw [hsq]; ring, sqrt_mul (sq_nonneg s),
        sqrt_sq hs0.le]
    · congr 1
      field_simp
      rw [hsq]
      ring
  have hderiv : ∀ y, HasDerivAt (fun y => (c + d * x) / 2 * erf ((y - x) / s) -
      d * s / (2 * √π) * rexp (-((y - x) / s) ^ 2))
      (heatKernel ℝ (4 * t) (x - y) * (c + d * y)) y := by
    intro y
    have hw : HasDerivAt (fun y => (y - x) / s) (1 / s) y :=
      ((hasDerivAt_id y).sub_const x).div_const s
    have h1 := ((hasDerivAt_erf ((y - x) / s)).comp y hw).const_mul ((c + d * x) / 2)
    have hq : HasDerivAt (fun y => -((y - x) / s) ^ 2) (-(2 * ((y - x) / s) * (1 / s))) y :=
      (hw.pow 2).neg.congr_deriv (by norm_num)
    have h2 := hq.exp.const_mul (d * s / (2 * √π))
    convert h1.sub h2 using 1
    · rfl
    · rw [hker]
      field_simp
      ring
  have hcont : Continuous fun y => heatKernel ℝ (4 * t) (x - y) * (c + d * y) := by
    simp only [hker]
    fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    (hcont.intervalIntegrable a b)

/-- **Heat-kernel evolution of the triangular profile.** Let $g(x) = \max(1 - |x|, 0)$ be the
triangular profile and let $t > 0$. For every real $x$, the heat-kernel convolution of $g$ at time
$4t$,

$$\int_{\mathbb{R}} \frac{1}{s\sqrt\pi} e^{-(x - y)^2/s^2} g(y)\,dy, \qquad s = 4\sqrt t,$$

equals the closed form $u(x, t)$: with $z_+ = (x + 1)/s$, $z_0 = x/s$ and $z_- = (x - 1)/s$,

$$u(x, t) = \frac{1 + x}{2}\bigl(\operatorname{erf}(z_+) - \operatorname{erf}(z_0)\bigr) +
\frac{1 - x}{2}\bigl(\operatorname{erf}(z_0) - \operatorname{erf}(z_-)\bigr) +
\frac{s}{2\sqrt\pi}\bigl(e^{-z_+^2} + e^{-z_-^2} - 2e^{-z_0^2}\bigr),$$

where $\operatorname{erf}(z) = 2\pi^{-1/2}\int_0^z e^{-w^2}\,dw$.

Source: [V. Ivrii, *Partial Differential Equations* (§3.1, Example 3.1.1, pp. 103–104, with
Theorem 3.1.3, (3.1.14)–(3.1.17), p. 103) (not read; unverified)][ivrii2021pde]. -/
theorem heatSolution_triangularProfile {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatSolution triangularProfile (4 * t) x = triangularProfileHeat x t := by
  rw [heatSolution_of_pos _ (by positivity)]
  have hker : Continuous fun y : ℝ => heatKernel ℝ (4 * t) (x - y) := by
    simp only [heatKernel_real]
    fun_prop
  have hcont : Continuous fun y => heatKernel ℝ (4 * t) (x - y) * triangularProfile y :=
    hker.mul (MathlibExt.MeasureTheory.Tent.continuous_tent (-1) 2)
  have hzero : ∀ y ∉ Icc (-1 : ℝ) 1, heatKernel ℝ (4 * t) (x - y) * triangularProfile y = 0 := by
    intro y hy
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    have h0 : triangularProfile y = 0 := by
      rcases hy with hy | hy
      · exact MathlibExt.MeasureTheory.Tent.tent_eq_zero_of_le hy.le
      · exact MathlibExt.MeasureTheory.Tent.tent_eq_zero_of_ge (by linarith)
    rw [h0, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
  have h1 : ∫ y in (-1 : ℝ)..0, heatKernel ℝ (4 * t) (x - y) * triangularProfile y =
      ∫ y in (-1 : ℝ)..0, heatKernel ℝ (4 * t) (x - y) * (1 + 1 * y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by norm_num)] at hy
    rw [triangularProfile_apply, abs_of_nonpos hy.2, max_eq_left (by linarith [hy.1])]
    ring
  have h2 : ∫ y in (0 : ℝ)..1, heatKernel ℝ (4 * t) (x - y) * triangularProfile y =
      ∫ y in (0 : ℝ)..1, heatKernel ℝ (4 * t) (x - y) * (1 + (-1) * y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by norm_num)] at hy
    rw [triangularProfile_apply, abs_of_nonneg hy.1, max_eq_left (by linarith [hy.2])]
    ring
  rw [h1, h2, integral_heatKernel_mul_affine ht, integral_heatKernel_mul_affine ht]
  unfold triangularProfileHeat
  have e0 : ((0 : ℝ) - x) / (4 * √t) = -(x / (4 * √t)) := by ring
  have em : ((-1 : ℝ) - x) / (4 * √t) = -((x + 1) / (4 * √t)) := by ring
  have ep : ((1 : ℝ) - x) / (4 * √t) = -((x - 1) / (4 * √t)) := by ring
  rw [e0, em, ep]
  simp only [erf_neg, neg_sq]
  ring

/-- **Heat evolution of a triangular initial profile.** Consider the heat equation
$u_t = 4 u_{xx}$ on the real line with the triangular initial profile $g(x) = \max(1 - |x|, 0)$.
For $t > 0$ put $s = 4\sqrt t$, $z_+ = (x + 1)/s$, $z_0 = x/s$ and $z_- = (x - 1)/s$, and let

$$u(x, t) = \frac{1 + x}{2}\bigl(\operatorname{erf}(z_+) - \operatorname{erf}(z_0)\bigr) +
\frac{1 - x}{2}\bigl(\operatorname{erf}(z_0) - \operatorname{erf}(z_-)\bigr) +
\frac{s}{2\sqrt\pi}\bigl(e^{-z_+^2} + e^{-z_-^2} - 2e^{-z_0^2}\bigr),$$

where $\operatorname{erf}(z) = 2\pi^{-1/2}\int_0^z e^{-w^2}\,dw$. Then $u$ is a bounded solution
for $t > 0$ with initial trace $g$:

- for every $t > 0$ the function $x \mapsto u(x, t)$ is twice differentiable, and for every $x$
  the function $\tau \mapsto u(x, \tau)$ is differentiable at $t$ with
  $u_t(x, t) = 4 u_{xx}(x, t)$;
- there is a constant $M$ with $|u(x, t)| \le M$ for every $x$ and every $t > 0$;
- for every $x$, including the corners $x = -1$, $0$ and $1$ of the profile, $u(x, t) \to g(x)$
  as $t \to 0^+$.

The formula is for positive time: at $t = 0$ the data are imposed by the limit, not by setting
$s = 0$ in the formula.

Source: [V. Ivrii, *Partial Differential Equations* (§3.1, Example 3.1.1, pp. 103–104, with
Theorem 3.1.3, (3.1.14)–(3.1.17), p. 103) (not read; unverified)][ivrii2021pde]. -/
theorem triangularProfileHeat_isBoundedSolution :
    (∀ t, 0 < t → Differentiable ℝ (fun y => triangularProfileHeat y t) ∧
        Differentiable ℝ (deriv fun y => triangularProfileHeat y t)) ∧
      (∀ t, 0 < t → ∀ x, HasDerivAt (fun τ => triangularProfileHeat x τ)
        (4 * deriv (deriv fun y => triangularProfileHeat y t) x) t) ∧
      (∃ M, ∀ t, 0 < t → ∀ x, |triangularProfileHeat x t| ≤ M) ∧
      ∀ x, Tendsto (fun t => triangularProfileHeat x t) (𝓝[>] 0) (𝓝 (triangularProfile x)) := by
  have hg : Continuous triangularProfile := MathlibExt.MeasureTheory.Tent.continuous_tent (-1) 2
  have hg1 : ∀ y, |triangularProfile y| ≤ 1 := fun y => by
    rw [triangularProfile_apply, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [abs_nonneg y]) zero_le_one
  have hb : ∃ M, ∀ x, |triangularProfile x| ≤ M := ⟨1, hg1⟩
  have heq : ∀ t, 0 < t →
      (fun y => triangularProfileHeat y t) = heatSolution triangularProfile (4 * t) :=
    fun t ht => funext fun y => (heatSolution_triangularProfile ht y).symm
  refine ⟨fun t ht => ?_, fun t ht x => ?_, ⟨1, fun t ht x => ?_⟩, fun x => ?_⟩
  · rw [heq t ht]
    have h4 : (0 : ℝ) < 4 * t := by positivity
    exact ⟨fun y => (heatSolution_hasDerivAt_space hg hb h4 y).differentiableAt,
      fun y => (heatSolution_hasDerivAt_space_two hg hb h4 y).differentiableAt⟩
  · rw [heq t ht]
    refine (heatSolution_hasDerivAt_time_scaled hg hb (by norm_num : (0 : ℝ) < 4) ht
      x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
    exact (heatSolution_triangularProfile hτ x).symm
  · rw [← heatSolution_triangularProfile ht]
    exact abs_heatSolution_le hg hg1 _ _
  · refine (heatSolution_tendsto_zero_scaled hg hb (by norm_num : (0 : ℝ) < 4) x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact heatSolution_triangularProfile ht x

/-- **The heat evolution of the triangular profile stays in $[0, 1]$.** Let
$g(x) = \max(1 - |x|, 0)$ be the triangular profile and let $u(x, t)$ be the closed form of its
heat evolution under $u_t = 4 u_{xx}$: with $s = 4\sqrt t$, $z_+ = (x + 1)/s$, $z_0 = x/s$ and
$z_- = (x - 1)/s$,

$$u(x, t) = \frac{1 + x}{2}\bigl(\operatorname{erf}(z_+) - \operatorname{erf}(z_0)\bigr) +
\frac{1 - x}{2}\bigl(\operatorname{erf}(z_0) - \operatorname{erf}(z_-)\bigr) +
\frac{s}{2\sqrt\pi}\bigl(e^{-z_+^2} + e^{-z_-^2} - 2e^{-z_0^2}\bigr).$$

For every $t > 0$ and every real $x$, $0 \le u(x, t) \le 1$.

Source: derived here, from `heatSolution_nonneg` and `heatSolution_mono`: $u$ is the heat-kernel
convolution of $g$ at time $4t$, the kernel is positive with total mass $1$, and $0 \le g \le 1$. -/
theorem triangularProfileHeat_mem_Icc {t : ℝ} (ht : 0 < t) (x : ℝ) :
    triangularProfileHeat x t ∈ Icc 0 1 := by
  rw [← heatSolution_triangularProfile ht]
  have hnn : ∀ y, 0 ≤ triangularProfile y := MathlibExt.MeasureTheory.Tent.tent_nonneg (-1) 2
  have hle : ∀ y, triangularProfile y ≤ 1 := fun y => by
    rw [triangularProfile_apply]
    exact max_le (by linarith [abs_nonneg y]) zero_le_one
  refine ⟨heatSolution_nonneg hnn _ _, ?_⟩
  have hg : Continuous triangularProfile := MathlibExt.MeasureTheory.Tent.continuous_tent (-1) 2
  have h := heatSolution_mono hg continuous_const
    ⟨1, fun y => abs_le.2 ⟨by linarith [hnn y], hle y⟩⟩ ⟨1, fun _ => by simp⟩ hle (4 * t) x
  simpa only [heatSolution_const] using h

end MathlibExt.Analysis.PDE.HeatKernel
