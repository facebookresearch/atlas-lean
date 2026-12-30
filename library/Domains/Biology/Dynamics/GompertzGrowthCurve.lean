/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Gompertz growth curve

The Gompertz growth curve with lower asymptote $y_i$, upper asymptote $y_f$ and shape
parameters $b$ and $c$ is the function $y(x) = y_i + (y_f - y_i)\exp(-b e^{-cx})$ of a real
variable $x$.

## Main definitions and results

* `gompertzCurve yi yf b c`: the Gompertz growth curve with lower asymptote `yi`, upper asymptote
  `yf` and shape parameters `b` and `c`, for any real parameters.
* `gompertzCurve_spec`: for $y_i < y_f$, $b > 0$ and $c > 0$, the curve tends to $y_i$ at
  $-\infty$ and to $y_f$ at $+\infty$, is strictly increasing, equals the curve with $b = 1$
  shifted to the right by $(\log b)/c$, and is the curve with $c = 1$ evaluated at $cx$.
-/

public section

namespace Domains.Biology.Dynamics.GompertzGrowthCurve

open Filter Topology

/-- **Gompertz growth curve.** For real numbers $y_i$, $y_f$, $b$ and $c$, the Gompertz growth
curve with lower asymptote $y_i$, upper asymptote $y_f$ and shape parameters $b$ and $c$ is the
function $y : \mathbb{R} \to \mathbb{R}$,

$$y(x) = y_i + (y_f - y_i)\exp\left(-b\,e^{-cx}\right).$$

The formula defines $y$ for all real $y_i$, $y_f$, $b$ and $c$; the growth curves are those with
$y_i < y_f$, $b > 0$ and $c > 0$, for which $y$ is increasing.

Source: as defined on the repository page [Gompertz growth
curve](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/microbiology/bacterial-growth-and-continuous-culture/microbial-growth/gompertz-growth-curve.md),
which credits [G. Mockaitis, *Mono- and Polyauxic Growth Kinetics: A Semi-Mechanistic Framework
for Complex Biological Dynamics* (Section 4, Eq. (18), p. 11)][mockaitis2026mono] (not read;
unverified). -/
noncomputable def gompertzCurve (yi yf b c : ℝ) (x : ℝ) : ℝ :=
  yi + (yf - yi) * Real.exp (-(b * Real.exp (-(c * x))))

theorem gompertzCurve_eq (yi yf b c x : ℝ) :
    gompertzCurve yi yf b c x = yi + (yf - yi) * Real.exp (-(b * Real.exp (-(c * x)))) := by
  unfold gompertzCurve
  rfl

/-- **Asymptotes, monotonicity and the roles of the shape parameters of the Gompertz growth
curve.** Let $y_i < y_f$, $b > 0$ and $c > 0$ be real numbers, and for real $\beta$ and $\gamma$
let $y_{\beta,\gamma}$ be the Gompertz growth curve with lower asymptote $y_i$, upper asymptote
$y_f$ and shape parameters $\beta$ and $\gamma$,

$$y_{\beta,\gamma}(x) = y_i + (y_f - y_i)\exp\left(-\beta\,e^{-\gamma x}\right).$$

Then:

1. $y_{b,c}(x) \to y_i$ as $x \to -\infty$;
2. $y_{b,c}(x) \to y_f$ as $x \to \infty$;
3. $y_{b,c}$ is strictly increasing;
4. $b$ sets the horizontal position of the curve: $y_{b,c}(x) = y_{1,c}(x - (\log b)/c)$ for
   every real $x$, so $y_{b,c}$ is the curve $y_{1,c}$ shifted to the right by $(\log b)/c$;
5. $c$ sets the steepness of the curve: $y_{b,c}(x) = y_{b,1}(cx)$ for every real $x$.

Source: as stated on the repository page [Gompertz growth
curve](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/microbiology/bacterial-growth-and-continuous-culture/microbial-growth/gompertz-growth-curve.md),
which says informally that the curve is increasing and that $b$ and $c$ set its horizontal position
and steepness, and credits [G. Mockaitis, *Mono- and Polyauxic Growth Kinetics: A Semi-Mechanistic
Framework for Complex Biological Dynamics* (Section 4, Eq. (18), p. 11)][mockaitis2026mono] (not
read; unverified). -/
theorem gompertzCurve_spec {yi yf b c : ℝ} (hy : yi < yf) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (gompertzCurve yi yf b c) atBot (𝓝 yi) ∧
      Tendsto (gompertzCurve yi yf b c) atTop (𝓝 yf) ∧
      StrictMono (gompertzCurve yi yf b c) ∧
      (∀ x, gompertzCurve yi yf b c x = gompertzCurve yi yf 1 c (x - Real.log b / c)) ∧
      ∀ x, gompertzCurve yi yf b c x = gompertzCurve yi yf b 1 (c * x) := by
  have hfun : gompertzCurve yi yf b c =
      fun x => yi + (yf - yi) * Real.exp (-(b * Real.exp (-(c * x)))) :=
    funext (gompertzCurve_eq yi yf b c)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- as `x → -∞`, the inner exponential tends to `∞` and the outer one to `0`
    have h1 : Tendsto (fun x : ℝ => Real.exp (-(b * Real.exp (-(c * x))))) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
        (Real.tendsto_exp_atTop.comp <| tendsto_neg_atBot_atTop.comp <|
          (tendsto_id.const_mul_atBot hc)).const_mul_atTop hb
    rw [hfun]
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
  · -- as `x → ∞`, the inner exponential tends to `0` and the outer one to `1`
    have h0 : Tendsto (fun x : ℝ => Real.exp (-(c * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
        tendsto_id.const_mul_atTop hc
    have h1 : Tendsto (fun x : ℝ => Real.exp (-(b * Real.exp (-(c * x))))) atTop
        (𝓝 (Real.exp (-(b * 0)))) :=
      (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.mul h0).neg)
    rw [hfun]
    convert tendsto_const_nhds.add (tendsto_const_nhds.mul h1) using 2
    simp
  · intro x x' hx
    have hd : 0 < yf - yi := sub_pos.2 hy
    rw [hfun]
    dsimp only
    gcongr
  · intro x
    have h : -(c * (x - Real.log b / c)) = Real.log b + -(c * x) := by
      field_simp
      ring
    rw [gompertzCurve_eq, gompertzCurve_eq, h, Real.exp_add, Real.exp_log hb, one_mul]
  · intro x
    rw [gompertzCurve_eq, gompertzCurve_eq, one_mul]

end Domains.Biology.Dynamics.GompertzGrowthCurve
