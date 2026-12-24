/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.AmariBump
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability criterion for Amari bump widths

Let `w` be a continuous kernel with primitive `W(a) = ∫_0^a w` (`kernelPrimitive w`), and let a
width `a₀` satisfy `W(a₀) + s = h`. If `w a₀ < 0`, then `(a - a₀) * (W(a) + s - h) < 0` for every
`a ≠ a₀` close to `a₀`; if `w a₀ > 0`, the product is positive there instead.

## Main results

* `Domains.Biology.Neuroscience.AmariBump.width_stability_of_continuous`: the statement for every
  continuous `w` and every real `a₀`.
* `WantedExt.Biology.Neuroscience.AmariBumpWanted.width_stability`: Amari's stability criterion for
  bump widths, for continuous, even and integrable `w` and `a₀ > 0`, derived from the former.

## Implementation notes

By the fundamental theorem of calculus, `W` has derivative `w a₀` at `a₀`, so the slope
`(W(a) - W(a₀)) / (a - a₀)` tends to `w a₀` as `a` tends to `a₀` with `a ≠ a₀`, and has the sign of
`w a₀` near `a₀` when `w a₀ ≠ 0`. Since `W(a₀) + s = h`, the product `(a - a₀) * (W(a) + s - h)` is
that slope times `(a - a₀) ^ 2`. The evenness and integrability of `w` and `0 < a₀` are not used:
`width_stability` keeps them as hypotheses of the statement it realizes.
-/

namespace Domains.Biology.Neuroscience.AmariBump

open Filter Topology
open WantedExt.Biology.Neuroscience.AmariBumpWanted

/-- **Stability criterion for bump widths, for any continuous kernel.** Let
$w : \mathbb{R} \to \mathbb{R}$ be continuous, let $W(a) = \int_0^a w(x)\,dx$ for every real $a$,
read as $-\int_a^0 w(x)\,dx$ when $a < 0$, and let $h$, $s$ and $a^*$ be real numbers with
$W(a^*) + s = h$. If $w(a^*) < 0$, there is $\delta > 0$ such that every real $a$ with
$0 < |a - a^*| < \delta$ satisfies $(a - a^*)(W(a) + s - h) < 0$. If $w(a^*) > 0$, there is
$\delta > 0$ such that every such $a$ satisfies $(a - a^*)(W(a) + s - h) > 0$.

Source: derived here. -/
public theorem width_stability_of_continuous {w : ℝ → ℝ} (hw : Continuous w) {h s a₀ : ℝ}
    (hbump : kernelPrimitive w a₀ + s = h) :
    (w a₀ < 0 → ∃ δ > 0, ∀ a, 0 < |a - a₀| → |a - a₀| < δ →
        (a - a₀) * (kernelPrimitive w a + s - h) < 0) ∧
      (0 < w a₀ → ∃ δ > 0, ∀ a, 0 < |a - a₀| → |a - a₀| < δ →
        0 < (a - a₀) * (kernelPrimitive w a + s - h)) := by
  subst hbump
  have hslope : Tendsto (slope (kernelPrimitive w) a₀) (𝓝[≠] a₀) (𝓝 (w a₀)) :=
    hasDerivAt_iff_tendsto_slope.1 (hw.integral_hasStrictDerivAt 0 a₀).hasDerivAt
  have hkey (a : ℝ) (ha : a ≠ a₀) :
      (a - a₀) * (kernelPrimitive w a + s - (kernelPrimitive w a₀ + s)) =
        (a - a₀) ^ 2 * slope (kernelPrimitive w) a₀ a := by
    have : a - a₀ ≠ 0 := sub_ne_zero.2 ha
    rw [slope_def_field]
    field_simp
    ring
  have hdelta {p : ℝ → Prop} (hp : ∀ᶠ a in 𝓝[≠] a₀, p a) :
      ∃ δ > 0, ∀ a, 0 < |a - a₀| → |a - a₀| < δ → p a := by
    obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hp)
    exact ⟨δ, hδ, fun a ha₀ haδ => hδp (by rwa [Real.dist_eq]) (sub_ne_zero.1 (abs_pos.1 ha₀))⟩
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · obtain ⟨δ, hδ, hδp⟩ := hdelta (hslope.eventually_lt_const hneg)
    refine ⟨δ, hδ, fun a ha₀ haδ => ?_⟩
    rw [hkey a (sub_ne_zero.1 (abs_pos.1 ha₀))]
    exact mul_neg_of_pos_of_neg (sq_pos_iff.2 (abs_pos.1 ha₀)) (hδp a ha₀ haδ)
  · obtain ⟨δ, hδ, hδp⟩ := hdelta (hslope.eventually_const_lt hpos)
    refine ⟨δ, hδ, fun a ha₀ haδ => ?_⟩
    rw [hkey a (sub_ne_zero.1 (abs_pos.1 ha₀))]
    exact mul_pos (sq_pos_iff.2 (abs_pos.1 ha₀)) (hδp a ha₀ haδ)

end Domains.Biology.Neuroscience.AmariBump

namespace WantedExt.Biology.Neuroscience.AmariBumpWanted

-- The proof does not use the evenness and integrability of `w` or `0 < a₀`, which the statement
-- keeps: it applies `Domains.Biology.Neuroscience.AmariBump.width_stability_of_continuous`.
set_option linter.unusedVariables false in
/-- **Amari's stability criterion for bump widths** (Amari 1977). Let `w` be continuous, even and
integrable, and let `a* > 0` satisfy `W(a*) + s = h`. If `w(a*) < 0`, there is `δ > 0` such that
every width `a` with `0 < |a - a*| < δ` has `(a - a*) (W(a) + s - h) < 0`, so the interface
equation moves `a` towards `a*`; if `w(a*) > 0`, there is `δ > 0` such that every such `a` has
`(a - a*) (W(a) + s - h) > 0`, so it moves `a` away from `a*`.

Source: S. Amari, "Dynamics of pattern formation in lateral-inhibition type neural fields",
Biol. Cybern. 27 (1977) 77–87. -/
@[nolint unusedArguments]
public theorem width_stability {w : ℝ → ℝ} (hw : IsKernel w) {h s a₀ : ℝ} (ha₀ : 0 < a₀)
    (hbump : kernelPrimitive w a₀ + s = h) :
    (w a₀ < 0 → ∃ δ > 0, ∀ a, 0 < |a - a₀| → |a - a₀| < δ →
        (a - a₀) * (kernelPrimitive w a + s - h) < 0) ∧
      (0 < w a₀ → ∃ δ > 0, ∀ a, 0 < |a - a₀| → |a - a₀| < δ →
        0 < (a - a₀) * (kernelPrimitive w a + s - h)) :=
  Domains.Biology.Neuroscience.AmariBump.width_stability_of_continuous hw.continuous hbump

end WantedExt.Biology.Neuroscience.AmariBumpWanted
