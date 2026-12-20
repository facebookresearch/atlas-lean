/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Pareto
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The tail of the Pareto distribution

The Pareto distribution with scale `t > 0` and shape `r > 0` has the density
`paretoPDFReal t r x = r t^r x^(-(r + 1))` for `x ≥ t` and `0` below `t`. Its tail beyond any
`y ≥ t` is `∫_{(y, ∞)} paretoPDFReal t r = (y / t)^(-r)`; in particular the density integrates
to `1` over `(t, ∞)`.

## Main results

* `ProbabilityTheory.integral_Ioi_paretoPDFReal`: the tail `(y / t)^(-r)` beyond `y ≥ t`.
* `ProbabilityTheory.integrable_paretoPDFReal`: the density is integrable.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {t r y : ℝ}

-- Beyond the scale, the Pareto density is the power function `r t^r x^(-(r + 1))`.
private theorem paretoPDFReal_eqOn (hy : t ≤ y) :
    EqOn (paretoPDFReal t r) (fun x => r * t ^ r * x ^ (-(r + 1))) (Ioi y) := fun x hx => by
  simp [paretoPDFReal, hy.trans (le_of_lt hx)]

/-- **Integrability of the Pareto density.** For a scale $t > 0$ and a shape $r > 0$, the Pareto
density, $x \mapsto r t^r x^{-(r + 1)}$ on $[t, \infty)$ and $0$ below $t$, is integrable on
$\mathbb{R}$.

Source: derived here. -/
theorem integrable_paretoPDFReal (ht : 0 < t) (hr : 0 < r) : Integrable (paretoPDFReal t r) := by
  have hIoi : IntegrableOn (paretoPDFReal t r) (Ioi t) := by
    have hint : IntegrableOn (fun x : ℝ => x ^ (-(r + 1))) (Ioi t) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) ht
    exact IntegrableOn.congr_fun (hint.const_mul (r * t ^ r)) (paretoPDFReal_eqOn le_rfl).symm
      measurableSet_Ioi
  have hIio : IntegrableOn (paretoPDFReal t r) (Iio t) :=
    IntegrableOn.congr_fun integrableOn_zero
      (fun x hx => by simp [paretoPDFReal, not_le.2 (show x < t from hx)]) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := t)]
  exact ((integrableOn_Iic_iff_integrableOn_Iio (f := paretoPDFReal t r) (b := t)).2 hIio).union
    hIoi

/-- **Tail of the Pareto distribution.** For a scale $t > 0$, a shape $r > 0$ and $y \ge t$, the
Pareto density $x \mapsto r t^r x^{-(r + 1)}$ on $[t, \infty)$ has the tail
$$\int_y^\infty r t^r x^{-(r + 1)} \, dx = \Bigl(\frac{y}{t}\Bigr)^{-r}.$$

Source: derived here. -/
theorem integral_Ioi_paretoPDFReal (ht : 0 < t) (hr : 0 < r) (hy : t ≤ y) :
    ∫ x in Ioi y, paretoPDFReal t r x = (y / t) ^ (-r) := by
  have hy0 : 0 < y := ht.trans_le hy
  rw [setIntegral_congr_fun measurableSet_Ioi (paretoPDFReal_eqOn hy), integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hy0]
  have h1 : -(r + 1) + 1 = -r := by ring
  rw [h1, Real.div_rpow hy0.le ht.le, Real.rpow_neg ht.le, div_inv_eq_mul]
  field_simp

end ProbabilityTheory
