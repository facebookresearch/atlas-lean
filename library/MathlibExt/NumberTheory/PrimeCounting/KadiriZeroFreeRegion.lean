/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import MathlibExt.NumberTheory.PrimeCounting.KadiriZeroFreeRegionRefined

/-!
# Kadiri zero-free region

`ζ(s) ≠ 0` for `Re s ≥ 1 - 1/(R_0 log|Im s|)` with `|Im s| ≥ 2` and `R_0 = 5.70176`.

The proof here derives this from `MetaMathlibExt.kadiri_zero_free_region_refined`, which gives
the same conclusion with the smaller constant `5.69693`: since `log |Im s| > 0`, the boundary
`1 - 1/(5.69693 log |Im s|)` lies to the left of `1 - 1/(5.70176 log |Im s|)`.

Source: Habiba Kadiri, *Une région sans zéros pour la fonction zêta de Riemann* (preprint),
arXiv:math.NT/0401238, Théorème Principal.
-/

@[expose] public section

namespace MetaMathlibExt

/-- For `t ≥ 2`, the boundary with constant `5.69693` is at most the boundary with constant
`5.70176`. -/
private theorem boundary_le_boundary {t : ℝ} (ht : 2 ≤ t) :
    1 - 1 / (5.69693 * Real.log t) ≤ 1 - 1 / (5.70176 * Real.log t) := by
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have h : 1 / (5.70176 * Real.log t) ≤ 1 / (5.69693 * Real.log t) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

/-- **Kadiri's zero-free region for the Riemann zeta function.** Let $\zeta$ be the Riemann zeta
function and $\log$ the natural logarithm. For every complex number $s = \sigma + it$ with
$|t| \ge 2$ and $\sigma \ge 1 - \frac{1}{5.70176 \log |t|}$, we have $\zeta(s) \ne 0$. -/
public theorem kadiri_zero_free_region (s : ℂ)
    (ht : 2 ≤ |s.im|)
    (hσ : 1 - 1 / (5.70176 * Real.log |s.im|) ≤ s.re) :
    riemannZeta s ≠ 0 :=
  kadiri_zero_free_region_refined s ht ((boundary_le_boundary ht).trans hσ)

end MetaMathlibExt
