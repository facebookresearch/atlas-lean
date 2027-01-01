/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Defs
import MathlibExt.NumberTheory.Harmonic.EulerMascheroniBounds

/-!
# Harmonic numbers at `Nat.floor` track `Real.log` up to `O(1 / x)`

This module proves that the centered harmonic error
`harmonic ⌊x⌋₊ - log x - γ` is `O(1 / x)` at infinity, from the explicit bound
`|harmonic ⌊x⌋₊ - log x - γ| ≤ 2 / x` for `x ≥ 2`
(`Real.abs_harmonic_floor_sub_log_sub_eulerMascheroniConstant_le`).
-/

open Asymptotics Filter

namespace Real

@[expose] public section

/-- **Harmonic numbers at the floor track the logarithm.** Let $H_k$ denote the $k$-th harmonic
number, $\lfloor x \rfloor$ the floor of a real number $x$, and $\gamma$ the Euler–Mascheroni
constant. Then $H_{\lfloor x \rfloor} - \log x - \gamma = O(1/x)$ as $x \to \infty$. -/
theorem isBigO_harmonic_floor_sub_log_sub_eulerMascheroniConstant :
    (fun x : ℝ => (harmonic ⌊x⌋₊ : ℝ) - Real.log x - Real.eulerMascheroniConstant)
      =O[atTop] (fun x : ℝ => x⁻¹) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx_pos : (0 : ℝ) < x := by linarith
  simpa [Real.norm_eq_abs, abs_of_pos hx_pos, div_eq_mul_inv] using
    abs_harmonic_floor_sub_log_sub_eulerMascheroniConstant_le hx

end

end Real
